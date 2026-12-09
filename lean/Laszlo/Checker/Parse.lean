/-
  Reading the certificate directory.  The parser is not part of the logical trust base of the
  conditional theorem (which holds for every `Cert`), but it determines which data the executable
  checks; its behaviour is specified in docs/certificate_format.md (repository root).  Every malformed
  input raises an error (no defaults are substituted).
-/
import Lean.Data.Json
import Laszlo.Checker.Data

namespace Laszlo.Parse

open Lean

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def decDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- Natural number in base `b` from a nonempty digit string. -/
def natIn (dig : Char → Option Nat) (b : Nat) (s : String) : Except String Nat := do
  if s.isEmpty then throw "empty number"
  let ds ← s.toList.toArray.mapM (fun c => match dig c with
    | some v => pure v
    | none => throw s!"bad digit '{c}' in '{s.take 40}'")
  pure (digitsVal b ds 0 ds.size)
where
  /-- Value of the digits `ds[lo..hi)`, by splitting in halves (quasi-linear for long numbers). -/
  digitsVal (b : Nat) (ds : Array Nat) (lo hi : Nat) : Nat :=
    if h : hi ≤ lo + 16 then
      (List.range (hi - lo)).foldl (fun a i => a * b + ds.getD (lo + i) 0) 0
    else
      let mid := (lo + hi) / 2
      digitsVal b ds lo mid * b ^ (hi - mid) + digitsVal b ds mid hi
  termination_by hi - lo

def intIn (dig : Char → Option Nat) (b : Nat) (s : String) : Except String Int := do
  if s.startsWith "-" then
    let v ← natIn dig b (s.drop 1).toString
    pure (-(v : Int))
  else
    let v ← natIn dig b s
    pure (v : Int)

/-- `"p/q"` with `q > 0`. -/
def ratIn (dig : Char → Option Nat) (b : Nat) (s : String) : Except String Rat := do
  match s.splitOn "/" with
  | [p, q] =>
    let pv ← intIn dig b p
    let qv ← natIn dig b q
    if qv = 0 then throw s!"zero denominator in '{s.take 40}'"
    pure ((pv : Rat) / (qv : Rat))
  | _ => throw s!"bad rational '{s.take 40}'"

def jArr (j : Json) : Except String (Array Json) := j.getArr?
def jNat (j : Json) : Except String Nat := do
  let v ← j.getInt?
  if v < 0 then throw "negative where natural expected"
  pure v.toNat
def jInt (j : Json) : Except String Int := j.getInt?
def jStr (j : Json) : Except String String := j.getStr?
def jRat (j : Json) : Except String Rat := do ratIn decDigit 10 (← jStr j)

def letterOf (c : Char) : Except String Letter :=
  match c with
  | 'A' => pure .A
  | 'B' => pure .B
  | 'C' => pure .C
  | _ => throw s!"bad letter {c}"

/-- A term `[coef, "LLLLL", [[p,q],...], [f,...]]`. -/
def termOf (j : Json) : Except String TermD := do
  let a ← jArr j
  if a.size ≠ 4 then throw "term must have 4 fields"
  let coef ← jInt a[0]!
  let ls ← jStr a[1]!
  if ls.length ≠ 5 then throw "term must have 5 letters"
  let letters ← ls.toList.toArray.mapM letterOf
  let edges ← (← jArr a[2]!).mapM fun e => do
    let p ← jArr e
    if p.size ≠ 2 then throw "edge must have 2 ports"
    let u ← jNat p[0]!
    let v ← jNat p[1]!
    if u ≥ 10 ∨ v ≥ 10 then throw "port out of range"
    pure (u, v)
  let free ← (← jArr a[3]!).mapM fun f => do
    let u ← jNat f
    if u ≥ 10 then throw "port out of range"
    pure u
  pure { coef, letters, edges, free }

def ratMatrix (j : Json) (d : Nat) : Except String (Array Rat) := do
  let rows ← jArr j
  if rows.size ≠ d then throw "matrix row count"
  let mut out := #[]
  for row in rows do
    let rr ← jArr row
    if rr.size ≠ d then throw "matrix column count"
    for x in rr do out := out.push (← jRat x)
  pure out

/-- Lines of a file, without the final empty line. -/
def fileLines (p : System.FilePath) : IO (Array String) := do
  let ls ← IO.FS.lines p
  pure (ls.filter (fun s => !s.isEmpty))

def ioOfExcept {α : Type} (ctx : String) (x : Except String α) : IO α :=
  match x with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{ctx}: {e}")

/-- `M_{r}_{name}.txt`: `m*m` lines `p/q` in hexadecimal; returns the numerators over the lcm
of the denominators and that lcm. -/
def readM (dir : System.FilePath) (r : Nat) (name : String) (m : Nat) : IO (Array Int × Nat) := do
  let ls ← fileLines (dir / s!"M_{r}_{name}.txt")
  if ls.size ≠ m * m then throw (IO.userError s!"M_{r}_{name}: expected {m*m} entries, got {ls.size}")
  let mut pq : Array (Int × Nat) := Array.mkEmpty ls.size
  let mut q := 1
  for s in ls do
    match s.splitOn "/" with
    | [a, b] =>
      let pv ← ioOfExcept s!"M_{r}_{name}" (intIn hexDigit 16 a)
      let qv ← ioOfExcept s!"M_{r}_{name}" (natIn hexDigit 16 b)
      if qv = 0 then throw (IO.userError "zero denominator")
      pq := pq.push (pv, qv)
      q := Nat.lcm q qv
    | _ => throw (IO.userError s!"M_{r}_{name}: bad entry")
  pure (pq.map (fun x => x.1 * ((q / x.2 : Nat) : Int)), q)

/-- `H2_{r}_{name}.txt`. Returns `(e, dnum, Rnum)` with `Rnum` dense row-major. -/
def readH2 (dir : System.FilePath) (r : Nat) (name : String) (m : Nat) :
    IO (Nat × Nat × Array Int) := do
  let ls ← fileLines (dir / s!"H2_{r}_{name}.txt")
  if ls.size ≠ m + 2 then throw (IO.userError s!"H2_{r}_{name}: expected {m+2} lines")
  let e ← ioOfExcept "H2 e" (natIn decDigit 10 ls[0]!)
  let dnum ← ioOfExcept "H2 delta" (natIn hexDigit 16 ls[1]!)
  let mut R : Array Int := Array.replicate (m * m) 0
  for i in [0:m] do
    let toks := (ls[i + 2]!.splitOn " ").filter (fun s => !s.isEmpty)
    if toks.length ≠ m - i then throw (IO.userError s!"H2_{r}_{name}: row {i} length")
    let mut j := i
    for t in toks do
      R := R.set! (i * m + j) (← ioOfExcept "H2 R" (intIn hexDigit 16 t))
      j := j + 1
  pure (e, dnum, R)

/-- Read the whole certificate directory. -/
def readCert (dir : System.FilePath) (log : String → IO Unit) : IO Cert := do
  let txt ← IO.FS.readFile (dir / "structure.json")
  let doc ← ioOfExcept "structure.json" (Json.parse txt)
  let cv ← ioOfExcept "c" (doc.getObjVal? "c" >>= jArr)
  if cv.size ≠ 2 then throw (IO.userError "c")
  let c0 ← ioOfExcept "c" (jInt (cv.getD 0 Json.null))
  let c1 ← ioOfExcept "c" (jInt (cv.getD 1 Json.null))
  if c0 ≠ 3 ∨ c1 ≠ 2 then
    throw (IO.userError "the certificate is not for the constant 3/2")
  let lv ← ioOfExcept "levels" (doc.getObjVal? "levels")
  let lvObj ← ioOfExcept "levels" (lv.getObj?)
  let mut levels : Array LevelD := #[]
  let mut blocks : Array BlockD := #[]
  for ⟨rs, lj⟩ in lvObj.toArray do
    let r ← ioOfExcept "level" (natIn decDigit 10 rs)
    let seedsJ ← ioOfExcept "seeds" (lj.getObjVal? "seeds" >>= jArr)
    let seeds ← ioOfExcept "seeds" (seedsJ.mapM fun s => do (← jArr s).mapM termOf)
    levels := levels.push { r, seeds }
    let bl ← ioOfExcept "blocks" (lj.getObjVal? "blocks" >>= fun b => b.getObj?)
    for ⟨name, bj⟩ in bl.toArray do
      let blk ← ioOfExcept s!"block {r} {name}" (do
        let d ← jNat (← bj.getObjVal? "d")
        let s2 ← (← jArr (← bj.getObjVal? "s2")).mapM jRat
        let gens ← (← jArr (← bj.getObjVal? "gens")).mapM (fun g => ratMatrix g d)
        let free ← (← jArr (← bj.getObjVal? "free")).mapM jNat
        let piv ← (← jArr (← bj.getObjVal? "piv")).mapM jNat
        let W ← (← jArr (← bj.getObjVal? "W")).mapM fun w => do
          let a ← jArr w
          if a.size ≠ 3 then throw "W entry"
          pure (← jNat a[0]!, ← jNat a[1]!, ← jRat a[2]!)
        pure ({ r, name, d, s2, gens, free, piv, W, Mnum := #[], qM := 1, e := 0, dnum := 0,
                Rnum := #[] } : BlockD))
      let m := blk.free.size
      let (Mnum, qM) ← readM dir r name m
      let (e, dnum, Rnum) ← readH2 dir r name m
      log s!"read block ({r}, {name}): d {blk.d}, m {m}, denominator of M {qM.log2 + 1} bits"
      blocks := blocks.push { blk with Mnum, qM, e, dnum, Rnum }
  pure { levels, blocks }

end Laszlo.Parse
