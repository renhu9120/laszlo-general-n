/-
  The certificate checker.  Pure, total; exact integer and rational arithmetic only.
-/
import Laszlo.Checker.Canon
import Mathlib.Data.Fintype.Perm

namespace Laszlo

/-! ### Finite sums and small dense matrices stored as arrays -/

/-- `fsum n f = f 0 + ⋯ + f (n-1)`. -/
def fsum {α : Type} [Add α] [Zero α] (n : Nat) (f : Nat → α) : α :=
  Nat.fold n (fun i _ s => s + f i) 0

/-- The `d × d` matrix stored row-major in `a` (missing entries are `0`). -/
def matOf (d : Nat) (a : Array Rat) : Matrix (Fin d) (Fin d) Rat :=
  fun i j => a.getD (i.val * d + j.val) 0

def amul (d : Nat) (a b : Array Rat) : Array Rat :=
  Array.ofFn (n := d * d) fun ij =>
    fsum d (fun k => a.getD (ij.val / d * d + k) 0 * b.getD (k * d + ij.val % d) 0)

def atr (d : Nat) (a : Array Rat) : Array Rat :=
  Array.ofFn (n := d * d) fun ij => a.getD (ij.val % d * d + ij.val / d) 0

def adiag (d : Nat) (v : Array Rat) : Array Rat :=
  Array.ofFn (n := d * d) fun ij => if ij.val / d = ij.val % d then v.getD (ij.val / d) 0 else 0

def aeq (d : Nat) (a b : Array Rat) : Bool :=
  (List.range (d * d)).all (fun i => a.getD i 0 == b.getD i 0)

/-! ### Permutations -/

/-- All permutations of `Fin r` (Mathlib's complete, duplicate-free enumeration). -/
def permList (r : Nat) : List (Equiv.Perm (Fin r)) := permsOfList (List.finRange r)

/-- Adjacent transposition `(k, k+1)` in `S_r` (identity if out of range). -/
def adjN (r k : Nat) : Equiv.Perm (Fin r) :=
  if h : k + 1 < r then Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩ else 1

/-- Index of a permutation in the table (base-`r` digits). -/
def pcode {r : Nat} (σ : Equiv.Perm (Fin r)) : Nat :=
  (List.finRange r).foldl (fun acc i => acc * r + (σ i).val) 0

/-! ### Blocks -/

section Block

variable (blk : BlockD)

def BlockD.m : Nat := blk.free.size

def BlockD.ident : Array Rat := adiag blk.d (Array.replicate blk.d 1)

/-- Table of the representation, built from the generators (untrusted; verified by `repOK`). -/
def BlockD.table (r : Nat) : Array (Array Rat) := Id.run do
  let ps := (permList r).toArray
  let mut tbl : Array (Array Rat) := Array.replicate (r ^ r) #[]
  tbl := tbl.set! (pcode (1 : Equiv.Perm (Fin r))) blk.ident
  for _ in [0:r * r] do
    for σ in ps do
      let a := tbl.getD (pcode σ) #[]
      if a.size != 0 then
        for k in [0:r - 1] do
          let c := pcode (σ * adjN r k)
          if (tbl.getD c #[]).size == 0 then
            tbl := tbl.set! c (amul blk.d a (blk.gens.getD k #[]))
  return tbl

def Tarr {r : Nat} (tbl : Array (Array Rat)) (σ : Equiv.Perm (Fin r)) : Array Rat :=
  tbl.getD (pcode σ) #[]

def BlockD.Hinv : Array Rat := adiag blk.d (blk.s2.map (·⁻¹))

/-- Checks of (H1): identity, all generator transitions, orthogonality, positivity of `h`. -/
def BlockD.repOK (r : Nat) (tbl : Array (Array Rat)) : Bool :=
  aeq blk.d (Tarr tbl (1 : Equiv.Perm (Fin r))) blk.ident &&
  (permList r).all (fun σ =>
    (List.range (r - 1)).all (fun k =>
      aeq blk.d (Tarr tbl (σ * adjN r k)) (amul blk.d (Tarr tbl σ) (blk.gens.getD k #[]))) &&
    aeq blk.d (amul blk.d (amul blk.d (atr blk.d (Tarr tbl σ)) blk.Hinv) (Tarr tbl σ)) blk.Hinv) &&
  (List.range blk.d).all (fun i => decide (0 < blk.s2.getD i 0))

/-- Check of (H2): `Σ (2^{2e} qM E)² < (qM dnum)²` with `E = M − RᵀR − δI`. -/
def BlockD.pdOK : Bool :=
  let m := blk.m
  let s : Int := fsum m (fun i => fsum m (fun j =>
    let rtr : Int := fsum m (fun k => blk.Rnum.getD (k * m + i) 0 * blk.Rnum.getD (k * m + j) 0)
    let e : Int := blk.Mnum.getD (i * m + j) 0 * 2 ^ (2 * blk.e) - (blk.qM : Int) * rtr -
      (if i = j then (blk.qM : Int) * blk.dnum else 0)
    e * e))
  decide (0 < blk.qM) && decide (0 < blk.dnum) && decide (s < ((blk.qM : Int) * blk.dnum) ^ 2)

/-- Common denominator of the entries of `W`. -/
def BlockD.qV : Nat := blk.W.foldl (fun q w => Nat.lcm q w.2.2.den) 1

/-- Sparse rows of `V` (integer numerators over `qV`): row `free[c]` has `(c, qV)`, row `piv[i]`
has `(c, −w qV)` for every `(i, c, w)` in `W`.  Any rows define a valid congruence; the rows
need not be checked against the manuscript for soundness. -/
def BlockD.rows (N : Nat) : Array (List (Fin blk.m × Int)) := Id.run do
  let mut rows : Array (List (Fin blk.m × Int)) := Array.replicate (N * blk.d) []
  for c in [0:blk.m] do
    if h : c < blk.m then
      let ρ := blk.free.getD c 0
      rows := rows.modify ρ (fun l => (⟨c, h⟩, (blk.qV : Int)) :: l)
  for w in blk.W do
    if h : w.2.1 < blk.m then
      let ρ := blk.piv.getD w.1 0
      rows := rows.modify ρ (fun l => (⟨w.2.1, h⟩, (-(w.2.2) * blk.qV).num) :: l)
  return rows

/-- Entry of `qV² qM · V M Vᵀ` from the sparse rows. -/
def pEntry (Mnum : Array Int) (m : Nat) (rows : Array (List (Fin m × Int))) (ρ σ : Nat) : Int :=
  ((rows.getD ρ []).map (fun e1 =>
    ((rows.getD σ []).map (fun e2 => e1.2 * e2.2 * Mnum.getD (e1.1.val * m + e2.1.val) 0)).sum)).sum

/-- `(d / r!) T(σ_t) H` for every permutation in `permList`. -/
def BlockD.Crat (r : Nat) (tbl : Array (Array Rat)) : Array (Array Rat) :=
  ((permList r).map (fun σ =>
    (amul blk.d (Tarr tbl σ) (adiag blk.d blk.s2)).map
      (· * ((blk.d : Rat) / (Nat.factorial r))))).toArray

def BlockD.qC (C : Array (Array Rat)) : Nat :=
  C.foldl (fun q a => a.foldl (fun q x => Nat.lcm q x.den) q) 1

def cIntOK (C : Array (Array Rat)) (q : Nat) : Bool :=
  C.all (fun a => a.all (fun (x : Rat) => (x * (q : Rat)).den == 1))

end Block

/-! ### Levels, features and key indices -/

/-- Open term `q` of feature `a`. -/
def LevelD.term (L : LevelD) (a q : Nat) : OTerm (Fin 5) L.r :=
  ((L.seeds.getD a #[]).getD q default).toOTerm L.r

def LevelD.coef (L : LevelD) (a q : Nat) : Int := ((L.seeds.getD a #[]).getD q default).coef

def LevelD.N (L : LevelD) : Nat := L.seeds.size

def LevelD.nt (L : LevelD) : Nat := (permList L.r).length

def LevelD.twoTerms (L : LevelD) : Bool := L.seeds.all (·.size == 2)

/-- Glued diagram of item `(a, b, t, s)`: term `s/2` of feature `a`, term `s%2` of feature `b`,
permutation number `t`. -/
def LevelD.item (L : LevelD) (ps : Array (Equiv.Perm (Fin L.r))) (a b t s : Nat) :
    Diagram (Fin 5 ⊕ Fin 5) :=
  glue (L.term a (s / 2)) (L.term b (s % 2)) (ps.getD t 1)

def LevelD.forItems {σ : Type} (L : LevelD) (f : Nat → Nat → Nat → Nat → σ → σ) (init : σ) : σ :=
  Nat.fold L.N (fun a _ x => Nat.fold L.N (fun b _ x => Nat.fold L.nt (fun t _ x =>
    Nat.fold 4 (fun s _ x => f a b t s x) x) x) x) init

def flatIdx (N nt a b t s : Nat) : Nat := ((a * N + b) * nt + t) * 4 + s

/-! ### Target `T* = 16 ‖B‖⁴ ((3/2) S − ‖D‖²)` as glued terms -/

def mkTerm (coef : Int) (ls : List Letter) (edges : List (Nat × Nat)) (free : List Nat) : TermD :=
  { coef, letters := ls.toArray, edges := edges.toArray, free := free.toArray }

/-- Signed two-letter words of `[y, z]`. -/
def commWords (y z : Letter) : List (Int × List Letter) := [(1, [y, z]), (-1, [z, y])]

/-- Signed three-letter words of `D`. -/
def dWords : List (Int × List Letter) :=
  [(1, [.A, .B, .C]), (1, [.B, .C, .A]), (1, [.C, .A, .B]),
   (-1, [.A, .C, .B]), (-1, [.B, .A, .C]), (-1, [.C, .B, .A])]

/-- The 12 terms `24 s s' ⟨B⊗B⊗x⊗w, B⊗B⊗x⊗w'⟩` (order 8). -/
def targetComm : List (Int × TermD × TermD) :=
  [(Letter.A, Letter.B, Letter.C), (.B, .C, .A), (.C, .A, .B)].flatMap fun (x, y, z) =>
    (commWords y z).flatMap fun (s1, w1) => (commWords y z).map fun (s2, w2) =>
      (24 * s1 * s2, mkTerm 1 ([.B, .B, x] ++ w1) [(7, 8)] [0, 1, 2, 3, 4, 5, 6, 9],
        mkTerm 1 ([.B, .B, x] ++ w2) [(7, 8)] [0, 1, 2, 3, 4, 5, 6, 9])

/-- The 36 terms `−16 s s' ⟨B⊗B⊗w, B⊗B⊗w'⟩` (order 6). -/
def targetD : List (Int × TermD × TermD) :=
  dWords.flatMap fun (s1, w1) => dWords.map fun (s2, w2) =>
    (-16 * s1 * s2, mkTerm 1 ([.B, .B] ++ w1) [(5, 6), (7, 8)] [0, 1, 2, 3, 4, 9],
      mkTerm 1 ([.B, .B] ++ w2) [(5, 6), (7, 8)] [0, 1, 2, 3, 4, 9])

def targetDiag (r : Nat) (x : Int × TermD × TermD) : Diagram (Fin 5 ⊕ Fin 5) :=
  glue (x.2.1.toOTerm r) (x.2.2.toOTerm r) 1

/-! ### The checker -/

/-- All keys (untrusted collection pass). -/
def collectKeys (c : Cert) : KeyTable := Id.run do
  let mut kt : KeyTable := default
  for L in c.levels do
    let ps := (permList L.r).toArray
    kt := L.forItems (fun a b t s kt =>
      match canonKey (L.item ps a b t s) with
      | some k => kt.insert k
      | none => kt) kt
  for x in targetComm do
    if let some k := canonKey (targetDiag 8 x) then kt := kt.insert k
  for x in targetD do
    if let some k := canonKey (targetDiag 6 x) then kt := kt.insert k
  return kt

/-- Key index of a diagram (`kt.keys.size` on failure). -/
def keyIdx (kt : KeyTable) (dg : Diagram (Fin 5 ⊕ Fin 5)) : Nat :=
  ((canonKey dg).bind kt.find).getD kt.keys.size

/-- Key indices of all items of a level. -/
def LevelD.idxTab (L : LevelD) (kt : KeyTable) : Array Nat :=
  let ps := (permList L.r).toArray
  Array.ofFn (n := L.N * L.N * L.nt * 4) fun f =>
    let s := f.val % 4
    let t := f.val / 4 % L.nt
    let b := f.val / 4 / L.nt % L.N
    let a := f.val / 4 / L.nt / L.N
    keyIdx kt (L.item ps a b t s)

/-- Target coefficients per key: `(1/4) Σ coef`. -/
def targetAcc (kt : KeyTable) : Array Rat :=
  let K := kt.keys.size
  let acc := targetComm.foldl (fun acc x => acc.modify (keyIdx kt (targetDiag 8 x)) (· + (x.1 : Rat) / 4))
    (Array.replicate K 0)
  targetD.foldl (fun acc x => acc.modify (keyIdx kt (targetDiag 6 x)) (· + (x.1 : Rat) / 4)) acc

/-- Integer accumulation of one block into the keys. -/
def blockAcc (L : LevelD) (K : Nat) (idx : Array Nat) (d : Nat) (P : Nat → Nat → Int)
    (Cint : Array (Array Int)) : Array Int :=
  Nat.fold L.N (fun a _ acc => Nat.fold L.N (fun b _ acc =>
    let Pab := Array.ofFn (n := d * d) (fun ij => P (a * d + ij.val / d) (b * d + ij.val % d))
    Nat.fold L.nt (fun t _ acc =>
      let Ct := Cint.getD t #[]
      let Y : Int := fsum (d * d) (fun ij => Pab.getD ij 0 * Ct.getD ij 0)
      Nat.fold 4 (fun s _ acc =>
        acc.modify (idx.getD (flatIdx L.N L.nt a b t s) K)
          (· + Y * L.coef a (s / 2) * L.coef b (s % 2))) acc) acc) acc) (Array.replicate K 0)

/-- Processing of one block: validity checks and its rational contribution to every key. -/
def blockContribution (c : Cert) (K : Nat) (idxs : Array (Array Nat)) (blk : BlockD) :
    Option (Array Rat) :=
  let li := (c.levels.findIdx? (·.r == blk.r)).getD 0
  let L := c.levels.getD li default
  let tbl := blk.table L.r
  if !(blk.repOK L.r tbl && blk.pdOK) then none else
  let C := blk.Crat L.r tbl
  let qC := BlockD.qC C
  if !(cIntOK C qC) then none else
  let Cint : Array (Array Int) := C.map (fun a => a.map (fun (x : Rat) => (x * (qC : Rat)).num))
  let rows := blk.rows L.N
  let acc := blockAcc L K (idxs.getD li #[]) blk.d (pEntry blk.Mnum blk.m rows) Cint
  let den : Rat := (blk.qV : Rat) ^ 2 * blk.qM * qC
  some (acc.map (fun (x : Int) => (x : Rat) / den))

def addArr (a b : Array Rat) : Array Rat := Array.zipWith (· + ·) a b

/-- The checker. -/
def check (c : Cert) : Bool :=
  let kt := collectKeys c
  let K := kt.keys.size
  let idxs := c.levels.map (fun L => L.idxTab kt)
  let okIdx := idxs.all (fun t => t.all (· < K))
  let okLevels := c.levels.all (fun L => L.twoTerms && L.r ≤ 6)
  let contribs := c.blocks.map (blockContribution c K idxs)
  let okTgt := targetComm.all (fun x => keyIdx kt (targetDiag 8 x) < K) &&
    targetD.all (fun x => keyIdx kt (targetDiag 6 x) < K)
  if !(okIdx && okLevels && okTgt && contribs.all Option.isSome) then false else
  let total := contribs.foldl (fun acc x => addArr acc (x.getD (Array.replicate K 0))) (Array.replicate K 0)
  let tgt := targetAcc kt
  (List.range K).all (fun k => total.getD k 0 == tgt.getD k 0)

end Laszlo
