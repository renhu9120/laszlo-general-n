/-
  Orbit keys of closed diagrams on ten letters.

  `canonKey` applies to a glued diagram an explicit witness (an action of 𝒢, reversals of some
  letters, and a relabelling of the letters by `Fin 10`) and then normalizes the edge list.  The
  witness is produced by a heuristic (cycle traversal and minimal cyclic words) which is NOT
  trusted: every operation applied preserves `Φ` (Lemma `Phi_canonKey`), so equal keys always have
  equal `Φ`.  If the heuristic fails to merge two monomials of the same orbit, the certificate is
  rejected later; it can never be wrongly accepted.
-/
import Laszlo.Checker.Data
import Std.Data.HashMap

namespace Laszlo

/-! ### Letter indices of glued diagrams -/

def lidx : Fin 5 ⊕ Fin 5 → Nat
  | .inl k => k.val
  | .inr k => 5 + k.val

def lofIdx (i : Nat) : Fin 5 ⊕ Fin 5 :=
  if h : i < 5 then .inl ⟨i, h⟩ else .inr ⟨(i - 5) % 5, Nat.mod_lt _ (by decide)⟩

def Letter.code : Letter → Nat
  | .A => 0
  | .B => 1
  | .C => 2

def Lt.code (l : Lt) : Nat := 2 * l.1.code + (if l.2 then 1 else 0)

/-! ### The witness heuristic (untrusted) -/

structure Witness where
  g : G
  flips : Array Bool    -- indexed by `lidx`
  pos : Array Nat       -- position of the letter `lidx k` in `Fin 10`
  inv : Array Nat       -- letter index at a position
  deriving Inhabited

/-- Partner of every port code `2 * lidx k + side` (20 means none). -/
def partnerArr (dg : Diagram (Fin 5 ⊕ Fin 5)) : Array Nat := Id.run do
  let mut a := Array.replicate 20 20
  for e in dg.edges do
    let p := 2 * lidx e.1.1 + e.1.2.val
    let q := 2 * lidx e.2.1 + e.2.2.val
    a := a.set! p q
    a := a.set! q p
  return a

/-- Cycles of the diagram as lists of `(letter index, entered at column)`. -/
def traverse (partner : Array Nat) : Array (Array (Nat × Bool)) := Id.run do
  let mut seen := Array.replicate 10 false
  let mut words : Array (Array (Nat × Bool)) := #[]
  for k0 in [0:10] do
    if !seen[k0]! then
      let mut w : Array (Nat × Bool) := #[]
      let mut slot := 2 * k0
      let mut go := true
      for _ in [0:20] do
        if go then
          let k := slot / 2
          seen := seen.set! k true
          w := w.push (k, slot % 2 == 1)
          let nxt := partner.getD (if slot % 2 == 0 then slot + 1 else slot - 1) 20
          if nxt == 2 * k0 || nxt ≥ 20 then go := false else slot := nxt
      words := words.push w
  return words

def listLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else listLt as bs

def listsLt : List (List Nat) → List (List Nat) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if listLt a b then true else if listLt b a then false else listsLt as bs

/-- Symbol code of letter `k` traversed with the given orientation, after the action of `g`. -/
def symCode (L : Array Lt) (g : G) (x : Nat × Bool) : Nat :=
  let l := L.getD x.1 default
  let nm := if g.1 then l.1.swapAC else l.1
  2 * nm.code + (if xor (xor g.2 l.2) x.2 then 1 else 0)

def rotate {α : Type} (w : Array α) (i : Nat) : Array α :=
  w.extract i w.size ++ w.extract 0 i

/-- Minimal rotation or reflection of a word. -/
def canonWord (L : Array Lt) (g : G) (w : Array (Nat × Bool)) : List Nat × Array (Nat × Bool) :=
  Id.run do
    let rev := w.reverse.map (fun x => (x.1, !x.2))
    let mut best := w
    let mut bestc := (w.map (symCode L g)).toList
    for src in [w, rev] do
      for i in [0:w.size] do
        let c := rotate src i
        let cc := (c.map (symCode L g)).toList
        if listLt cc bestc then
          best := c
          bestc := cc
    return (bestc, best)

def insertSorted (x : List Nat × Array (Nat × Bool)) :
    List (List Nat × Array (Nat × Bool)) → List (List Nat × Array (Nat × Bool))
  | [] => [x]
  | y :: ys => if listLt x.1 y.1 then x :: y :: ys else y :: insertSorted x ys

def canonForm (L : Array Lt) (g : G) (ws : Array (Array (Nat × Bool))) :
    List (List Nat × Array (Nat × Bool)) :=
  ws.foldl (fun acc w => insertSorted (canonWord L g w) acc) []

def heuristic (dg : Diagram (Fin 5 ⊕ Fin 5)) : Witness := Id.run do
  let L : Array Lt := Array.ofFn (n := 10) (fun i => dg.letters (lofIdx i.val))
  let ws := traverse (partnerArr dg)
  let gs : List G := [(false, false), (true, false), (false, true), (true, true)]
  let mut bestg : G := (false, false)
  let mut best := canonForm L (false, false) ws
  for g in gs do
    let f := canonForm L g ws
    if listsLt (f.map (·.1)) (best.map (·.1)) then
      bestg := g
      best := f
  let order := best.foldl (fun acc x => acc ++ x.2) #[]
  let mut flips := Array.replicate 10 false
  let mut pos := Array.replicate 10 0
  let mut inv := Array.replicate 10 0
  let mut p := 0
  for x in order do
    flips := flips.set! x.1 x.2
    pos := pos.set! x.1 p
    inv := inv.set! p x.1
    p := p + 1
  return { g := bestg, flips, pos, inv }

/-! ### Application of the witness (verified) -/

def Witness.fwd (w : Witness) (x : Fin 5 ⊕ Fin 5) : Fin 10 :=
  ⟨w.pos.getD (lidx x) 0 % 10, Nat.mod_lt _ (by decide)⟩

def Witness.bwd (w : Witness) (y : Fin 10) : Fin 5 ⊕ Fin 5 := lofIdx (w.inv.getD y.val 0)

def Witness.equiv? (w : Witness) : Option (Fin 5 ⊕ Fin 5 ≃ Fin 10) :=
  if h : (∀ x, w.bwd (w.fwd x) = x) ∧ (∀ y, w.fwd (w.bwd y) = y) then
    some ⟨w.fwd, w.bwd, h.1, h.2⟩
  else none

def portCode (p : Port (Fin 10)) : Nat := 2 * p.1.val + p.2.val

def orient (e : Port (Fin 10) × Port (Fin 10)) : Port (Fin 10) × Port (Fin 10) :=
  if portCode e.1 ≤ portCode e.2 then e else e.swap

def edgeLe (a b : Port (Fin 10) × Port (Fin 10)) : Bool :=
  portCode a.1 < portCode b.1 || (portCode a.1 == portCode b.1 && portCode a.2 ≤ portCode b.2)

/-- Materialized letters and sorted, oriented edges. -/
def normalize (d : Diagram (Fin 10)) : Diagram (Fin 10) :=
  let a := Array.ofFn (n := 10) d.letters
  { letters := fun k => a.getD k.val default
    edges := (d.edges.map orient).mergeSort edgeLe }

def canonKey (dg : Diagram (Fin 5 ⊕ Fin 5)) : Option (Diagram (Fin 10)) :=
  let w := heuristic dg
  match w.equiv? with
  | none => none
  | some e => some (normalize (((dg.gact w.g).flip (fun x => w.flips.getD (lidx x) false)).relabel e))

/-! ### Key tables -/

def keyEnc (d : Diagram (Fin 10)) : List Nat :=
  (List.finRange 10).map (fun k => (d.letters k).code) ++
    d.edges.flatMap (fun e => [portCode e.1, portCode e.2])

def sameD (a b : Diagram (Fin 10)) : Bool :=
  (List.finRange 10).all (fun k => a.letters k == b.letters k) && a.edges == b.edges

structure KeyTable where
  keys : Array (Diagram (Fin 10))
  map : Std.HashMap (List Nat) Nat

instance : Inhabited KeyTable := ⟨⟨#[], {}⟩⟩

def KeyTable.insert (kt : KeyTable) (d : Diagram (Fin 10)) : KeyTable :=
  let k := keyEnc d
  if kt.map.contains k then kt else { keys := kt.keys.push d, map := kt.map.insert k kt.keys.size }

/-- Index of a key, verified by comparison (the hash map is not trusted). -/
def KeyTable.find (kt : KeyTable) (d : Diagram (Fin 10)) : Option Nat :=
  match kt.map.get? (keyEnc d) with
  | none => none
  | some i => if h : i < kt.keys.size then (if sameD kt.keys[i] d then some i else none) else none

end Laszlo
