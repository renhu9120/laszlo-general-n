/-
  Contraction diagrams of matrix letters.

  A diagram on a finite letter set `ι` carries, for every letter, a matrix name (A, B or C)
  and a transpose flag.  Every letter has two ports, `(k, 0)` (row) and `(k, 1)` (column).
  An edge list imposes equalities between port indices.  The value of a diagram is the sum,
  over all assignments of indices to ports satisfying the edge constraints, of the product of
  the matrix entries.  An open term additionally has `r` ordered free ports, whose indices are
  prescribed; its value is a tensor of order `r`.

  No well-formedness (perfect matching, distinct free ports) is assumed anywhere: all lemmas
  hold for arbitrary edge lists.
-/
import Laszlo.Statement

namespace Laszlo

open Matrix BigOperators

inductive Letter
  | A | B | C
  deriving DecidableEq, Repr, Inhabited

/-- Exchange of A and C. -/
def Letter.swapAC : Letter → Letter
  | .A => .C
  | .B => .B
  | .C => .A

/-- A letter with a transpose flag. -/
abbrev Lt := Letter × Bool

/-- A triple of matrices, indexed by letters. -/
abbrev Trip (n : ℕ) := Letter → Sq n

/-- The triple `(A, B, C)`. -/
def trip {n : ℕ} (A B C : Sq n) : Trip n
  | .A => A
  | .B => B
  | .C => C

/-- Entry of a flagged letter. -/
def ent {n : ℕ} (X : Trip n) (l : Lt) (i j : Fin n) : ℝ :=
  if l.2 then X l.1 j i else X l.1 i j

abbrev Port (ι : Type) := ι × Fin 2

structure Diagram (ι : Type) where
  letters : ι → Lt
  edges : List (Port ι × Port ι)

/-- Edge constraints. -/
def EdgesOk {ι : Type} {n : ℕ} (E : List (Port ι × Port ι)) (v : Port ι → Fin n) : Prop :=
  ∀ e ∈ E, v e.1 = v e.2

instance {ι : Type} {n : ℕ} (E : List (Port ι × Port ι)) (v : Port ι → Fin n) :
    Decidable (EdgesOk E v) := by unfold EdgesOk; infer_instance

/-- Product of the entries for a port assignment. -/
def weight {ι : Type} [Fintype ι] {n : ℕ} (L : ι → Lt) (X : Trip n) (v : Port ι → Fin n) : ℝ :=
  ∏ k, ent X (L k) (v (k, 0)) (v (k, 1))

/-- Value of a closed diagram. -/
def Diagram.eval {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (d : Diagram ι) (X : Trip n) : ℝ :=
  ∑ v : Port ι → Fin n, if EdgesOk d.edges v then weight d.letters X v else 0

/-- An open term: a diagram with `r` ordered free ports. -/
structure OTerm (ι : Type) (r : ℕ) where
  dia : Diagram ι
  free : Fin r → Port ι

/-- Tensors of order `r`. -/
abbrev Tensor (n r : ℕ) := (Fin r → Fin n) → ℝ

/-- Value of an open term: a tensor of order `r`. -/
def OTerm.eval {ι : Type} [Fintype ι] [DecidableEq ι] {n r : ℕ} (t : OTerm ι r) (X : Trip n) :
    Tensor n r := fun x =>
  ∑ v : Port ι → Fin n,
    if EdgesOk t.dia.edges v ∧ (∀ k, v (t.free k) = x k) then weight t.dia.letters X v else 0

/-- Inner product of tensors. -/
def tinner {n r : ℕ} (T U : Tensor n r) : ℝ := ∑ x, T x * U x

/-- Action of `S_r` on tensors: `(L_τ T)(x) = T(x ∘ τ)`. -/
def tact {n r : ℕ} (τ : Equiv.Perm (Fin r)) (T : Tensor n r) : Tensor n r := fun x => T (x ∘ τ)

/-! ### Operations on diagrams -/

def liftL {ι κ : Type} (p : Port ι) : Port (ι ⊕ κ) := (Sum.inl p.1, p.2)
def liftR {ι κ : Type} (p : Port κ) : Port (ι ⊕ κ) := (Sum.inr p.1, p.2)

/-- Gluing of two open terms: the `τ(k)`-th free port of `t` is joined to the `k`-th of `s`. -/
def glue {ι κ : Type} {r : ℕ} (t : OTerm ι r) (s : OTerm κ r) (τ : Equiv.Perm (Fin r)) :
    Diagram (ι ⊕ κ) where
  letters := Sum.elim t.dia.letters s.dia.letters
  edges := t.dia.edges.map (fun e => (liftL e.1, liftL e.2)) ++
    s.dia.edges.map (fun e => (liftR e.1, liftR e.2)) ++
    List.ofFn (fun k => (liftL (t.free (τ k)), liftR (s.free k)))

/-- Disjoint union of two closed diagrams. -/
def Diagram.union {ι κ : Type} (d : Diagram ι) (d' : Diagram κ) : Diagram (ι ⊕ κ) where
  letters := Sum.elim d.letters d'.letters
  edges := d.edges.map (fun e => (liftL e.1, liftL e.2)) ++
    d'.edges.map (fun e => (liftR e.1, liftR e.2))

/-- Relabelling of letters along an equivalence. -/
def Diagram.relabel {ι κ : Type} (e : ι ≃ κ) (d : Diagram ι) : Diagram κ where
  letters := d.letters ∘ e.symm
  edges := d.edges.map (fun q => ((e q.1.1, q.1.2), (e q.2.1, q.2.2)))

/-- Swap of the two ports of a letter when `b` is true. -/
def portFlip (b : Bool) (i : Fin 2) : Fin 2 := if b then 1 - i else i

/-- Reversal of the letters `k` with `f k = true`: the two ports are exchanged and the transpose
flag is toggled. -/
def Diagram.flip {ι : Type} (f : ι → Bool) (d : Diagram ι) : Diagram ι where
  letters := fun k => ((d.letters k).1, xor (f k) (d.letters k).2)
  edges := d.edges.map (fun q => ((q.1.1, portFlip (f q.1.1) q.1.2), (q.2.1, portFlip (f q.2.1) q.2.2)))

/-- The group `𝒢 = {1, σ, θ, σθ}`: `g = (s, t)`, `s` exchanges A and C, `t` transposes. -/
abbrev G := Bool × Bool

/-- Action of `g` on letters of a diagram. -/
def Diagram.gact {ι : Type} (g : G) (d : Diagram ι) : Diagram ι where
  letters := fun k => (if g.1 then (d.letters k).1.swapAC else (d.letters k).1, xor g.2 (d.letters k).2)
  edges := d.edges

/-- Action of `g` on triples: `σ(A,B,C) = (C,B,A)`, `θ(A,B,C) = (Aᵀ,Bᵀ,Cᵀ)`. -/
def tripAct {n : ℕ} (g : G) (X : Trip n) : Trip n :=
  fun l => if g.2 then (X (if g.1 then l.swapAC else l))ᵀ else X (if g.1 then l.swapAC else l)

/-- Sum over the four images. -/
def Phi {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (d : Diagram ι) (X : Trip n) : ℝ :=
  ∑ g : G, d.eval (tripAct g X)

end Laszlo
