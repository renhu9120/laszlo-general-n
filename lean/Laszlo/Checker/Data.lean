/-
  Certificate data as read from the certificate files (see docs/certificate_format.md (repository root)).
  Pure data; no proofs.
-/
import Laszlo.Diagram

namespace Laszlo

/-- One term of a feature: `coef · (contraction of five letters)`. Ports are numbered
`2k` (row) and `2k+1` (column) for the letter in position `k`. -/
structure TermD where
  coef : Int
  letters : Array Letter
  edges : Array (Nat × Nat)
  free : Array Nat
  deriving Repr, Inhabited

/-- The features of one level `r`. -/
structure LevelD where
  r : Nat
  seeds : Array (Array TermD)
  deriving Repr, Inhabited

/-- One block `(r, λ)` of the certificate. -/
structure BlockD where
  r : Nat
  name : String
  d : Nat
  s2 : Array Rat
  gens : Array (Array Rat)
  free : Array Nat
  piv : Array Nat
  W : Array (Nat × Nat × Rat)
  /-- `M = Mnum / qM`, row-major, `m × m` with `m = free.size`. -/
  Mnum : Array Int
  qM : Nat
  /-- Witness: `R = Rnum / 2^e` (row-major, `m × m`), `δ = dnum / 2^(2e)`. -/
  e : Nat
  dnum : Nat
  Rnum : Array Int
  deriving Inhabited

structure Cert where
  levels : Array LevelD
  blocks : Array BlockD
  deriving Inhabited

/-! ### Conversion of terms to open terms on five letters -/

/-- Port number `p` as a port of a five-letter term (total: reduced modulo 10). -/
def portOf (p : Nat) : Port (Fin 5) :=
  (⟨(p / 2) % 5, Nat.mod_lt _ (by decide)⟩, ⟨p % 2, Nat.mod_lt _ (by decide)⟩)

def TermD.toOTerm (t : TermD) (r : Nat) : OTerm (Fin 5) r where
  dia :=
    { letters := fun k => (t.letters.getD k.val .A, false)
      edges := t.edges.toList.map (fun e => (portOf e.1, portOf e.2)) }
  free := fun k => portOf (t.free.getD k.val 0)

end Laszlo
