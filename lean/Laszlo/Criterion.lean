/-
  The certificate criterion (Theorem 3.5 of the manuscript) in the form used by the checker.

  A block consists of signed features (lists of open terms on five letters), a quadratic-form
  nonnegative matrix `P`, a multiplicative table `T` orthogonal for `diag(1/h)`, and a scalar
  `c ≥ 0`.  If the sum over blocks and over the four images of the block forms equals
  `16 ‖B‖⁴ ((3/2) S − ‖D‖²)` for all triples of all orders, then Laszlo's inequality holds.
-/
import Laszlo.Positivity
import Laszlo.DiagramLemmas

noncomputable section

namespace Laszlo

open Matrix BigOperators

/-- `T* = 16 ‖B‖⁴ ((3/2) S − ‖D‖²)`. -/
def Tstar {n : ℕ} (X : Trip n) : ℝ :=
  16 * frobSq (X .B) ^ 2 * ((3 / 2 : ℝ) * S (X .A) (X .B) (X .C) - frobSq (D (X .A) (X .B) (X .C)))

/-- A signed feature: a formal integer combination of open terms on five letters. -/
abbrev Feature (r : ℕ) := List (ℤ × OTerm (Fin 5) r)

def Feature.eval {n r : ℕ} (F : Feature r) (X : Trip n) : Tensor n r :=
  fun x => (F.map (fun ct => (ct.1 : ℝ) * ct.2.eval X x)).sum

/-- A block over the reals. -/
structure BlockR where
  r : ℕ
  N : ℕ
  d : ℕ
  F : Fin N → Feature r
  P : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ
  T : Equiv.Perm (Fin r) → Matrix (Fin d) (Fin d) ℝ
  h : Fin d → ℝ
  c : ℝ

/-- Validity of a block: the hypotheses of block positivity. -/
structure BlockR.Valid (β : BlockR) : Prop where
  quad : QuadNonneg β.P
  mul : ∀ σ τ, β.T (σ * τ) = β.T σ * β.T τ
  hpos : ∀ i, 0 < β.h i
  orth : ∀ σ, (β.T σ)ᵀ * Matrix.diagonal (fun i => (β.h i)⁻¹) * β.T σ =
    Matrix.diagonal (fun i => (β.h i)⁻¹)
  cnonneg : 0 ≤ β.c

/-- The form of a block. -/
def BlockR.form (β : BlockR) {n : ℕ} (X : Trip n) : ℝ :=
  ∑ a, ∑ b, ∑ τ, β.c * yCoef β.P β.T β.h a b τ * tinner ((β.F a).eval X) (tact τ ((β.F b).eval X))

theorem BlockR.form_nonneg (β : BlockR) (hv : β.Valid) {n : ℕ} (X : Trip n) : 0 ≤ β.form X := by
  have h0 := block_nonneg β.P hv.quad β.T hv.mul β.h hv.hpos hv.orth (fun a => (β.F a).eval X)
  have : β.form X = β.c * ∑ a, ∑ b, ∑ τ,
      yCoef β.P β.T β.h a b τ * tinner ((β.F a).eval X) (tact τ ((β.F b).eval X)) := by
    simp only [BlockR.form, Finset.mul_sum, mul_assoc]
  rw [this]
  exact mul_nonneg hv.cnonneg h0

/-- The criterion: a valid family of blocks whose image-summed forms equal `T*` proves the
inequality in every order. -/
theorem laszlo_of_blocks (blocks : List BlockR) (hv : ∀ β ∈ blocks, β.Valid)
    (hid : ∀ (n : ℕ) (X : Trip n),
      (blocks.map (fun β => ∑ g : G, β.form (tripAct g X))).sum = Tstar X) :
    LaszloIneq := by
  intro n A B C
  have hT : 0 ≤ Tstar (trip A B C) := by
    rw [← hid n (trip A B C)]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hx
    exact Finset.sum_nonneg fun g _ => β.form_nonneg (hv β hβ) _
  have hB : 0 ≤ frobSq B := frobSq_nonneg B
  rcases hB.lt_or_eq with hpos | hzero
  · have h16 : 0 < 16 * frobSq B ^ 2 := by positivity
    have : 0 ≤ (3 / 2 : ℝ) * S A B C - frobSq (D A B C) := by
      have hT' : 0 ≤ 16 * frobSq B ^ 2 * ((3 / 2 : ℝ) * S A B C - frobSq (D A B C)) := hT
      exact (mul_nonneg_iff_of_pos_left h16).1 hT'
    linarith
  · have hB0 : B = 0 := (frobSq_eq_zero_iff B).1 hzero.symm
    subst hB0
    have hD : D A 0 C = 0 := by simp [D, comm]
    rw [hD]
    have := S_nonneg A 0 C
    have h0 : frobSq (0 : Sq n) = 0 := (frobSq_eq_zero_iff 0).2 rfl
    rw [h0]; linarith

end Laszlo

end
