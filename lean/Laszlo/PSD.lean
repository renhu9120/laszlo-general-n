/-
  Positive semidefiniteness from an exact witness (Lemma 5.2), and congruence.
-/
import Laszlo.Positivity

namespace Laszlo

open Matrix BigOperators

/-- The quadratic form as a dot product. -/
lemma quadForm_eq_dotProduct {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ) (u : ι → ℝ) :
    ∑ p, ∑ q, u p * P p q * u q = u ⬝ᵥ (P *ᵥ u) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- Congruence preserves nonnegativity of the quadratic form. -/
theorem quadNonneg_conj {ι κ : Type} [Fintype ι] [Fintype κ] (V : Matrix ι κ ℝ)
    (M : Matrix κ κ ℝ) (hM : QuadNonneg M) : QuadNonneg (V * M * Vᵀ) := by
  intro u
  have h := hM (u ᵥ* V)
  rw [quadForm_eq_dotProduct] at h
  rw [quadForm_eq_dotProduct, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    mulVec_transpose]
  exact h

/-- Nonnegativity of the quadratic form is preserved by a positive scalar factor. -/
theorem quadNonneg_smul {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hM : QuadNonneg M) : QuadNonneg (c • M) := by
  intro u
  have h := hM u
  have e : ∑ p, ∑ q, u p * (c • M) p q * u q = c * ∑ p, ∑ q, u p * M p q * u q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact mul_nonneg hc h

/-- `uᵀ (RᵀR) u ≥ 0`. -/
lemma quadForm_transpose_mul_self_nonneg {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) : 0 ≤ ∑ i, ∑ j, u i * (Rᵀ * R) i j * u j := by
  have h1 : QuadNonneg (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro w
    rw [quadForm_eq_dotProduct, one_mulVec]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have h := quadNonneg_conj Rᵀ 1 h1 u
  simpa [Matrix.mul_one, Matrix.transpose_transpose] using h

/-- Cauchy–Schwarz bound for a bilinear form by its Frobenius norm. -/
lemma bilin_sq_le {m : ℕ} (E : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    (∑ i, ∑ j, u i * E i j * u j) ^ 2 ≤
      (∑ i, ∑ j, E i j ^ 2) * (∑ i, u i ^ 2) ^ 2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
    (fun x => E x.1 x.2) (fun x => u x.1 * u x.2)
  simp only [← Finset.univ_product_univ, Finset.sum_product] at cs
  have e1 : ∑ i, ∑ j, u i * E i j * u j = ∑ i, ∑ j, E i j * (u i * u j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ i : Fin m, ∑ j : Fin m, (u i * u j) ^ 2 = (∑ i, u i ^ 2) ^ 2 := by
    rw [sq (∑ i, u i ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, ← e2]
  exact cs

/-- If `‖M − RᵀR − δI‖_F² ≤ δ²` with `δ ≥ 0`, then `uᵀ M u ≥ 0` for all `u`. -/
theorem quadNonneg_of_witness {m : ℕ} (M R : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hE : ∑ i, ∑ j, (M i j - (Rᵀ * R) i j - (if i = j then δ else 0)) ^ 2 ≤ δ ^ 2) :
    QuadNonneg M := by
  intro u
  let E : Matrix (Fin m) (Fin m) ℝ :=
    fun i j => M i j - (Rᵀ * R) i j - (if i = j then δ else 0)
  let N : ℝ := ∑ i, u i ^ 2
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have hRR := quadForm_transpose_mul_self_nonneg R u
  have hdiag : ∑ i, ∑ j, u i * (if i = j then δ else 0) * u j = δ * N := by
    show _ = δ * ∑ i, u i ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  have split : ∑ i, ∑ j, u i * M i j * u j =
      ∑ i, ∑ j, u i * (Rᵀ * R) i j * u j + δ * N + ∑ i, ∑ j, u i * E i j * u j := by
    rw [← hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [E]
    ring
  have hcs := bilin_sq_le E u
  have hFro : ∑ i, ∑ j, E i j ^ 2 ≤ δ ^ 2 := hE
  have hX : (∑ i, ∑ j, u i * E i j * u j) ^ 2 ≤ (δ * N) ^ 2 := by
    calc (∑ i, ∑ j, u i * E i j * u j) ^ 2 ≤ (∑ i, ∑ j, E i j ^ 2) * N ^ 2 := hcs
      _ ≤ δ ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_right hFro (sq_nonneg N)
      _ = (δ * N) ^ 2 := by ring
  have hδN : 0 ≤ δ * N := mul_nonneg hδ hN0
  have hXlow : -(δ * N) ≤ ∑ i, ∑ j, u i * E i j * u j :=
    (abs_le_of_sq_le_sq' hX hδN).1
  rw [split]
  linarith

end Laszlo
