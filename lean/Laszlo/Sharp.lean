/-
  Sharpness of the constant 3/2 (Theorem 1.1, second assertion).
  The three 2×2 matrices E₁, E₂, E₃ of the manuscript, bordered by zeros.
-/
import Laszlo.Statement

namespace Laszlo

open Matrix BigOperators

/-- Border a `2×2` matrix by zeros to order `m + 2`. -/
def pad {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) : Sq (m + 2) :=
  Matrix.of fun i j => if h : i.val < 2 ∧ j.val < 2 then M ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

lemma sum_fin_add_two {m : ℕ} (f : Fin (m + 2) → ℝ) (hf : ∀ i : Fin (m + 2), 2 ≤ i.val → f i = 0) :
    ∑ i, f i = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have : ∑ i : Fin m, f i.succ.succ = 0 :=
    Finset.sum_eq_zero fun i _ => hf _ (by simp [Fin.val_succ])
  rw [this, add_zero]
  rfl

lemma pad_apply_zero_left {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (m + 2))
    (hi : 2 ≤ i.val) : pad M i j = 0 := by
  simp [pad, Matrix.of_apply]; omega

lemma pad_apply_zero_right {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (m + 2))
    (hj : 2 ≤ j.val) : pad M i j = 0 := by
  simp [pad, Matrix.of_apply]; omega

lemma pad_mul {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    (pad M : Sq (m + 2)) * pad N = pad (M * N) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_add_two _ (fun k hk => by rw [pad_apply_zero_right _ _ _ hk, zero_mul])]
  simp only [pad, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  split_ifs <;> simp_all <;> first | rfl | omega

lemma pad_sub {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    (pad (M - N) : Sq (m + 2)) = pad M - pad N := by
  ext i j; simp only [pad, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma pad_add {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    (pad (M + N) : Sq (m + 2)) = pad M + pad N := by
  ext i j; simp only [pad, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma frobSq_pad {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) : frobSq (pad M : Sq (m + 2)) = frobSq M := by
  rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq,
    sum_fin_add_two _ (fun i hi => Finset.sum_eq_zero fun j _ => by
      rw [pad_apply_zero_left _ _ _ hi]; ring)]
  rw [sum_fin_add_two _ (fun j hj => by rw [pad_apply_zero_right _ _ _ hj]; ring),
    sum_fin_add_two _ (fun j hj => by rw [pad_apply_zero_right _ _ _ hj]; ring)]
  simp [Fin.sum_univ_two, pad, Matrix.of_apply]

lemma comm_pad {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    comm (pad M : Sq (m + 2)) (pad N) = pad (comm M N) := by
  simp only [comm, pad_mul, pad_sub]

lemma D_pad {m : ℕ} (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    D (pad A : Sq (m + 2)) (pad B) (pad C) = pad (D A B C) := by
  simp only [D, comm_pad, pad_mul, pad_add]

lemma S_pad {m : ℕ} (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    S (pad A : Sq (m + 2)) (pad B) (pad C) = S A B C := by
  simp only [S, comm_pad, frobSq_pad]

def E₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def E₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def E₃ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

lemma frobSq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobSq M = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  rw [frobSq_eq_sum_sq]; simp [Fin.sum_univ_two]; ring

lemma D_E : frobSq (D E₁ E₂ E₃) = 72 := by
  rw [frobSq_fin_two]
  simp [D, comm, E₁, E₂, E₃, Matrix.mul_fin_two]
  norm_num

lemma S_E : S E₁ E₂ E₃ = 48 := by
  simp only [S, frobSq_fin_two]
  simp [comm, E₁, E₂, E₃, Matrix.mul_fin_two]
  norm_num

theorem laszloSharp : LaszloSharp := by
  intro n hn k hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨pad E₁, pad E₂, pad E₃, ?_⟩
  rw [D_pad, S_pad, frobSq_pad, D_E, S_E]
  linarith

/-- The example attains equality with `S ≠ 0`. -/
theorem sharp_example (m : ℕ) :
    S (pad E₁ : Sq (m + 2)) (pad E₂) (pad E₃) = 48 ∧
    frobSq (D (pad E₁ : Sq (m + 2)) (pad E₂) (pad E₃)) = 72 := by
  rw [D_pad, S_pad, frobSq_pad, D_E, S_E]; exact ⟨rfl, rfl⟩

end Laszlo
