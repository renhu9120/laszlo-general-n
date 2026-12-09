/-
  Laszlo's inequality for three real square matrices: the statement layer.

  This file contains only the mathematical definitions used in the public theorems.
  It does not import the certificate checker.
-/
import Mathlib

namespace Laszlo

open Matrix BigOperators

/-- Real square matrices of order `n`. -/
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Squared Frobenius norm `‖X‖² = tr(Xᵀ X)`. -/
def frobSq {n : ℕ} (X : Sq n) : ℝ := Matrix.trace (Xᵀ * X)

/-- Commutator `[X, Y] = XY - YX`. -/
def comm {n : ℕ} (X Y : Sq n) : Sq n := X * Y - Y * X

/-- `D(A,B,C) = A[B,C] + B[C,A] + C[A,B]`. -/
def D {n : ℕ} (A B C : Sq n) : Sq n := A * comm B C + B * comm C A + C * comm A B

/-- `S(A,B,C) = ‖A‖²‖[B,C]‖² + ‖B‖²‖[C,A]‖² + ‖C‖²‖[A,B]‖²`. -/
def S {n : ℕ} (A B C : Sq n) : ℝ :=
  frobSq A * frobSq (comm B C) + frobSq B * frobSq (comm C A) + frobSq C * frobSq (comm A B)

/-- Laszlo's inequality with constant `3/2`, for every order `n` (including `n = 0`). -/
def LaszloIneq : Prop :=
  ∀ (n : ℕ) (A B C : Sq n), frobSq (D A B C) ≤ (3 / 2 : ℝ) * S A B C

/-- The form of the statement in the manuscript: every order `n ≥ 1`. -/
def LaszloIneqPos : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (A B C : Sq n), frobSq (D A B C) ≤ (3 / 2 : ℝ) * S A B C

/-- Sharpness: in every order `n ≥ 2` no constant smaller than `3/2` works. -/
def LaszloSharp : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ k : ℝ, k < 3 / 2 → ∃ A B C : Sq n, k * S A B C < frobSq (D A B C)

/-- `frobSq` is the sum of the squares of the entries. -/
theorem frobSq_eq_sum_sq {n : ℕ} (X : Sq n) : frobSq X = ∑ i, ∑ j, X i j ^ 2 := by
  unfold frobSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem frobSq_nonneg {n : ℕ} (X : Sq n) : 0 ≤ frobSq X := by
  rw [frobSq_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem frobSq_eq_zero_iff {n : ℕ} (X : Sq n) : frobSq X = 0 ↔ X = 0 := by
  rw [frobSq_eq_sum_sq]
  constructor
  · intro h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (X i j))).1 h i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (X i j))).1 h1 j
      (Finset.mem_univ _)
    simpa using h2
  · rintro rfl
    simp

theorem S_nonneg {n : ℕ} (A B C : Sq n) : 0 ≤ S A B C := by
  unfold S
  have := frobSq_nonneg A; have := frobSq_nonneg B; have := frobSq_nonneg C
  have := frobSq_nonneg (comm B C); have := frobSq_nonneg (comm C A)
  have := frobSq_nonneg (comm A B)
  positivity

/-- The manuscript form follows from the all-orders form. -/
theorem laszloIneqPos_of_laszloIneq (h : LaszloIneq) : LaszloIneqPos :=
  fun n _ A B C => h n A B C

end Laszlo
