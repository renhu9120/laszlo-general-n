/-
  Block positivity (Lemma 3.3 of the manuscript) in coordinates.

  For a representation table `T : S_r → M_d(ℝ)` which is multiplicative and orthogonal for the
  form `H⁻¹` (`H = diag h`, `h > 0`), and a positive semidefinite matrix `P` indexed by
  `(feature, i)`, the quadratic expression
      Σ_{a,b,τ} y[a,b,τ] ⟨F_a, L_τ F_b⟩,    y[a,b,τ] = Σ_{i,j} P[(a,i),(b,j)] (T(τ) H)[i,j]
  is nonnegative for every family of tensors `F`.
-/
import Laszlo.Diagram

namespace Laszlo

open Matrix BigOperators

/-- Positive semidefiniteness as nonnegativity of the quadratic form (no symmetry required). -/
def QuadNonneg {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ) : Prop :=
  ∀ u : ι → ℝ, 0 ≤ ∑ p, ∑ q, u p * P p q * u q

/-- The coefficients `y[a,b,τ]`. -/
def yCoef {N d r : ℕ} (P : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (T : Equiv.Perm (Fin r) → Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ)
    (a b : Fin N) (τ : Equiv.Perm (Fin r)) : ℝ :=
  ∑ i, ∑ j, P (a, i) (b, j) * (T τ * Matrix.diagonal h) i j

/-! ### Auxiliary lemmas for block positivity -/

theorem tact_tact {n r : ℕ} (σ τ : Equiv.Perm (Fin r)) (T : Tensor n r) :
    tact σ (tact τ T) = tact (σ * τ) T := rfl

theorem tinner_tact {n r : ℕ} (σ : Equiv.Perm (Fin r)) (T U : Tensor n r) :
    tinner (tact σ T) (tact σ U) = tinner T U := by
  unfold tinner tact
  let e : (Fin r → Fin n) ≃ (Fin r → Fin n) :=
    { toFun := fun x => x ∘ σ
      invFun := fun x => x ∘ σ.symm
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

theorem sum_rot3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c :=
        Finset.sum_comm (f := fun a b => ∑ c, f a b c)
    _ = ∑ b, ∑ c, ∑ a, f a b c :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm (f := fun a c => f a b c)

theorem sum_swap4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun (a : α) _ => sum_rot3 (f a)
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := sum_rot3 (fun a c d => ∑ b, f a b c d)

theorem expand_C {N d : ℕ} {X : Type} [Fintype X]
    (P : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (m1 m2 : Fin d → Fin d → ℝ)
    (c : Fin d → ℝ) (u v : Fin N → X → ℝ) :
    ∑ a, ∑ b, (∑ i, ∑ j, P (a, i) (b, j) * ∑ k, m1 k i * c k * m2 k j) * ∑ x, u a x * v b x
      = ∑ k, c k * ∑ x, ∑ p, ∑ q, (m1 k p.2 * u p.1 x) * P p q * (m2 k q.2 * v q.1 x) := by
  conv_lhs => simp only [Finset.sum_mul]
  conv_lhs => simp only [Finset.mul_sum]
  conv_lhs => simp only [Finset.sum_mul]
  conv_rhs => simp only [Fintype.sum_prod_type, Finset.mul_sum]
  conv_rhs => rw [sum_swap4]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_swap4]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem expand_D {Γ K X ι : Type} [Fintype Γ] [Fintype K] [Fintype X] [Fintype ι]
    (c : K → ℝ) (A : Γ → K → X → ι → ℝ) (P : ι → ι → ℝ) :
    ∑ σ, ∑ π, ∑ k, c k * ∑ x, ∑ p, ∑ q, A σ k x p * P p q * A π k x q
      = ∑ k, c k * ∑ x, ∑ p, ∑ q, (∑ σ, A σ k x p) * P p q * (∑ π, A π k x q) := by
  conv_rhs => simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs => rw [sum_swap4]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  exact sum_swap4 (fun σ π p q => c k * (A σ k x p * P p q * A π k x q))

/-- Block positivity. -/
theorem block_nonneg {n N d r : ℕ} (P : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (hP : QuadNonneg P)
    (T : Equiv.Perm (Fin r) → Matrix (Fin d) (Fin d) ℝ)
    (hmul : ∀ σ τ, T (σ * τ) = T σ * T τ)
    (h : Fin d → ℝ) (hpos : ∀ i, 0 < h i)
    (horth : ∀ σ, (T σ)ᵀ * Matrix.diagonal (fun i => (h i)⁻¹) * T σ = Matrix.diagonal (fun i => (h i)⁻¹))
    (F : Fin N → Tensor n r) :
    0 ≤ ∑ a, ∑ b, ∑ τ, yCoef P T h a b τ * tinner (F a) (tact τ (F b)) := by
  classical
  set H : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal h with hH
  set K : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => (h i)⁻¹) with hK
  have hHK : H * K = 1 := by
    rw [hH, hK, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hpos i).ne'
  -- left inverse of `T σ`
  have hleft : ∀ σ, (H * (T σ)ᵀ * K) * T σ = 1 := by
    intro σ
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (T σ)ᵀ, horth σ, hHK]
  have hright : ∀ σ, T σ * (H * (T σ)ᵀ * K) = 1 := fun σ => mul_eq_one_comm.1 (hleft σ)
  have hT1 : T 1 = 1 := by
    have e : T 1 = T 1 * T 1 := by simpa using hmul 1 1
    calc T 1 = (H * (T 1)ᵀ * K * T 1) * T 1 := by rw [hleft, Matrix.one_mul]
      _ = H * (T 1)ᵀ * K * (T 1 * T 1) := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [← e, hleft]
  have hinv : ∀ σ, T σ⁻¹ = H * (T σ)ᵀ * K := by
    intro σ
    calc T σ⁻¹ = T σ⁻¹ * (T σ * (H * (T σ)ᵀ * K)) := by rw [hright, Matrix.mul_one]
      _ = T (σ⁻¹ * σ) * (H * (T σ)ᵀ * K) := by rw [hmul, ← Matrix.mul_assoc]
      _ = H * (T σ)ᵀ * K := by rw [inv_mul_cancel, hT1, Matrix.one_mul]
  have hentry : ∀ σ π i j, (T (σ⁻¹ * π) * H) i j
      = ∑ k, (T σ * H) k i * (h k)⁻¹ * (T π * H) k j := by
    intro σ π i j
    rw [hmul, hinv, hH, hK, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    ring
  -- group averaging
  set S := ∑ a, ∑ b, ∑ τ, yCoef P T h a b τ * tinner (F a) (tact τ (F b)) with hS
  have hA : ∀ σ : Equiv.Perm (Fin r), S = ∑ π : Equiv.Perm (Fin r), ∑ a : Fin N, ∑ b : Fin N,
      yCoef P T h a b (σ⁻¹ * π) * tinner (tact σ (F a)) (tact π (F b)) := by
    intro σ
    rw [hS, sum_rot3 (fun (π : Equiv.Perm (Fin r)) (a : Fin N) (b : Fin N) =>
      yCoef P T h a b (σ⁻¹ * π) * tinner (tact σ (F a)) (tact π (F b)))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ (fun π => ?_)
    rw [Equiv.coe_mulLeft, ← tinner_tact σ (F a), tact_tact, mul_inv_cancel_left]
  have hCD : ∀ σ π : Equiv.Perm (Fin r),
      ∑ a, ∑ b, yCoef P T h a b (σ⁻¹ * π) * tinner (tact σ (F a)) (tact π (F b))
        = ∑ k, (h k)⁻¹ * ∑ x, ∑ p, ∑ q,
            ((T σ * H) k p.2 * tact σ (F p.1) x) * P p q * ((T π * H) k q.2 * tact π (F q.1) x) := by
    intro σ π
    have := expand_C P (fun k i => (T σ * H) k i) (fun k j => (T π * H) k j) (fun k => (h k)⁻¹)
      (fun a x => tact σ (F a) x) (fun b x => tact π (F b) x)
    beta_reduce at this
    simp only [yCoef, ← hH, hentry, tinner]
    exact this
  have key : (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * S
      = ∑ k, (h k)⁻¹ * ∑ x, ∑ p, ∑ q,
          (∑ σ, (T σ * H) k p.2 * tact σ (F p.1) x) * P p q
            * (∑ π, (T π * H) k q.2 * tact π (F q.1) x) := by
    have hD := expand_D (fun k => (h k)⁻¹) (fun σ k x p => (T σ * H) k p.2 * tact σ (F p.1) x) P
    beta_reduce at hD
    rw [← hD]
    calc (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * S = ∑ _σ : Equiv.Perm (Fin r), S := by
          simp [Finset.sum_const, Finset.card_univ]
      _ = _ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hA σ]
          exact Finset.sum_congr rfl fun π _ => hCD σ π
  have hR : 0 ≤ (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * S := by
    rw [key]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.2 (hpos k).le) ?_
    exact Finset.sum_nonneg fun x _ => hP _
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast Fintype.card_pos)).1 hR

/-- Adjacent transposition `s_k = (k, k+1)` in `S_{m+1}`. -/
def adjSwap {m : ℕ} (k : Fin m) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.swap k.castSucc k.succ

/-- A table that is the identity at `1` and satisfies all generator transitions
`T(σ s_k) = T(σ) g_k` is multiplicative. -/
theorem table_mul {m d : ℕ} {R : Type} [Ring R]
    (T : Equiv.Perm (Fin (m + 1)) → Matrix (Fin d) (Fin d) R) (g : Fin m → Matrix (Fin d) (Fin d) R)
    (h1 : T 1 = 1) (htr : ∀ σ k, T (σ * adjSwap k) = T σ * g k) :
    ∀ σ τ, T (σ * τ) = T σ * T τ := by
  intro σ τ
  revert σ
  induction τ using Submonoid.induction_of_closure_eq_top_right
    (Equiv.Perm.mclosure_swap_castSucc_succ m) with
  | one => intro σ; rw [mul_one, h1, Matrix.mul_one]
  | mul_right τ s hs ih =>
    obtain ⟨k, rfl⟩ := hs
    intro σ
    have e : ∀ ρ : Equiv.Perm (Fin (m + 1)), T (ρ * Equiv.swap k.castSucc k.succ) = T ρ * g k :=
      fun ρ => htr ρ k
    rw [← mul_assoc, e, ih, e, Matrix.mul_assoc]

end Laszlo
