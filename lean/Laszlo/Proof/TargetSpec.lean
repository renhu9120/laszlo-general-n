/-
  The target `T* = 16 ‖B‖⁴ ((3/2) S − ‖D‖²)` as a combination of glued diagrams, and its
  invariance under `𝒢`.
-/
import Laszlo.Checker.Check
import Laszlo.Criterion

namespace Laszlo

open Matrix BigOperators

namespace TargetSpec

variable {n : ℕ}

/-! ### Entrywise inner product of matrices -/

/-- `⟨Y, Z⟩ = Σ_{ij} Y_ij Z_ij`. -/
def ip (Y Z : Sq n) : ℝ := ∑ i, ∑ j, Y i j * Z i j

theorem ip_add_left (Y Z W : Sq n) : ip (Y + Z) W = ip Y W + ip Z W := by
  simp only [ip, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem ip_sub_left (Y Z W : Sq n) : ip (Y - Z) W = ip Y W - ip Z W := by
  simp only [ip, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem ip_add_right (Y Z W : Sq n) : ip W (Y + Z) = ip W Y + ip W Z := by
  simp only [ip, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip_sub_right (Y Z W : Sq n) : ip W (Y - Z) = ip W Y - ip W Z := by
  simp only [ip, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem frobSq_eq_ip (Y : Sq n) : frobSq Y = ip Y Y := by
  rw [frobSq_eq_sum_sq]
  simp only [ip, sq]

/-! ### Collapsing constrained sums -/

theorem sum_collapse {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (f : α → ℝ)
    (mk : β → α) (hinj : Function.Injective mk) (hf0 : ∀ v, (∀ k, v ≠ mk k) → f v = 0) :
    ∑ v, f v = ∑ k, f (mk k) := by
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  apply hf0
  intro k hk
  exact hv (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk.symm⟩)

theorem sum_cons {m : ℕ} (f : (Fin (m + 1) → Fin n) → ℝ) :
    ∑ x, f x = ∑ a, ∑ y : Fin m → Fin n, f (Fin.cons a y) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_fin0 (f : (Fin 0 → Fin n) → ℝ) : ∑ y, f y = f (fun i => i.elim0) := by
  rw [Fintype.sum_unique]
  congr 1

theorem tinner8 (P Q R W P' Q' R' W' : Sq n) :
    ∑ x : Fin 8 → Fin n,
      (P (x 0) (x 1) * Q (x 2) (x 3) * R (x 4) (x 5) * W (x 6) (x 7)) *
      (P' (x 0) (x 1) * Q' (x 2) (x 3) * R' (x 4) (x 5) * W' (x 6) (x 7)) =
      ip W W' * ip R R' * ip Q Q' * ip P P' := by
  simp only [sum_cons, sum_fin0]
  simp only [ip, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  refine Finset.sum_congr rfl fun a1 _ => ?_
  refine Finset.sum_congr rfl fun a2 _ => ?_
  refine Finset.sum_congr rfl fun a3 _ => ?_
  refine Finset.sum_congr rfl fun a4 _ => ?_
  refine Finset.sum_congr rfl fun a5 _ => ?_
  refine Finset.sum_congr rfl fun a6 _ => ?_
  refine Finset.sum_congr rfl fun a7 _ => ?_
  show (P a0 a1 * Q a2 a3 * R a4 a5 * W a6 a7) *
      (P' a0 a1 * Q' a2 a3 * R' a4 a5 * W' a6 a7) = _
  ring

theorem tinner6 (P Q R P' Q' R' : Sq n) :
    ∑ x : Fin 6 → Fin n,
      (P (x 0) (x 1) * Q (x 2) (x 3) * R (x 4) (x 5)) *
      (P' (x 0) (x 1) * Q' (x 2) (x 3) * R' (x 4) (x 5)) =
      ip R R' * ip Q Q' * ip P P' := by
  simp only [sum_cons, sum_fin0]
  simp only [ip, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  refine Finset.sum_congr rfl fun a1 _ => ?_
  refine Finset.sum_congr rfl fun a2 _ => ?_
  refine Finset.sum_congr rfl fun a3 _ => ?_
  refine Finset.sum_congr rfl fun a4 _ => ?_
  refine Finset.sum_congr rfl fun a5 _ => ?_
  show (P a0 a1 * Q a2 a3 * R a4 a5) * (P' a0 a1 * Q' a2 a3 * R' a4 a5) = _
  ring

/-! ### The two term shapes -/

/-- Port assignment of the comm shape with internal index `k`. -/
def vC (x : Fin 8 → Fin n) (k : Fin n) : Port (Fin 5) → Fin n := fun p =>
  (![![x 0, x 1], ![x 2, x 3], ![x 4, x 5], ![x 6, k], ![k, x 7]] : Fin 5 → Fin 2 → Fin n) p.1 p.2

/-- Port assignment of the D shape with internal indices `k`. -/
def vD (x : Fin 6 → Fin n) (k : Fin n × Fin n) : Port (Fin 5) → Fin n := fun p =>
  (![![x 0, x 1], ![x 2, x 3], ![x 4, k.1], ![k.1, k.2], ![k.2, x 5]] :
    Fin 5 → Fin 2 → Fin n) p.1 p.2

theorem freeC_eq (a b c d e : Letter) :
    ((mkTerm 1 [a, b, c, d, e] [(7, 8)] [0, 1, 2, 3, 4, 5, 6, 9]).toOTerm 8).free =
      ![portOf 0, portOf 1, portOf 2, portOf 3, portOf 4, portOf 5, portOf 6, portOf 9] := by
  funext j
  fin_cases j <;> rfl

theorem freeD_eq (a b c d e : Letter) :
    ((mkTerm 1 [a, b, c, d, e] [(5, 6), (7, 8)] [0, 1, 2, 3, 4, 9]).toOTerm 6).free =
      ![portOf 0, portOf 1, portOf 2, portOf 3, portOf 4, portOf 9] := by
  funext j
  fin_cases j <;> rfl

theorem eval_commShape (X : Trip n) (a b c d e : Letter) (x : Fin 8 → Fin n) :
    ((mkTerm 1 [a, b, c, d, e] [(7, 8)] [0, 1, 2, 3, 4, 5, 6, 9]).toOTerm 8).eval X x =
      X a (x 0) (x 1) * X b (x 2) (x 3) * X c (x 4) (x 5) * (X d * X e) (x 6) (x 7) := by
  unfold OTerm.eval
  simp only [freeC_eq]
  rw [sum_collapse _ (vC x) (fun k1 k2 h => congrFun h ((3 : Fin 5), (1 : Fin 2)))]
  · refine (Finset.sum_congr rfl fun k _ => if_pos ?_).trans ?_
    · refine ⟨?_, ?_⟩
      · intro e he
        simp [TermD.toOTerm, mkTerm] at he
        subst he
        rfl
      · intro j
        fin_cases j <;> rfl
    · simp only [weight, Fin.prod_univ_five, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show X a (x 0) (x 1) * X b (x 2) (x 3) * X c (x 4) (x 5) * X d (x 6) k * X e k (x 7) = _
      ring
  · intro v hv
    rw [if_neg]
    rintro ⟨hE, hF⟩
    have he := hE (portOf 7, portOf 8) (by simp [TermD.toOTerm, mkTerm])
    apply hv (v ((3 : Fin 5), (1 : Fin 2)))
    funext p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl | exact he.symm | exact hF 0 | exact hF 1 | exact hF 2 | exact hF 3
      | exact hF 4 | exact hF 5 | exact hF 6 | exact hF 7

theorem eval_DShape (X : Trip n) (a b c d e : Letter) (x : Fin 6 → Fin n) :
    ((mkTerm 1 [a, b, c, d, e] [(5, 6), (7, 8)] [0, 1, 2, 3, 4, 9]).toOTerm 6).eval X x =
      X a (x 0) (x 1) * X b (x 2) (x 3) * (X c * X d * X e) (x 4) (x 5) := by
  unfold OTerm.eval
  simp only [freeD_eq]
  rw [sum_collapse _ (vD x) (fun k1 k2 h => Prod.ext (congrFun h ((2 : Fin 5), (1 : Fin 2)))
    (congrFun h ((3 : Fin 5), (1 : Fin 2))))]
  · refine (Finset.sum_congr rfl fun k _ => if_pos ?_).trans ?_
    · refine ⟨?_, ?_⟩
      · intro e he
        simp [TermD.toOTerm, mkTerm] at he
        rcases he with he | he <;> subst he <;> rfl
      · intro j
        fin_cases j <;> rfl
    · rw [Fintype.sum_prod_type]
      simp only [weight, Fin.prod_univ_five, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      show X a (x 0) (x 1) * X b (x 2) (x 3) * X c (x 4) m * X d m l * X e l (x 5) = _
      ring
  · intro v hv
    rw [if_neg]
    rintro ⟨hE, hF⟩
    have he1 := hE (portOf 5, portOf 6) (by simp [TermD.toOTerm, mkTerm])
    have he2 := hE (portOf 7, portOf 8) (by simp [TermD.toOTerm, mkTerm])
    apply hv (v ((2 : Fin 5), (1 : Fin 2)), v ((3 : Fin 5), (1 : Fin 2)))
    funext p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl | exact he1.symm | exact he2.symm | exact hF 0 | exact hF 1 | exact hF 2
      | exact hF 3 | exact hF 4 | exact hF 5

theorem eval_targetDiag (r : ℕ) (x : Int × TermD × TermD) (X : Trip n) :
    (targetDiag r x).eval X = tinner ((x.2.1.toOTerm r).eval X) ((x.2.2.toOTerm r).eval X) := by
  unfold targetDiag
  rw [← tinner_glue]
  rfl

theorem glue_comm (X : Trip n) (k : ℤ) (a b c d e a' b' c' d' e' : Letter) :
    (targetDiag 8 (k, mkTerm 1 [a, b, c, d, e] [(7, 8)] [0, 1, 2, 3, 4, 5, 6, 9],
      mkTerm 1 [a', b', c', d', e'] [(7, 8)] [0, 1, 2, 3, 4, 5, 6, 9])).eval X =
      ip (X a) (X a') * ip (X b) (X b') * ip (X c) (X c') * ip (X d * X e) (X d' * X e') := by
  rw [eval_targetDiag]
  unfold tinner
  simp only [eval_commShape]
  rw [tinner8]
  ring

theorem glue_D (X : Trip n) (k : ℤ) (a b c d e a' b' c' d' e' : Letter) :
    (targetDiag 6 (k, mkTerm 1 [a, b, c, d, e] [(5, 6), (7, 8)] [0, 1, 2, 3, 4, 9],
      mkTerm 1 [a', b', c', d', e'] [(5, 6), (7, 8)] [0, 1, 2, 3, 4, 9])).eval X =
      ip (X a) (X a') * ip (X b) (X b') * ip (X c * X d * X e) (X c' * X d' * X e') := by
  rw [eval_targetDiag]
  unfold tinner
  simp only [eval_DShape]
  rw [tinner6]
  ring

theorem D_words (A B C : Sq n) :
    D A B C = A * B * C + B * C * A + C * A * B - A * C * B - B * A * C - C * B * A := by
  simp only [D, comm]
  noncomm_ring

/-! ### Invariance helpers -/

theorem frobSq_neg (Y : Sq n) : frobSq (-Y) = frobSq Y := by
  simp only [frobSq_eq_sum_sq, Matrix.neg_apply, neg_sq]

theorem frobSq_transpose (Y : Sq n) : frobSq Yᵀ = frobSq Y := by
  rw [frobSq_eq_sum_sq, frobSq_eq_sum_sq, Finset.sum_comm]
  rfl

theorem frobSq_comm_swap (Y Z : Sq n) : frobSq (comm Y Z) = frobSq (comm Z Y) := by
  have : comm Y Z = -comm Z Y := by simp only [comm, neg_sub]
  rw [this, frobSq_neg]

theorem comm_transpose (Y Z : Sq n) : comm Yᵀ Zᵀ = -(comm Y Z)ᵀ := by
  simp only [comm, Matrix.transpose_sub, Matrix.transpose_mul, neg_sub]

theorem D_swap (A B C : Sq n) : D C B A = -D A B C := by
  simp only [D, comm]
  noncomm_ring

theorem D_transpose (A B C : Sq n) : D Aᵀ Bᵀ Cᵀ = -(D A B C)ᵀ := by
  have hJ : comm B C * A + comm C A * B + comm A B * C = D A B C := by
    simp only [D, comm]
    noncomm_ring
  rw [← hJ]
  simp only [D, comm, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul]
  noncomm_ring

/-- `T*` as a function of three matrices. -/
noncomputable def T3 (A B C : Sq n) : ℝ :=
  16 * frobSq B ^ 2 * ((3 / 2 : ℝ) * S A B C - frobSq (D A B C))

theorem T3_swap (A B C : Sq n) : T3 C B A = T3 A B C := by
  unfold T3 S
  rw [D_swap, frobSq_neg, frobSq_comm_swap B A, frobSq_comm_swap A C, frobSq_comm_swap C B]
  ring

theorem T3_transpose (A B C : Sq n) : T3 Aᵀ Bᵀ Cᵀ = T3 A B C := by
  unfold T3 S
  simp only [D_transpose, comm_transpose, frobSq_neg, frobSq_transpose]

end TargetSpec

open TargetSpec

theorem tstar_eq {n : ℕ} (X : Trip n) :
    Tstar X = (targetComm.map (fun x => (x.1 : ℝ) * (targetDiag 8 x).eval X)).sum +
      (targetD.map (fun x => (x.1 : ℝ) * (targetDiag 6 x).eval X)).sum := by
  simp only [targetComm, targetD, commWords, dWords, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.sum_cons, List.sum_nil, glue_comm, glue_D]
  rw [Tstar, S, D_words]
  simp only [frobSq_eq_ip, comm, ip_add_left, ip_sub_left, ip_add_right, ip_sub_right]
  push_cast
  ring

theorem tstar_tripAct {n : ℕ} (g : G) (X : Trip n) : Tstar (tripAct g X) = Tstar X := by
  have hT : ∀ Y : Trip n, Tstar Y = T3 (Y .A) (Y .B) (Y .C) := fun Y => rfl
  rcases g with ⟨a, b⟩
  cases a <;> cases b <;>
    simp only [hT, tripAct, Letter.swapAC, Bool.false_eq_true, ↓reduceIte]
  · exact T3_transpose _ _ _
  · exact T3_swap _ _ _
  · rw [T3_transpose, T3_swap]

end Laszlo
