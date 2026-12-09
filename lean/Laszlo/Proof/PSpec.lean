/-
  Specifications of the positive-definiteness check (H2) and of the sparse congruence entries.
-/
import Laszlo.Checker.Check
import Laszlo.PSD
import Laszlo.Proof.RepSpec

namespace Laszlo

open Matrix BigOperators

/-- `M = Mnum / qM` over the reals. -/
noncomputable def BlockD.Mr (blk : BlockD) : Matrix (Fin blk.m) (Fin blk.m) ℝ :=
  fun c c' => (blk.Mnum.getD (c.val * blk.m + c'.val) 0 : ℝ) / blk.qM

/-- The real witness `R = Rnum / 2^e`. -/
noncomputable def BlockD.Rr (blk : BlockD) : Matrix (Fin blk.m) (Fin blk.m) ℝ :=
  fun c c' => (blk.Rnum.getD (c.val * blk.m + c'.val) 0 : ℝ) / (2 : ℝ) ^ blk.e

lemma BlockD.RtR_apply (blk : BlockD) (i j : Fin blk.m) :
    (blk.Rrᵀ * blk.Rr) i j = (∑ k : Fin blk.m, (blk.Rnum.getD (k.val * blk.m + i.val) 0 : ℝ) *
      (blk.Rnum.getD (k.val * blk.m + j.val) 0 : ℝ)) / ((2 : ℝ) ^ blk.e) ^ 2 := by
  rw [Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.transpose_apply, BlockD.Rr]
  ring

theorem pdOK_spec (blk : BlockD) (h : blk.pdOK = true) : QuadNonneg blk.Mr := by
  unfold BlockD.pdOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hd⟩, hs⟩ := h
  simp only [fsum_eq_fin] at hs
  have hsR := (Int.cast_lt (R := ℝ)).mpr hs
  push_cast [Int.cast_ite] at hsR
  set E : ℝ := (2 : ℝ) ^ blk.e with hE
  have hE0 : 0 < E := by positivity
  have hqR : (0 : ℝ) < blk.qM := by exact_mod_cast hq
  have hdR : (0 : ℝ) < blk.dnum := by exact_mod_cast hd
  set K : ℝ := (blk.qM : ℝ) * E ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine quadNonneg_of_witness blk.Mr blk.Rr ((blk.dnum : ℝ) / E ^ 2) (by positivity) ?_
  have hterm : ∀ i j : Fin blk.m,
      (blk.Mr i j - (blk.Rrᵀ * blk.Rr) i j - (if i = j then (blk.dnum : ℝ) / E ^ 2 else 0)) ^ 2 =
        ((blk.Mnum.getD (i.val * blk.m + j.val) 0 : ℝ) * 2 ^ (2 * blk.e) -
          (blk.qM : ℝ) * ∑ k : Fin blk.m, (blk.Rnum.getD (k.val * blk.m + i.val) 0 : ℝ) *
            (blk.Rnum.getD (k.val * blk.m + j.val) 0 : ℝ) -
          (if i.val = j.val then (blk.qM : ℝ) * blk.dnum else 0)) *
        ((blk.Mnum.getD (i.val * blk.m + j.val) 0 : ℝ) * 2 ^ (2 * blk.e) -
          (blk.qM : ℝ) * ∑ k : Fin blk.m, (blk.Rnum.getD (k.val * blk.m + i.val) 0 : ℝ) *
            (blk.Rnum.getD (k.val * blk.m + j.val) 0 : ℝ) -
          (if i.val = j.val then (blk.qM : ℝ) * blk.dnum else 0)) / K ^ 2 := by
    intro i j
    rw [BlockD.RtR_apply, ← hE]
    have h2 : (2 : ℝ) ^ (2 * blk.e) = E ^ 2 := by rw [hE, pow_mul']
    rw [h2]
    have hij : (i = j) ↔ (i.val = j.val) := Fin.ext_iff
    simp only [BlockD.Mr]
    by_cases h : i = j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hij.mp h)), hK]
      field_simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (fun e => h (hij.mpr e))), hK]
      field_simp
      ring
  simp only [hterm, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  have : ((blk.dnum : ℝ) / E ^ 2) ^ 2 * K ^ 2 = ((blk.qM : ℝ) * blk.dnum) ^ 2 := by
    rw [hK]; field_simp
  rw [this]
  exact hsR.le

/-- `V` defined by sparse integer rows over the denominator `q`. -/
noncomputable def Vr {m N d : ℕ} (rows : Array (List (Fin m × ℤ))) (q : ℕ) :
    Matrix (Fin N × Fin d) (Fin m) ℝ :=
  fun p c => ((rows.getD (p.1.val * d + p.2.val) []).map
    (fun e => if e.1 = c then (e.2 : ℝ) else 0)).sum / q

/-- `M` defined by a row-major integer array over the denominator `q`. -/
noncomputable def Mr' (m : ℕ) (Mnum : Array ℤ) (q : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun c c' => (Mnum.getD (c.val * m + c'.val) 0 : ℝ) / q

lemma sum_fin_listsum {m : ℕ} (L : List (Fin m × ℤ)) (f : Fin m → ℝ) :
    ∑ c, (L.map (fun e => if e.1 = c then (e.2 : ℝ) else 0)).sum * f c =
      (L.map (fun e => (e.2 : ℝ) * f e.1)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem pEntry_spec {m N d : ℕ} (Mnum : Array ℤ) (qM : ℕ) (rows : Array (List (Fin m × ℤ)))
    (qV : ℕ) (hqV : qV ≠ 0) (hqM : qM ≠ 0) (a b : Fin N) (i j : Fin d) :
    (pEntry Mnum m rows (a.val * d + i.val) (b.val * d + j.val) : ℝ) =
      (qV : ℝ) ^ 2 * qM * ((Vr (N := N) (d := d) rows qV) * Mr' m Mnum qM *
        (Vr (N := N) (d := d) rows qV)ᵀ) (a, i) (b, j) := by
  have hqV' : (qV : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqV
  have hqM' : (qM : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqM
  have rhs : ((Vr (N := N) (d := d) rows qV) * Mr' m Mnum qM *
        (Vr (N := N) (d := d) rows qV)ᵀ) (a, i) (b, j) =
      (∑ c, ((rows.getD (a.val * d + i.val) []).map
          (fun e => if e.1 = c then (e.2 : ℝ) else 0)).sum *
        ∑ c', ((rows.getD (b.val * d + j.val) []).map
          (fun e => if e.1 = c' then (e.2 : ℝ) else 0)).sum *
          (Mnum.getD (c.val * m + c'.val) 0 : ℝ)) / ((qV : ℝ) ^ 2 * qM) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [Vr, Mr', Matrix.transpose_apply]
    field_simp
  rw [rhs, mul_div_cancel₀ _ (by positivity)]
  rw [sum_fin_listsum]
  simp only [sum_fin_listsum]
  unfold pEntry
  push_cast [Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e1 _ => ?_
  simp only [Function.comp_apply]
  push_cast [Int.cast_list_sum, List.map_map]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e2 _ => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

theorem BlockD.qV_pos (blk : BlockD) : 0 < blk.qV := by
  unfold BlockD.qV
  rw [← Array.foldl_toList]
  generalize blk.W.toList = l
  suffices H : ∀ q, 0 < q → 0 < l.foldl (fun q w => Nat.lcm q w.2.2.den) q from H 1 one_pos
  induction l with
  | nil => intro q hq; simpa using hq
  | cons w l ih => intro q hq; exact ih _ (Nat.lcm_pos hq (Nat.pos_of_ne_zero w.2.2.den_nz))

end Laszlo
