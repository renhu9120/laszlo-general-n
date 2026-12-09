/-
  The integer `Y` values computed by `blockAcc` are `den · c · yCoef`.
-/
import Laszlo.Proof.Accum
import Laszlo.Proof.RepSpec
import Laszlo.Proof.PSpec

namespace Laszlo

open Matrix BigOperators

/-- The real block matrix `P = V M Vᵀ` of a block for a level with `N` features. -/
noncomputable def BlockD.Preal (blk : BlockD) (N : ℕ) :
    Matrix (Fin N × Fin blk.d) (Fin N × Fin blk.d) ℝ :=
  Vr (N := N) (d := blk.d) (blk.rows N) blk.qV * Mr' blk.m blk.Mnum blk.qM *
    (Vr (N := N) (d := blk.d) (blk.rows N) blk.qV)ᵀ

/-- The real representation table of a block. -/
noncomputable def BlockD.Treal (blk : BlockD) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    Matrix (Fin blk.d) (Fin blk.d) ℝ :=
  (Tq blk.d (blk.table r) σ).map (fun x : ℚ => (x : ℝ))

noncomputable def BlockD.hreal (blk : BlockD) (i : Fin blk.d) : ℝ := ((blk.s2.getD i.val 0 : ℚ) : ℝ)

/-- Integer coefficient table used by `blockContribution`. -/
def BlockD.Cint (blk : BlockD) (r : ℕ) : Array (Array ℤ) :=
  let C := blk.Crat r (blk.table r)
  C.map (fun a => a.map (fun (x : ℚ) => (x * (BlockD.qC C : ℚ)).num))

theorem fsum_sq {α : Type} [AddCommMonoid α] (d : ℕ) (g : ℕ → α) :
    fsum (d * d) g = ∑ i : Fin d, ∑ j : Fin d, g (i.val * d + j.val) := by
  rw [fsum_eq_fin, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ (fun x => ?_)).symm
  rw [finProdFinEquiv_apply_val]
  congr 1
  ring

theorem getD_map_of {α β : Type} (a : Array α) (g : α → β) (k : ℕ) (x : α) (y : β)
    (hg : g x = y) : (a.map g).getD k y = g (a.getD k x) := by
  subst hg
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[k]? <;> rfl

theorem getD_ofFn_idxZ {d : ℕ} (f : Fin (d * d) → ℤ) (i j : Fin d) :
    (Array.ofFn f).getD (i.val * d + j.val) 0 = f ⟨i.val * d + j.val, idx_lt i j⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (idx_lt i j)]
  rfl

theorem cIntOK_entry (C : Array (Array ℚ)) (q : ℕ) (h : cIntOK C q = true) (t k : ℕ) :
    ((((C.getD t #[]).getD k 0) * (q : ℚ)).num : ℚ) = ((C.getD t #[]).getD k 0) * (q : ℚ) := by
  apply Rat.intCast_num_of_den_eq_one
  unfold cIntOK at h
  rw [Array.all_eq_true'] at h
  have key : ∀ a ∈ C, ∀ x ∈ a, (x * (q : ℚ)).den = 1 := by
    intro a ha x hx
    have := Array.all_eq_true'.1 (h a ha) x hx
    simpa using this
  by_cases ht : t < C.size
  · have e : C.getD t #[] = C[t] := by simp [Array.getD_eq_getD_getElem?, ht]
    rw [e]
    by_cases hk : k < C[t].size
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
      exact key _ (Array.getElem_mem ht) _ (Array.getElem_mem hk)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      simp
  · have e : C.getD t #[] = #[] := by simp [Array.getD_eq_getD_getElem?, ht]
    rw [e]
    simp

theorem Crat_getD (blk : BlockD) (r : ℕ) (tbl : Array (Array ℚ)) (t : ℕ)
    (ht : t < (permList r).length) :
    (blk.Crat r tbl).getD t #[] =
      (amul blk.d (Tarr tbl ((permList r).toArray.getD t 1)) (adiag blk.d blk.s2)).map
        (· * ((blk.d : ℚ) / (Nat.factorial r))) := by
  simp [BlockD.Crat, Array.getD_eq_getD_getElem?, ht]

theorem Crat_entry (blk : BlockD) (r : ℕ) (tbl : Array (Array ℚ)) (t : ℕ)
    (ht : t < (permList r).length) (i j : Fin blk.d) :
    ((blk.Crat r tbl).getD t #[]).getD (i.val * blk.d + j.val) 0 =
      (Tq blk.d tbl ((permList r).toArray.getD t 1) *
        Matrix.diagonal (fun k : Fin blk.d => blk.s2.getD k.val 0)) i j * ((blk.d : ℚ) / (Nat.factorial r)) := by
  rw [Crat_getD blk r tbl t ht, getD_map_of _ _ _ 0 0 (by simp), Tq, ← matOf_adiag, ← matOf_amul]
  rfl

theorem blockY_spec (blk : BlockD) (L : LevelD) (hqM : blk.qM ≠ 0)
    (hC : cIntOK (blk.Crat L.r (blk.table L.r)) (BlockD.qC (blk.Crat L.r (blk.table L.r))) = true)
    (a b : Fin L.N) (t : ℕ) (ht : t < L.nt) :
    (blockY blk.d (pEntry blk.Mnum blk.m (blk.rows L.N)) (blk.Cint L.r) a.val b.val t : ℝ) =
      ((blk.qV : ℝ) ^ 2 * blk.qM * (BlockD.qC (blk.Crat L.r (blk.table L.r)) : ℝ)) *
        (((blk.d : ℝ) / (Nat.factorial L.r)) *
          yCoef (blk.Preal L.N) (blk.Treal L.r) blk.hreal a b ((permList L.r).toArray.getD t 1)) := by
  classical
  set σ := (permList L.r).toArray.getD t 1 with hσ
  set C := blk.Crat L.r (blk.table L.r) with hCdef
  have hqV : blk.qV ≠ 0 := (BlockD.qV_pos blk).ne'
  have hCint : ∀ i j : Fin blk.d,
      ((((blk.Cint L.r).getD t #[]).getD (i.val * blk.d + j.val) 0 : ℤ) : ℝ) =
        (((Tq blk.d (blk.table L.r) σ * Matrix.diagonal (fun k : Fin blk.d => blk.s2.getD k.val 0)) i j *
          ((blk.d : ℚ) / (Nat.factorial L.r)) : ℚ) : ℝ) * (BlockD.qC C : ℝ) := by
    intro i j
    have e1 : ((blk.Cint L.r).getD t #[]).getD (i.val * blk.d + j.val) 0 =
        ((C.getD t #[]).getD (i.val * blk.d + j.val) 0 * (BlockD.qC C : ℚ)).num := by
      unfold BlockD.Cint
      rw [getD_map_of _ _ _ #[] #[] (by simp), getD_map_of _ _ _ 0 0 (by simp)]
    rw [e1, ← Rat.cast_intCast, cIntOK_entry C _ hC, Crat_entry blk _ _ t ht i j]
    push_cast
    ring
  unfold blockY yCoef
  rw [fsum_sq]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_ofFn_idxZ]
  simp only [idx_div, idx_mod]
  rw [hCint, pEntry_spec (N := L.N) _ _ _ _ hqV hqM a b i j]
  simp only [BlockD.Preal, BlockD.Treal, BlockD.hreal, Matrix.mul_diagonal, Matrix.map_apply]
  push_cast
  ring

end Laszlo
