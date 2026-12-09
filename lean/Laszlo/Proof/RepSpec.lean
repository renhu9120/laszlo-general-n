/-
  Specifications of the array matrix helpers, of the permutation enumeration and of the
  representation checks (H1).
-/
import Laszlo.Checker.Check
import Laszlo.Positivity

namespace Laszlo

open Matrix BigOperators

theorem fsum_eq {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    fsum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [fsum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [fsum, Nat.fold_succ]

theorem fsum_eq_fin {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    fsum n f = ∑ i : Fin n, f i.val := by
  rw [fsum_eq, Fin.sum_univ_eq_sum_range]

/-! ### Index arithmetic for row-major storage -/

theorem idx_lt {d : ℕ} (i j : Fin d) : i.val * d + j.val < d * d := by
  have hi := i.isLt
  have hj := j.isLt
  calc i.val * d + j.val < i.val * d + d := by omega
    _ = (i.val + 1) * d := by ring
    _ ≤ d * d := Nat.mul_le_mul_right d hi

theorem idx_div {d : ℕ} (i j : Fin d) : (i.val * d + j.val) / d = i.val := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem idx_mod {d : ℕ} (i j : Fin d) : (i.val * d + j.val) % d = j.val := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

theorem getD_ofFn_idx {d : ℕ} (f : Fin (d * d) → ℚ) (i j : Fin d) :
    (Array.ofFn f).getD (i.val * d + j.val) 0 = f ⟨i.val * d + j.val, idx_lt i j⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (idx_lt i j)]
  rfl

theorem matOf_amul (d : ℕ) (a b : Array ℚ) : matOf d (amul d a b) = matOf d a * matOf d b := by
  ext i j
  simp only [matOf, amul, getD_ofFn_idx, Matrix.mul_apply]
  rw [idx_div, idx_mod, fsum_eq_fin]

theorem matOf_atr (d : ℕ) (a : Array ℚ) : matOf d (atr d a) = (matOf d a)ᵀ := by
  ext i j
  simp only [matOf, atr, getD_ofFn_idx, Matrix.transpose_apply]
  rw [idx_div, idx_mod]

theorem matOf_adiag (d : ℕ) (v : Array ℚ) :
    matOf d (adiag d v) = Matrix.diagonal (fun i => v.getD i.val 0) := by
  ext i j
  simp only [matOf, adiag, getD_ofFn_idx, Matrix.diagonal_apply]
  rw [idx_div, idx_mod]
  by_cases h : i = j
  · subst h; simp
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h, h']

theorem matOf_eq_of_aeq (d : ℕ) (a b : Array ℚ) (h : aeq d a b = true) : matOf d a = matOf d b := by
  ext i j
  unfold aeq at h
  rw [List.all_eq_true] at h
  have := h (i.val * d + j.val) (List.mem_range.mpr (idx_lt i j))
  simpa [matOf] using this

theorem permList_nodup (r : ℕ) : (permList r).Nodup :=
  nodup_permsOfList (List.nodup_finRange r)

theorem mem_permList {r : ℕ} (σ : Equiv.Perm (Fin r)) : σ ∈ permList r :=
  mem_permsOfList_of_mem (fun x _ => List.mem_finRange x)

theorem sum_permList {β : Type} [AddCommMonoid β] (r : ℕ) (f : Equiv.Perm (Fin r) → β) :
    ((permList r).map f).sum = ∑ σ, f σ := by
  rw [← List.sum_toFinset f (permList_nodup r)]
  congr 1
  exact Finset.eq_univ_iff_forall.mpr (fun σ => List.mem_toFinset.mpr (mem_permList σ))

theorem permList_length (r : ℕ) : (permList r).length = Nat.factorial r := by
  rw [permList, length_permsOfList, List.length_finRange]

/-- The representation table of a block, as rational matrices. -/
def Tq (d : ℕ) {r : ℕ} (tbl : Array (Array ℚ)) (σ : Equiv.Perm (Fin r)) : Matrix (Fin d) (Fin d) ℚ :=
  matOf d (Tarr tbl σ)

theorem getD_map_inv (a : Array ℚ) (i : ℕ) : (a.map (·⁻¹)).getD i 0 = (a.getD i 0)⁻¹ := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? <;> simp

theorem ident_mat (d : ℕ) : matOf d (adiag d (Array.replicate d 1)) = 1 := by
  rw [matOf_adiag]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  simp [Array.getD_eq_getD_getElem?, i.isLt]

theorem adjN_eq_adjSwap {m : ℕ} (k : Fin m) : adjN (m + 1) k.val = adjSwap k := by
  unfold adjN adjSwap
  rw [dite_eq_left (by omega)]
  rfl

/-- What `repOK` guarantees (over `ℚ`). -/
theorem repOK_spec (blk : BlockD) (r : ℕ) (tbl : Array (Array ℚ)) (h : blk.repOK r tbl = true) :
    (∀ σ τ : Equiv.Perm (Fin r), Tq blk.d tbl (σ * τ) = Tq blk.d tbl σ * Tq blk.d tbl τ) ∧
    (∀ σ : Equiv.Perm (Fin r), (Tq blk.d tbl σ)ᵀ * Matrix.diagonal (fun i => (blk.s2.getD i.val 0)⁻¹)
        * Tq blk.d tbl σ = Matrix.diagonal (fun i => (blk.s2.getD i.val 0)⁻¹)) ∧
    (∀ i : Fin blk.d, 0 < blk.s2.getD i.val 0) := by
  unfold BlockD.repOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hid, hall⟩, hpos⟩ := h
  rw [List.all_eq_true] at hall hpos
  have h1 : Tq blk.d tbl (1 : Equiv.Perm (Fin r)) = 1 := by
    unfold Tq
    rw [matOf_eq_of_aeq _ _ _ hid, BlockD.ident, ident_mat]
  have hσ : ∀ σ : Equiv.Perm (Fin r),
      (List.range (r - 1)).all (fun k =>
        aeq blk.d (Tarr tbl (σ * adjN r k)) (amul blk.d (Tarr tbl σ) (blk.gens.getD k #[]))) = true ∧
      aeq blk.d (amul blk.d (amul blk.d (atr blk.d (Tarr tbl σ)) blk.Hinv) (Tarr tbl σ))
        blk.Hinv = true := by
    intro σ
    have := hall σ (mem_permList σ)
    simpa only [Bool.and_eq_true] using this
  have hHinv : matOf blk.d blk.Hinv = Matrix.diagonal (fun i => (blk.s2.getD i.val 0)⁻¹) := by
    unfold BlockD.Hinv
    rw [matOf_adiag]
    congr 1
    funext i
    exact getD_map_inv _ _
  refine ⟨?_, ?_, ?_⟩
  · cases r with
    | zero =>
      intro σ τ
      have hs : σ = 1 := Subsingleton.elim _ _
      have ht : τ = 1 := Subsingleton.elim _ _
      subst hs ht
      rw [mul_one, h1, Matrix.mul_one]
    | succ m =>
      refine table_mul (Tq blk.d tbl) (fun k : Fin m => matOf blk.d (blk.gens.getD k.val #[])) h1 ?_
      intro σ k
      have hk := (hσ σ).1
      rw [List.all_eq_true] at hk
      have := hk k.val (List.mem_range.mpr (by omega))
      have := matOf_eq_of_aeq _ _ _ this
      rw [adjN_eq_adjSwap, matOf_amul] at this
      exact this
  · intro σ
    have := matOf_eq_of_aeq _ _ _ (hσ σ).2
    rw [matOf_amul, matOf_amul, matOf_atr, hHinv] at this
    exact this
  · intro i
    have := hpos i.val (List.mem_range.mpr i.isLt)
    simpa using this

end Laszlo
