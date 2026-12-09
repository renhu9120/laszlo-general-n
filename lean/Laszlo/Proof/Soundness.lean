/-
  Soundness of the checker: `check c = true → LaszloIneq`.
-/
import Laszlo.Proof.YSpec
import Laszlo.Proof.CanonSpec
import Laszlo.Proof.TargetSpec
import Laszlo.Criterion

namespace Laszlo

open Matrix BigOperators

/-! ### Generic list and array facts -/

theorem sum_list_index {β : Type} [AddCommMonoid β] {α : Type} (l : List α) (f : α → β) (dflt : α) :
    (l.map f).sum = ∑ t ∈ Finset.range l.length, f (l.toArray.getD t dflt) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [Array.getD_eq_getD_getElem?, add_comm]

theorem wsum_foldl_modify {γ : Type} (l : List γ) (idx : γ → ℕ) (w : γ → ℚ) (K : ℕ) (φ : ℕ → ℝ)
    (hidx : ∀ x ∈ l, idx x < K) (acc : Array ℚ) (hacc : acc.size = K) :
    (l.foldl (fun acc x => acc.modify (idx x) (· + w x)) acc).size = K ∧
    wsum (fun q : ℚ => (q : ℝ)) K (l.foldl (fun acc x => acc.modify (idx x) (· + w x)) acc) φ =
      wsum (fun q : ℚ => (q : ℝ)) K acc φ + (l.map (fun x => (w x : ℝ) * φ (idx x))).sum := by
  induction l generalizing acc with
  | nil => simp [hacc]
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hx := hidx x (by simp)
    have hs : (acc.modify (idx x) (· + w x)).size = K := by simp [hacc]
    obtain ⟨h1, h2⟩ := ih (fun y hy => hidx y (by simp [hy])) _ hs
    refine ⟨h1, ?_⟩
    rw [h2, wsum_modify _ (fun a b => by push_cast; ring) K acc φ hacc _ hx]
    ring

theorem wsum_addArr (K : ℕ) (a b : Array ℚ) (φ : ℕ → ℝ) (ha : a.size = K) (hb : b.size = K) :
    wsum (fun q : ℚ => (q : ℝ)) K (addArr a b) φ =
      wsum (fun q : ℚ => (q : ℝ)) K a φ + wsum (fun q : ℚ => (q : ℝ)) K b φ := by
  unfold wsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < K := Finset.mem_range.1 hk
  simp only [addArr, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_zipWith]
  simp [ha, hb, hk', Array.getElem?_eq_getElem]
  ring

/-! ### Objects attached to a certificate -/

/-- `Φ` of the key with index `k` (zero out of range). -/
noncomputable def phiK (kt : KeyTable) {n : ℕ} (X : Trip n) (k : ℕ) : ℝ :=
  if h : k < kt.keys.size then Phi (kt.keys[k]) X else 0

def blkLi (c : Cert) (blk : BlockD) : ℕ := (c.levels.findIdx? (·.r == blk.r)).getD 0

def blkL (c : Cert) (blk : BlockD) : LevelD := c.levels.getD (blkLi c blk) default

/-- The real block of the criterion attached to a certificate block. -/
noncomputable def toBR (c : Cert) (blk : BlockD) : BlockR where
  r := (blkL c blk).r
  N := (blkL c blk).N
  d := blk.d
  F := fun a => [((blkL c blk).coef a.val 0, (blkL c blk).term a.val 0),
    ((blkL c blk).coef a.val 1, (blkL c blk).term a.val 1)]
  P := blk.Preal (blkL c blk).N
  T := blk.Treal (blkL c blk).r
  h := blk.hreal
  c := (blk.d : ℝ) / (Nat.factorial (blkL c blk).r)

theorem blockContribution_spec (c : Cert) (K : ℕ) (idxs : Array (Array ℕ)) (blk : BlockD)
    (arr : Array ℚ) (h : blockContribution c K idxs blk = some arr) :
    blk.repOK (blkL c blk).r (blk.table (blkL c blk).r) = true ∧ blk.pdOK = true ∧
    cIntOK (blk.Crat (blkL c blk).r (blk.table (blkL c blk).r))
      (BlockD.qC (blk.Crat (blkL c blk).r (blk.table (blkL c blk).r))) = true ∧
    arr = (blockAcc (blkL c blk) K (idxs.getD (blkLi c blk) #[]) blk.d
      (pEntry blk.Mnum blk.m (blk.rows (blkL c blk).N)) (blk.Cint (blkL c blk).r)).map
        (fun (x : ℤ) => (x : ℚ) / ((blk.qV : ℚ) ^ 2 * blk.qM *
          (BlockD.qC (blk.Crat (blkL c blk).r (blk.table (blkL c blk).r)) : ℚ))) := by
  unfold blockContribution at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i h1
    split at h
    · exact absurd h (by simp)
    · rename_i h2
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1 h2
      simp only [Option.some.injEq] at h
      exact ⟨h1.1, h1.2, h2, h.symm⟩

theorem toBR_valid (c : Cert) (K : ℕ) (idxs : Array (Array ℕ)) (blk : BlockD) (arr : Array ℚ)
    (h : blockContribution c K idxs blk = some arr) : (toBR c blk).Valid := by
  obtain ⟨hrep, hpd, _, _⟩ := blockContribution_spec c K idxs blk arr h
  obtain ⟨hmul, horth, hpos⟩ := repOK_spec blk _ _ hrep
  have hT : ∀ σ : Equiv.Perm (Fin (blkL c blk).r), (toBR c blk).T σ =
      (Tq blk.d (blk.table (blkL c blk).r) σ).map (Rat.castHom ℝ) := fun _ => rfl
  have hh : ∀ i, (toBR c blk).h i = (Rat.castHom ℝ) (blk.s2.getD i.val 0) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact quadNonneg_conj _ _ (pdOK_spec blk hpd)
  · intro σ τ
    exact (congrArg (fun M => M.map (Rat.castHom ℝ)) (hmul σ τ)).trans Matrix.map_mul
  · intro i
    rw [hh]
    exact Rat.cast_pos.2 (hpos i)
  · intro σ
    have e := congrArg (fun M => M.map (Rat.castHom ℝ)) (horth σ)
    simp only [Matrix.map_mul, Matrix.transpose_map] at e
    rw [Matrix.diagonal_map (map_zero _)] at e
    simp only [map_inv₀] at e
    simp only [hh]
    exact e
  · show 0 ≤ (blk.d : ℝ) / (Nat.factorial (blkL c blk).r)
    positivity

theorem list_sum_finset_comm {α ι : Type} [Fintype ι] (l : List α) (f : α → ι → ℝ) :
    (l.map fun x => ∑ g, f x g).sum = ∑ g, (l.map fun x => f x g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem list_sum_map_div {α : Type} (l : List α) (f : α → ℝ) (a : ℝ) :
    (l.map f).sum / a = (l.map fun x => f x / a).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

/-- The target as a weighted sum over keys. -/
theorem target_wsum (kt : KeyTable) {n : ℕ} (X : Trip n)
    (h8 : ∀ x ∈ targetComm, keyIdx kt (targetDiag 8 x) < kt.keys.size)
    (h6 : ∀ x ∈ targetD, keyIdx kt (targetDiag 6 x) < kt.keys.size) :
    wsum (fun q : ℚ => (q : ℝ)) kt.keys.size (targetAcc kt) (phiK kt X) = Tstar X := by
  obtain ⟨hs1, e1⟩ := wsum_foldl_modify targetComm (fun x => keyIdx kt (targetDiag 8 x))
    (fun x => (x.1 : ℚ) / 4) kt.keys.size (phiK kt X) h8 (Array.replicate kt.keys.size 0) (by simp)
  obtain ⟨_, e2⟩ := wsum_foldl_modify targetD (fun x => keyIdx kt (targetDiag 6 x))
    (fun x => (x.1 : ℚ) / 4) kt.keys.size (phiK kt X) h6 _ hs1
  have hacc : targetAcc kt = targetD.foldl (fun acc x => acc.modify (keyIdx kt (targetDiag 6 x))
      (· + (x.1 : ℚ) / 4)) (targetComm.foldl (fun acc x => acc.modify (keyIdx kt (targetDiag 8 x))
        (· + (x.1 : ℚ) / 4)) (Array.replicate kt.keys.size 0)) := rfl
  rw [hacc, e2, e1, wsum_replicate_zero _ (by simp), zero_add]
  have hphi : ∀ dg, keyIdx kt dg < kt.keys.size → phiK kt X (keyIdx kt dg) = Phi dg X := by
    intro dg hd
    unfold phiK
    rw [dite_eq_left_of_eq_true (eq_true hd), keyIdx_spec]
  have m1 : targetComm.map (fun x => (((x.1 : ℚ) / 4 : ℚ) : ℝ) * phiK kt X (keyIdx kt (targetDiag 8 x)))
      = targetComm.map (fun x => (((x.1 : ℚ) / 4 : ℚ) : ℝ) * Phi (targetDiag 8 x) X) :=
    List.map_congr_left (fun x hx => by rw [hphi _ (h8 x hx)])
  have m2 : targetD.map (fun x => (((x.1 : ℚ) / 4 : ℚ) : ℝ) * phiK kt X (keyIdx kt (targetDiag 6 x)))
      = targetD.map (fun x => (((x.1 : ℚ) / 4 : ℚ) : ℝ) * Phi (targetDiag 6 x) X) :=
    List.map_congr_left (fun x hx => by rw [hphi _ (h6 x hx)])
  rw [m1, m2]
  have hT : Tstar X = ∑ g : G, Tstar (tripAct g X) / 4 := by
    simp only [tstar_tripAct, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring
  rw [hT]
  simp only [tstar_eq, Phi, Finset.mul_sum]
  rw [list_sum_finset_comm, list_sum_finset_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [add_div, list_sum_map_div, list_sum_map_div]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    exact congrArg List.sum (List.map_congr_left fun x _ => by push_cast; ring)

end Laszlo

