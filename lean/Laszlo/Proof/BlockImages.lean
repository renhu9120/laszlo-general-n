/-
  The image-summed form of one block as a weighted sum over keys (proof of `block_images`).
-/
import Laszlo.Proof.Soundness

namespace Laszlo

open Matrix BigOperators

/-! ### Index decoding -/

theorem divmod_aux (x y q : ℕ) (hy : y < q) : (x * q + y) / q = x ∧ (x * q + y) % q = y := by
  have hq : 0 < q := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hy, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

theorem flatIdx_decode (N nt a b t s : ℕ) (ha : a < N) (hb : b < N) (ht : t < nt) (hs : s < 4) :
    let f := flatIdx N nt a b t s
    f < N * N * nt * 4 ∧ f % 4 = s ∧ f / 4 % nt = t ∧ f / 4 / nt % N = b ∧ f / 4 / nt / N = a := by
  intro f
  obtain ⟨h1, h2⟩ := divmod_aux ((a * N + b) * nt + t) s 4 hs
  obtain ⟨h3, h4⟩ := divmod_aux (a * N + b) t nt ht
  obtain ⟨h5, h6⟩ := divmod_aux a b N hb
  have hab : a * N + b < N * N := by
    calc a * N + b < a * N + N := by omega
      _ = (a + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N ha
  have habt : (a * N + b) * nt + t < N * N * nt := by
    calc (a * N + b) * nt + t < (a * N + b) * nt + nt := by omega
      _ = (a * N + b + 1) * nt := by ring
      _ ≤ N * N * nt := Nat.mul_le_mul_right nt hab
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · show ((a * N + b) * nt + t) * 4 + s < N * N * nt * 4
    omega
  · show (((a * N + b) * nt + t) * 4 + s) / 4 % nt = t
    rw [h1, h4]
  · show (((a * N + b) * nt + t) * 4 + s) / 4 / nt % N = b
    rw [h1, h3, h6]
  · show (((a * N + b) * nt + t) * 4 + s) / 4 / nt / N = a
    rw [h1, h3, h5]

/-! ### Features -/

theorem feature_tinner (L : LevelD) (a b : ℕ) {n : ℕ} (Y : Trip n) (τ : Equiv.Perm (Fin L.r)) :
    tinner (Feature.eval [(L.coef a 0, L.term a 0), (L.coef a 1, L.term a 1)] Y)
      (tact τ (Feature.eval [(L.coef b 0, L.term b 0), (L.coef b 1, L.term b 1)] Y)) =
      ∑ s ∈ Finset.range 4, ((L.coef a (s / 2) * L.coef b (s % 2) : ℤ) : ℝ) *
        (glue (L.term a (s / 2)) (L.term b (s % 2)) τ).eval Y := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  simp only [← tinner_glue]
  unfold tinner tact Feature.eval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-! ### Auxiliary facts -/

theorem qC_pos (C : Array (Array ℚ)) : 0 < BlockD.qC C := by
  unfold BlockD.qC
  rw [← Array.foldl_toList]
  generalize C.toList = l
  suffices H : ∀ q, 0 < q → 0 < l.foldl (fun q a => a.foldl (fun q x => Nat.lcm q x.den) q) q from
    H 1 one_pos
  induction l with
  | nil => intro q hq; simpa using hq
  | cons a l ih =>
    intro q hq
    refine ih _ ?_
    show 0 < Array.foldl (fun q x => Nat.lcm q x.den) q a
    rw [← Array.foldl_toList]
    generalize a.toList = m
    induction m generalizing q with
    | nil => simpa using hq
    | cons x m ihm => exact ihm _ (Nat.lcm_pos hq (Nat.pos_of_ne_zero x.den_nz))

theorem wsum_map_div (K : ℕ) (acc : Array ℤ) (den : ℚ) (φ : ℕ → ℝ) :
    wsum (fun q : ℚ => (q : ℝ)) K (acc.map (fun x : ℤ => (x : ℚ) / den)) φ =
      (1 / (den : ℝ)) * wsum (fun x : ℤ => (x : ℝ)) K acc φ := by
  unfold wsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (acc.map (fun x : ℤ => (x : ℚ) / den)).getD k 0 = (acc.getD k 0 : ℚ) / den := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases acc[k]? <;> simp
  rw [this]
  push_cast
  ring

theorem sum_comm5 {α β γ δ ε : Type} [Fintype α] (sb : Finset β) (sc : Finset γ)
    (sd : Finset δ) (se : Finset ε) (f : α → β → γ → δ → ε → ℝ) :
    ∑ g, ∑ a ∈ sb, ∑ b ∈ sc, ∑ t ∈ sd, ∑ s ∈ se, f g a b t s =
      ∑ a ∈ sb, ∑ b ∈ sc, ∑ t ∈ sd, ∑ s ∈ se, ∑ g, f g a b t s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]

theorem blkL_N_pos (c : Cert) (blk : BlockD) (h : 0 < (blkL c blk).N) :
    blkLi c blk < c.levels.size := by
  by_contra hc
  have : blkL c blk = default := by
    unfold blkL
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl
  rw [this] at h
  exact absurd h (by decide)

theorem idxs_getD (c : Cert) (kt : KeyTable) (blk : BlockD) (h : blkLi c blk < c.levels.size) :
    (c.levels.map (fun L => L.idxTab kt)).getD (blkLi c blk) #[] = (blkL c blk).idxTab kt := by
  unfold blkL
  simp [Array.getD_eq_getD_getElem?, h]

theorem idxTab_getD (L : LevelD) (kt : KeyTable) (a b t s : ℕ) (ha : a < L.N) (hb : b < L.N)
    (ht : t < L.nt) (hs : s < 4) :
    (L.idxTab kt).getD (flatIdx L.N L.nt a b t s) kt.keys.size =
      keyIdx kt (L.item (permList L.r).toArray a b t s) := by
  obtain ⟨hf, h1, h2, h3, h4⟩ := flatIdx_decode L.N L.nt a b t s ha hb ht hs
  unfold LevelD.idxTab
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hf, dite_true, Option.getD_some]
  rw [h1, h2, h3, h4]

theorem sum_univ_perm_index (r : ℕ) [inst : Fintype (Equiv.Perm (Fin r))]
    (f : Equiv.Perm (Fin r) → ℝ) :
    @Finset.sum _ _ _ (@Finset.univ _ inst) f =
      ∑ t ∈ Finset.range (permList r).length, f ((permList r).toArray.getD t 1) := by
  rw [← sum_list_index _ _ 1, sum_permList]
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

theorem idx_bound (c : Cert) (blk : BlockD)
    (hidx : ((c.levels.map (fun L => L.idxTab (collectKeys c))).all
      (fun t => t.all (· < (collectKeys c).keys.size))) = true)
    (a b t s : ℕ) (ha : a < (blkL c blk).N) (hb : b < (blkL c blk).N) (ht : t < (blkL c blk).nt)
    (hs : s < 4) :
    ((c.levels.map (fun L => L.idxTab (collectKeys c))).getD (blkLi c blk) #[]).getD
        (flatIdx (blkL c blk).N (blkL c blk).nt a b t s) (collectKeys c).keys.size =
      keyIdx (collectKeys c) ((blkL c blk).item (permList (blkL c blk).r).toArray a b t s) ∧
    keyIdx (collectKeys c) ((blkL c blk).item (permList (blkL c blk).r).toArray a b t s) <
      (collectKeys c).keys.size := by
  have hli := blkL_N_pos c blk (by omega)
  rw [idxs_getD c _ blk hli]
  obtain ⟨hf, -⟩ := flatIdx_decode (blkL c blk).N (blkL c blk).nt a b t s ha hb ht hs
  have hsz : flatIdx (blkL c blk).N (blkL c blk).nt a b t s <
      ((blkL c blk).idxTab (collectKeys c)).size := by
    simpa [LevelD.idxTab] using hf
  have hL : blkL c blk ∈ c.levels := by
    unfold blkL
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hli, Option.getD_some]
    exact Array.getElem_mem hli
  rw [Array.all_eq_true'] at hidx
  have h1 := hidx _ (Array.mem_map.2 ⟨_, hL, rfl⟩)
  rw [Array.all_eq_true'] at h1
  have h2 := h1 _ (Array.getElem_mem hsz)
  have e := idxTab_getD (blkL c blk) (collectKeys c) a b t s ha hb ht hs
  refine ⟨e, ?_⟩
  rw [← e, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
  simpa using h2

theorem phiK_keyIdx (kt : KeyTable) (dg : Diagram (Fin 5 ⊕ Fin 5)) (h : keyIdx kt dg < kt.keys.size)
    {n : ℕ} (X : Trip n) : phiK kt X (keyIdx kt dg) = ∑ g : G, dg.eval (tripAct g X) := by
  unfold phiK
  rw [dif_pos h, keyIdx_spec kt dg h X]
  rfl

/-- Value of one block summed over the four images, as a weighted sum over keys. -/
theorem block_images (c : Cert) (blk : BlockD) (arr : Array ℚ) {n : ℕ} (X : Trip n)
    (h : blockContribution c (collectKeys c).keys.size (c.levels.map (fun L => L.idxTab (collectKeys c)))
      blk = some arr)
    (hidx : ((c.levels.map (fun L => L.idxTab (collectKeys c))).all
      (fun t => t.all (· < (collectKeys c).keys.size))) = true) :
    arr.size = (collectKeys c).keys.size ∧
    ∑ g : G, (toBR c blk).form (tripAct g X) =
      wsum (fun q : ℚ => (q : ℝ)) (collectKeys c).keys.size arr (phiK (collectKeys c) X) := by
  obtain ⟨_, hpd, hcI, harr⟩ := blockContribution_spec c _ _ blk arr h
  have hqM : blk.qM ≠ 0 := by
    unfold BlockD.pdOK at hpd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpd
    exact Nat.pos_iff_ne_zero.1 hpd.1.1
  have hqV := BlockD.qV_pos blk
  have hqC := qC_pos (blk.Crat (blkL c blk).r (blk.table (blkL c blk).r))
  have hden : ((blk.qV : ℝ) ^ 2 * blk.qM *
      (BlockD.qC (blk.Crat (blkL c blk).r (blk.table (blkL c blk).r)) : ℝ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) ?_) ?_
    · exact_mod_cast hqV.ne'
    · exact_mod_cast hqM
    · exact_mod_cast hqC.ne'
  obtain ⟨hsz, hval⟩ := blockAcc_spec (blkL c blk) (collectKeys c).keys.size
    ((c.levels.map (fun L => L.idxTab (collectKeys c))).getD (blkLi c blk) #[]) blk.d
    (pEntry blk.Mnum blk.m (blk.rows (blkL c blk).N)) (blk.Cint (blkL c blk).r)
    (phiK (collectKeys c) X)
    (fun a ha b hb t ht s hs => by
      rw [(idx_bound c blk hidx a b t s ha hb ht hs).1]
      exact (idx_bound c blk hidx a b t s ha hb ht hs).2)
  subst harr
  refine ⟨by rw [Array.size_map]; exact hsz, ?_⟩
  rw [wsum_map_div, hval]
  simp only [BlockR.form]
  dsimp only [toBR]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [feature_tinner]
  rw [Finset.sum_comm]
  refine Eq.trans (sum_univ_perm_index (blkL c blk).r _) ?_
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < (blkL c blk).nt := Finset.mem_range.1 ht
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s < 4 := Finset.mem_range.1 hs
  rw [(idx_bound c blk hidx a b t s a.2 b.2 ht' hs').1,
    phiK_keyIdx _ _ (idx_bound c blk hidx a b t s a.2 b.2 ht' hs').2 X]
  unfold LevelD.item
  push_cast
  rw [blockY_spec blk (blkL c blk) hqM hcI a b t ht']
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  field_simp

/-- **Main theorem.** A certificate accepted by the checker proves Laszlo's inequality in every
order. -/
theorem laszlo_of_certificate (c : Cert) (h : check c = true) : LaszloIneq := by
  unfold check at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  rename_i hcond
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hcond
  obtain ⟨⟨⟨hIdx, _⟩, hTgt⟩, hSome⟩ := hcond
  set kt := collectKeys c with hkt
  set K := kt.keys.size with hK
  set idxs := c.levels.map (fun L => L.idxTab kt) with hidxs
  have hT8 : ∀ x ∈ targetComm, keyIdx kt (targetDiag 8 x) < K := by
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTgt; exact hTgt.1
  have hT6 : ∀ x ∈ targetD, keyIdx kt (targetDiag 6 x) < K := by
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTgt; exact hTgt.2
  have hsome : ∀ blk ∈ c.blocks.toList, ∃ arr, blockContribution c K idxs blk = some arr := by
    intro blk hb
    rw [Array.all_eq_true'] at hSome
    have := hSome (blockContribution c K idxs blk) (by
      rw [Array.mem_map]; exact ⟨blk, Array.mem_toList_iff.1 hb, rfl⟩)
    exact Option.isSome_iff_exists.1 this
  refine laszlo_of_blocks (c.blocks.toList.map (toBR c)) ?_ ?_
  · intro β hβ
    obtain ⟨blk, hb, rfl⟩ := List.mem_map.1 hβ
    obtain ⟨arr, harr⟩ := hsome blk hb
    exact toBR_valid c K idxs blk arr harr
  · intro n X
    -- the sum over blocks equals the weighted sum of `total`
    have hblocks : ∀ blk ∈ c.blocks.toList,
        ∑ g : G, (toBR c blk).form (tripAct g X) =
          wsum (fun q : ℚ => (q : ℝ)) K ((blockContribution c K idxs blk).getD (Array.replicate K 0))
            (phiK kt X) ∧
        ((blockContribution c K idxs blk).getD (Array.replicate K 0)).size = K := by
      intro blk hb
      obtain ⟨arr, harr⟩ := hsome blk hb
      rw [harr, Option.getD_some]
      obtain ⟨hs, hv⟩ := block_images c blk arr X harr hIdx
      exact ⟨hv, hs⟩
    have hfold : ∀ (l : List BlockD), (∀ blk ∈ l, blk ∈ c.blocks.toList) →
        ∀ acc : Array ℚ, acc.size = K →
        (l.foldl (fun acc blk => addArr acc ((blockContribution c K idxs blk).getD
            (Array.replicate K 0))) acc).size = K ∧
        wsum (fun q : ℚ => (q : ℝ)) K (l.foldl (fun acc blk => addArr acc
            ((blockContribution c K idxs blk).getD (Array.replicate K 0))) acc) (phiK kt X) =
          wsum (fun q : ℚ => (q : ℝ)) K acc (phiK kt X) +
            (l.map (fun blk => ∑ g : G, (toBR c blk).form (tripAct g X))).sum := by
      intro l
      induction l with
      | nil => intro _ acc hacc; simp [hacc]
      | cons blk l ih =>
        intro hl acc hacc
        obtain ⟨hv, hs⟩ := hblocks blk (hl blk (by simp))
        have hsz : (addArr acc ((blockContribution c K idxs blk).getD (Array.replicate K 0))).size = K := by
          simp [addArr, Array.size_zipWith, hacc, hs]
        obtain ⟨h1, h2⟩ := ih (fun b hb => hl b (by simp [hb])) _ hsz
        refine ⟨h1, ?_⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [h2, hv, wsum_addArr _ _ _ _ hacc hs]
        ring
    obtain ⟨_, htot⟩ := hfold c.blocks.toList (fun _ h => h) (Array.replicate K 0) (by simp)
    rw [wsum_replicate_zero _ (by simp), zero_add] at htot
    have hmap : (c.blocks.toList.map (toBR c)).map (fun β => ∑ g : G, β.form (tripAct g X)) =
        c.blocks.toList.map (fun blk => ∑ g : G, (toBR c blk).form (tripAct g X)) := by
      rw [List.map_map]; rfl
    rw [hmap, ← htot, ← target_wsum kt X hT8 hT6]
    -- final comparison of the two key vectors
    unfold wsum
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [List.all_eq_true] at h
    have := h k (List.mem_range.2 (Finset.mem_range.1 hk))
    simp only [beq_iff_eq] at this
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map] at this
    rw [this]

/-- The manuscript form (orders `n ≥ 1`). -/
theorem laszloPos_of_certificate (c : Cert) (h : check c = true) : LaszloIneqPos :=
  laszloIneqPos_of_laszloIneq (laszlo_of_certificate c h)

end Laszlo
