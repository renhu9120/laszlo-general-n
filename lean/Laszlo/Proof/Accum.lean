/-
  Accumulation into key arrays: specification of the folds used by the checker.
-/
import Laszlo.Checker.Check

namespace Laszlo

open BigOperators

/-- Weighted sum of the first `K` entries of an array against `φ`, through a cast. -/
noncomputable def wsum {α : Type} [Zero α] (cast : α → ℝ) (K : ℕ) (acc : Array α) (φ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, cast (acc.getD k 0) * φ k

theorem getD_modify {α : Type} (acc : Array α) (i k : ℕ) (f : α → α) (dflt : α)
    (hk : k < acc.size) :
    (acc.modify i f).getD k dflt = if i = k then f (acc.getD k dflt) else acc.getD k dflt := by
  have hk' : k < (acc.modify i f).size := by simpa using hk
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some,
    Array.getElem_modify hk', Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk,
    Option.getD_some]

theorem wsum_modify {α : Type} [Add α] [Zero α] (cast : α → ℝ)
    (hadd : ∀ a b, cast (a + b) = cast a + cast b) (K : ℕ) (acc : Array α) (φ : ℕ → ℝ)
    (hK : acc.size = K) (i : ℕ) (hi : i < K) (x : α) :
    wsum cast K (acc.modify i (· + x)) φ = wsum cast K acc φ + cast x * φ i := by
  unfold wsum
  have : ∀ k ∈ Finset.range K, cast ((acc.modify i (· + x)).getD k 0) * φ k =
      cast (acc.getD k 0) * φ k + (if i = k then cast x * φ k else 0) := by
    intro k hk
    rw [getD_modify _ _ _ _ _ (by rw [hK]; exact Finset.mem_range.1 hk)]
    split_ifs <;> simp [hadd, add_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp [Finset.mem_range.2 hi]

theorem wsum_replicate_zero {α : Type} [Zero α] (cast : α → ℝ) (h0 : cast 0 = 0) (K : ℕ)
    (φ : ℕ → ℝ) : wsum cast K (Array.replicate K 0) φ = 0 := by
  unfold wsum
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k < K := Finset.mem_range.1 hk
  simp [Array.getD_eq_getD_getElem?, hk', h0]

/-- Invariant and additive value through `Nat.fold`. -/
theorem fold_inv {σ : Type} (P : σ → Prop) (val : σ → ℝ) (g : ℕ → ℝ) :
    ∀ (n : ℕ) (F : (i : ℕ) → i < n → σ → σ),
      (∀ i h s, P s → P (F i h s) ∧ val (F i h s) = val s + g i) →
      ∀ s, P s → P (Nat.fold n F s) ∧ val (Nat.fold n F s) = val s + ∑ i ∈ Finset.range n, g i := by
  intro n
  induction n with
  | zero => intro F _ s hs; simp [hs]
  | succ n ih =>
    intro F hF s hs
    rw [Nat.fold_succ]
    obtain ⟨h1, h2⟩ := ih (fun i h => F i (by omega)) (fun i h s hs => hF i (by omega) s hs) s hs
    obtain ⟨h3, h4⟩ := hF n (by omega) _ h1
    refine ⟨h3, ?_⟩
    rw [h4, h2, Finset.sum_range_succ]
    ring

/-- The `Y` value of item `(a, b, t)` computed by `blockAcc`. -/
def blockY (d : ℕ) (P : ℕ → ℕ → ℤ) (Cint : Array (Array ℤ)) (a b t : ℕ) : ℤ :=
  fsum (d * d) (fun ij =>
    (Array.ofFn (n := d * d) (fun ij => P (a * d + ij.val / d) (b * d + ij.val % d))).getD ij 0 *
      (Cint.getD t #[]).getD ij 0)

theorem blockAcc_spec (L : LevelD) (K : ℕ) (idx : Array ℕ) (d : ℕ) (P : ℕ → ℕ → ℤ)
    (Cint : Array (Array ℤ)) (φ : ℕ → ℝ)
    (hidx : ∀ a < L.N, ∀ b < L.N, ∀ t < L.nt, ∀ s < 4, idx.getD (flatIdx L.N L.nt a b t s) K < K) :
    (blockAcc L K idx d P Cint).size = K ∧
    wsum (fun x : ℤ => (x : ℝ)) K (blockAcc L K idx d P Cint) φ =
      ∑ a ∈ Finset.range L.N, ∑ b ∈ Finset.range L.N, ∑ t ∈ Finset.range L.nt,
        ∑ s ∈ Finset.range 4,
          ((blockY d P Cint a b t * L.coef a (s / 2) * L.coef b (s % 2) : ℤ) : ℝ) *
            φ (idx.getD (flatIdx L.N L.nt a b t s) K) := by
  have hadd : ∀ a b : ℤ, ((a + b : ℤ) : ℝ) = (a : ℝ) + b := fun a b => by push_cast; ring
  let val := fun acc : Array ℤ => wsum (fun x : ℤ => (x : ℝ)) K acc φ
  let P0 := fun acc : Array ℤ => acc.size = K
  let gs := fun a b t s => ((blockY d P Cint a b t * L.coef a (s / 2) * L.coef b (s % 2) : ℤ) : ℝ) *
    φ (idx.getD (flatIdx L.N L.nt a b t s) K)
  let Fs := fun a b t => fun (s : ℕ) (_ : s < 4) (acc : Array ℤ) =>
    acc.modify (idx.getD (flatIdx L.N L.nt a b t s) K)
      (· + blockY d P Cint a b t * L.coef a (s / 2) * L.coef b (s % 2))
  let Ft := fun a b => fun (t : ℕ) (_ : t < L.nt) (acc : Array ℤ) => Nat.fold 4 (Fs a b t) acc
  let Fb := fun a => fun (b : ℕ) (_ : b < L.N) (acc : Array ℤ) => Nat.fold L.nt (Ft a b) acc
  let Fa := fun (a : ℕ) (_ : a < L.N) (acc : Array ℤ) => Nat.fold L.N (Fb a) acc
  have e : blockAcc L K idx d P Cint = Nat.fold L.N Fa (Array.replicate K 0) := rfl
  have hS : ∀ a, a < L.N → ∀ b, b < L.N → ∀ t, t < L.nt → ∀ acc, P0 acc →
      P0 (Nat.fold 4 (Fs a b t) acc) ∧
        val (Nat.fold 4 (Fs a b t) acc) = val acc + ∑ s ∈ Finset.range 4, gs a b t s := by
    intro a ha b hb t ht acc hacc
    refine fold_inv P0 val (gs a b t) 4 (Fs a b t) (fun s hs acc hacc => ?_) acc hacc
    refine ⟨by simp only [P0, Fs, Array.size_modify] at hacc ⊢; exact hacc, ?_⟩
    exact wsum_modify _ hadd K acc φ hacc _ (hidx a ha b hb t ht s hs) _
  have hT : ∀ a, a < L.N → ∀ b, b < L.N → ∀ acc, P0 acc →
      P0 (Nat.fold L.nt (Ft a b) acc) ∧ val (Nat.fold L.nt (Ft a b) acc) =
        val acc + ∑ t ∈ Finset.range L.nt, ∑ s ∈ Finset.range 4, gs a b t s := by
    intro a ha b hb acc hacc
    exact fold_inv P0 val (fun t => ∑ s ∈ Finset.range 4, gs a b t s) L.nt (Ft a b)
      (fun t ht acc hacc => hS a ha b hb t ht acc hacc) acc hacc
  have hB : ∀ a, a < L.N → ∀ acc, P0 acc →
      P0 (Nat.fold L.N (Fb a) acc) ∧ val (Nat.fold L.N (Fb a) acc) =
        val acc + ∑ b ∈ Finset.range L.N, ∑ t ∈ Finset.range L.nt, ∑ s ∈ Finset.range 4, gs a b t s := by
    intro a ha acc hacc
    exact fold_inv P0 val _ L.N (Fb a) (fun b hb acc hacc => hT a ha b hb acc hacc) acc hacc
  have h0 : P0 (Array.replicate K 0) := by simp [P0]
  have hv0 : val (Array.replicate K 0) = 0 := wsum_replicate_zero _ (by simp) K φ
  obtain ⟨hs, hv⟩ := fold_inv P0 val _ L.N Fa (fun a ha acc hacc => hB a ha acc hacc) _ h0
  rw [e]
  exact ⟨hs, by rw [show wsum (fun x : ℤ => (x : ℝ)) K (Nat.fold L.N Fa (Array.replicate K 0)) φ =
    val (Nat.fold L.N Fa (Array.replicate K 0)) from rfl, hv, hv0, zero_add]⟩

end Laszlo
