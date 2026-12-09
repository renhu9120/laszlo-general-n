/-
  Soundness of orbit keys: every key has the same `Φ` as the diagram it was computed from.
-/
import Laszlo.Checker.Check
import Laszlo.DiagramLemmas

namespace Laszlo

open Matrix BigOperators

theorem orient_cases (e : Port (Fin 10) × Port (Fin 10)) : orient e = e ∨ orient e = e.swap := by
  unfold orient
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mem_map_orient_iff (E : List (Port (Fin 10) × Port (Fin 10)))
    (e : Port (Fin 10) × Port (Fin 10)) :
    (e ∈ E.map orient ∨ e.swap ∈ E.map orient) ↔ (e ∈ E ∨ e.swap ∈ E) := by
  constructor
  · rintro (h | h)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      rcases orient_cases x with h1 | h1
      · rw [h1]; exact Or.inl hx
      · rw [h1, Prod.swap_swap]; exact Or.inr hx
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      rcases orient_cases x with h1 | h1
      · rw [h1] at hxe; subst hxe; exact Or.inr hx
      · rw [h1] at hxe
        have : x = e := by simpa using congrArg Prod.swap hxe
        subst this; exact Or.inl hx
  · rintro (h | h)
    · rcases orient_cases e with h1 | h1
      · exact Or.inl (List.mem_map.2 ⟨e, h, h1⟩)
      · exact Or.inr (List.mem_map.2 ⟨e, h, h1⟩)
    · rcases orient_cases e.swap with h1 | h1
      · exact Or.inr (List.mem_map.2 ⟨e.swap, h, h1⟩)
      · rw [Prod.swap_swap] at h1
        exact Or.inl (List.mem_map.2 ⟨e.swap, h, h1⟩)

theorem normalize_letters (d : Diagram (Fin 10)) : (normalize d).letters = d.letters := by
  funext k
  simp [normalize, Array.getD]

theorem eval_normalize (d : Diagram (Fin 10)) {n : ℕ} (X : Trip n) :
    (normalize d).eval X = d.eval X := by
  apply eval_edges_congr _ _ (normalize_letters d)
  intro e
  have hm : ∀ x, x ∈ (normalize d).edges ↔ x ∈ d.edges.map orient := fun x => by
    simp only [normalize]
    exact List.mem_mergeSort
  rw [hm, hm]
  exact mem_map_orient_iff d.edges e

theorem Phi_normalize (d : Diagram (Fin 10)) {n : ℕ} (X : Trip n) :
    Phi (normalize d) X = Phi d X := by
  unfold Phi
  simp only [eval_normalize]

theorem Phi_canonKey (dg : Diagram (Fin 5 ⊕ Fin 5)) (k : Diagram (Fin 10))
    (h : canonKey dg = some k) {n : ℕ} (X : Trip n) : Phi k X = Phi dg X := by
  unfold canonKey at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · cases h
    rw [Phi_normalize, ← Phi_gact (heuristic dg).g dg X]
    unfold Phi
    simp only [eval_relabel, eval_flip]

theorem sameD_eq {a b : Diagram (Fin 10)} (h : sameD a b = true) : a = b := by
  unfold sameD at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_finRange,
    forall_const] at h
  obtain ⟨hL, hE⟩ := h
  cases a
  cases b
  simp only at hL hE
  subst hE
  congr
  funext k
  exact hL k

theorem KeyTable.find_spec (kt : KeyTable) (d : Diagram (Fin 10)) (i : ℕ)
    (h : kt.find d = some i) : ∃ hi : i < kt.keys.size, kt.keys[i] = d := by
  unfold KeyTable.find at h
  split at h
  · exact absurd h (by simp)
  · rename_i j _
    split at h
    · rename_i hj
      split at h
      · rename_i hs
        cases h
        exact ⟨hj, sameD_eq hs⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem keyIdx_spec (kt : KeyTable) (dg : Diagram (Fin 5 ⊕ Fin 5))
    (h : keyIdx kt dg < kt.keys.size) {n : ℕ} (X : Trip n) :
    Phi (kt.keys[keyIdx kt dg]'h) X = Phi dg X := by
  have hb : (canonKey dg).bind kt.find = some (keyIdx kt dg) := by
    unfold keyIdx at h ⊢
    cases hc : (canonKey dg).bind kt.find with
    | none => rw [hc] at h; simp at h
    | some i => rfl
  cases hk : canonKey dg with
  | none => rw [hk] at hb; simp at hb
  | some k =>
    rw [hk] at hb
    obtain ⟨_, hki⟩ := KeyTable.find_spec kt k _ hb
    rw [hki]
    exact Phi_canonKey dg k hk X

end Laszlo
