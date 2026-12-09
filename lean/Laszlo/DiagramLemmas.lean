/-
  Basic invariance lemmas for contraction diagrams.
-/
import Laszlo.Diagram

namespace Laszlo

open Matrix BigOperators

variable {n : ℕ}

/-! ### Helpers -/

theorem edgesOk_append {ι : Type} (A B : List (Port ι × Port ι)) (v : Port ι → Fin n) :
    EdgesOk (A ++ B) v ↔ EdgesOk A v ∧ EdgesOk B v := by
  unfold EdgesOk
  simp only [List.mem_append, or_imp, forall_and]

theorem edgesOk_map {ι κ : Type} (f : Port ι → Port κ) (E : List (Port ι × Port ι))
    (v : Port κ → Fin n) :
    EdgesOk (E.map (fun e => (f e.1, f e.2))) v ↔ EdgesOk E (v ∘ f) := by
  unfold EdgesOk
  constructor
  · intro h e he
    exact h _ (List.mem_map_of_mem he)
  · intro h e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact h e' he'

theorem edgesOk_ofFn {ι : Type} {r : ℕ} (g : Fin r → Port ι × Port ι) (v : Port ι → Fin n) :
    EdgesOk (List.ofFn g) v ↔ ∀ k, v (g k).1 = v (g k).2 := by
  unfold EdgesOk
  simp [List.mem_ofFn]

/-- Combine port assignments on `ι` and `κ` into one on `ι ⊕ κ`. -/
def combEquiv (ι κ : Type) (n : ℕ) :
    (Port ι → Fin n) × (Port κ → Fin n) ≃ (Port (ι ⊕ κ) → Fin n) where
  toFun vw p := Sum.elim (fun a => vw.1 (a, p.2)) (fun b => vw.2 (b, p.2)) p.1
  invFun v := (fun p => v (liftL p), fun p => v (liftR p))
  left_inv vw := by
    rcases vw with ⟨v1, v2⟩
    rfl
  right_inv v := by
    funext p
    rcases p with ⟨a | b, i⟩ <;> rfl

@[simp] theorem combEquiv_liftL {ι κ : Type} (vw : (Port ι → Fin n) × (Port κ → Fin n))
    (p : Port ι) : combEquiv ι κ n vw (liftL p) = vw.1 p := rfl

@[simp] theorem combEquiv_liftR {ι κ : Type} (vw : (Port ι → Fin n) × (Port κ → Fin n))
    (p : Port κ) : combEquiv ι κ n vw (liftR p) = vw.2 p := rfl

theorem edgesOk_combEquiv {ι κ : Type} (E1 : List (Port ι × Port ι))
    (E2 : List (Port κ × Port κ)) (v1 : Port ι → Fin n) (v2 : Port κ → Fin n) :
    EdgesOk (E1.map (fun e => (liftL e.1, liftL e.2)) ++
      E2.map (fun e => (liftR e.1, liftR e.2))) (combEquiv ι κ n (v1, v2)) ↔
      EdgesOk E1 v1 ∧ EdgesOk E2 v2 := by
  rw [edgesOk_append, edgesOk_map, edgesOk_map]
  rfl

theorem weight_combEquiv {ι κ : Type} [Fintype ι] [Fintype κ] (L1 : ι → Lt) (L2 : κ → Lt)
    (X : Trip n) (v1 : Port ι → Fin n) (v2 : Port κ → Fin n) :
    weight (Sum.elim L1 L2) X (combEquiv ι κ n (v1, v2)) = weight L1 X v1 * weight L2 X v2 := by
  unfold weight
  rw [Fintype.prod_sum_type]
  rfl

/-- The gluing lemma (Lemma 2.1): `⟨t, L_τ s⟩` is the value of the glued closed diagram. -/
theorem tinner_glue {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {r : ℕ}
    (t : OTerm ι r) (s : OTerm κ r) (τ : Equiv.Perm (Fin r)) (X : Trip n) :
    tinner (t.eval X) (tact τ (s.eval X)) = (glue t s τ).eval X := by
  unfold tinner tact OTerm.eval Diagram.eval
  rw [← (combEquiv ι κ n).sum_comp, Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v2 _ => ?_
  rw [Finset.sum_eq_single (fun k => v1 (t.free k))]
  · rw [ite_zero_mul_ite_zero]
    refine if_congr ?_ (weight_combEquiv _ _ X v1 v2).symm rfl
    show _ ↔ EdgesOk (_ ++ _ ++ _) _
    rw [edgesOk_append, edgesOk_combEquiv, edgesOk_ofFn]
    simp only [combEquiv_liftL, combEquiv_liftR, Function.comp_apply]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun k => (h3 k).symm⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun _ => trivial⟩, h2, fun k => (h3 k).symm⟩
  · intro x _ hx
    have : ¬ (∀ k, v1 (t.free k) = x k) := fun h => hx (funext fun k => (h k).symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The value of a disjoint union is the product of the values. -/
theorem eval_union {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : Diagram ι) (d' : Diagram κ) (X : Trip n) :
    (d.union d').eval X = d.eval X * d'.eval X := by
  unfold Diagram.eval
  rw [← (combEquiv ι κ n).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => ?_
  rw [ite_zero_mul_ite_zero]
  simp only [Diagram.union]
  rw [weight_combEquiv]
  exact if_congr (edgesOk_combEquiv _ _ v1 v2) rfl rfl

/-- Relabelling letters does not change the value. -/
theorem eval_relabel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (d : Diagram ι) (X : Trip n) :
    (d.relabel e).eval X = d.eval X := by
  unfold Diagram.eval
  rw [← ((e.prodCongr (Equiv.refl (Fin 2))).arrowCongr (Equiv.refl (Fin n))).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hv : ∀ a i, ((e.prodCongr (Equiv.refl (Fin 2))).arrowCongr (Equiv.refl (Fin n))) w
      (e a, i) = w (a, i) := by
    intro a i
    simp [Equiv.arrowCongr_apply]
  refine if_congr ?_ ?_ rfl
  · refine (edgesOk_map (fun p : Port ι => ((e p.1, p.2) : Port κ)) d.edges _).trans ?_
    have : (((e.prodCongr (Equiv.refl (Fin 2))).arrowCongr (Equiv.refl (Fin n))) w ∘
        fun p : Port ι => ((e p.1, p.2) : Port κ)) = w := funext fun p => hv p.1 p.2
    rw [this]
  · unfold weight
    rw [← e.prod_comp]
    simp only [Diagram.relabel, Function.comp_apply, Equiv.symm_apply_apply, hv]

theorem portFlip_portFlip (b : Bool) (i : Fin 2) : portFlip b (portFlip b i) = i := by
  cases b <;> fin_cases i <;> decide

/-- The involution of ports underlying `Diagram.flip`. -/
def flipPorts {ι : Type} (f : ι → Bool) : Port ι ≃ Port ι where
  toFun p := (p.1, portFlip (f p.1) p.2)
  invFun p := (p.1, portFlip (f p.1) p.2)
  left_inv p := by
    rcases p with ⟨a, i⟩
    simp [portFlip_portFlip]
  right_inv p := by
    rcases p with ⟨a, i⟩
    simp [portFlip_portFlip]

/-- Reversing letters (exchanging their ports and toggling their transpose flags) does not
change the value. -/
theorem eval_flip {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Bool) (d : Diagram ι)
    (X : Trip n) : (d.flip f).eval X = d.eval X := by
  unfold Diagram.eval
  rw [← ((flipPorts f).arrowCongr (Equiv.refl (Fin n))).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hv : ∀ p, ((flipPorts f).arrowCongr (Equiv.refl (Fin n))) w p
      = w (p.1, portFlip (f p.1) p.2) := fun p => rfl
  refine if_congr ?_ ?_ rfl
  · refine (edgesOk_map (flipPorts f) d.edges _).trans ?_
    have : (((flipPorts f).arrowCongr (Equiv.refl (Fin n))) w ∘ flipPorts f) = w := by
      funext p
      rcases p with ⟨a, i⟩
      show w (a, portFlip (f a) (portFlip (f a) i)) = w (a, i)
      rw [portFlip_portFlip]
    rw [this]
  · unfold weight
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Diagram.flip, hv]
    rcases d.letters k with ⟨l, b⟩
    cases f k <;> cases b <;> simp [ent, portFlip]

/-- The edge list matters only through the set of its edges, up to orientation. -/
theorem eval_edges_congr {ι : Type} [Fintype ι] [DecidableEq ι] (d d' : Diagram ι)
    (hL : d.letters = d'.letters)
    (hE : ∀ e, (e ∈ d.edges ∨ e.swap ∈ d.edges) ↔ (e ∈ d'.edges ∨ e.swap ∈ d'.edges))
    (X : Trip n) : d.eval X = d'.eval X := by
  unfold Diagram.eval
  have key : ∀ (E E' : List (Port ι × Port ι)),
      (∀ e, (e ∈ E ∨ e.swap ∈ E) ↔ (e ∈ E' ∨ e.swap ∈ E')) →
      ∀ v : Port ι → Fin n, EdgesOk E v → EdgesOk E' v := by
    intro E E' h v hv e he
    rcases (h e).2 (Or.inl he) with h1 | h1
    · exact hv e h1
    · exact (hv _ h1).symm
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hL]
  exact if_congr ⟨key _ _ hE v, key _ _ (fun e => (hE e).symm) v⟩ rfl rfl

/-- Action of `𝒢` on a diagram corresponds to the action on triples. -/
theorem eval_gact {ι : Type} [Fintype ι] [DecidableEq ι] (g : G) (d : Diagram ι) (X : Trip n) :
    (d.gact g).eval X = d.eval (tripAct g X) := by
  unfold Diagram.eval weight
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Diagram.gact]
  refine if_congr Iff.rfl (Finset.prod_congr rfl fun k _ => ?_) rfl
  rcases g with ⟨a, b⟩
  rcases d.letters k with ⟨l, c⟩
  cases a <;> cases b <;> cases c <;> simp [ent, tripAct]

theorem Letter.swapAC_swapAC (l : Letter) : l.swapAC.swapAC = l := by
  cases l <;> rfl

theorem tripAct_tripAct (g h : G) (X : Trip n) :
    tripAct g (tripAct h X) = tripAct (xor g.1 h.1, xor g.2 h.2) X := by
  funext l
  rcases g with ⟨a, b⟩
  rcases h with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [tripAct, Letter.swapAC_swapAC]

/-- `Φ` is invariant under the action of `𝒢` on diagrams. -/
theorem Phi_gact {ι : Type} [Fintype ι] [DecidableEq ι] (g : G) (d : Diagram ι) (X : Trip n) :
    Phi (d.gact g) X = Phi d X := by
  unfold Phi
  simp only [eval_gact, tripAct_tripAct]
  rcases g with ⟨a, b⟩
  cases a <;> cases b <;> simp [Fintype.sum_prod_type] <;> ring

end Laszlo
