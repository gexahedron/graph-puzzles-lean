module

public import GraphPuzzles.PrimitiveSnark.Defs

@[expose] public section

/-!
# General facts on `FinGraph`s used in the completion (Section 3)

* `SameOn Γ Γ'`: same vertices and edges, and the ends agree on the edges; every property used
  in the statements (cubic, closed, colourable, simple, `2`-connected) transfers.
* `twoConnected_of_cuts`: a closed cubic graph with more than two vertices in which every
  nontrivial cut has at least two edges is `2`-connected (a cut vertex `v` would give two
  disjoint cuts of size at least two made of edges at `v`).
* `bridgeless_of_cuts`: the cut hypothesis of Proposition 3.2 makes a loopless cubic graph
  bridgeless.
* the free ends of `G.pole X`: their number is `|δ(X)|`, and the number of them whose edge has
  its other end at `c ∈ X` is the number of edges of `δ(X)` at `c`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

/-! ## Degrees and congruence of ends -/

theorem degIn_congr {Γ Γ' : FinGraph} {F : Finset ℕ}
    (h : ∀ e ∈ F, ∀ i, Γ.ends e i = Γ'.ends e i) (v : ℕ) : Γ.degIn F v = Γ'.degIn F v := by
  rw [degIn_eq_sum, degIn_eq_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [h e he 0, h e he 1]

theorem halfEdgesIn_congr {Γ Γ' : FinGraph} {F : Finset ℕ}
    (h : ∀ e ∈ F, ∀ i, Γ.ends e i = Γ'.ends e i) (v : ℕ) :
    Γ.halfEdgesIn F v = Γ'.halfEdgesIn F v := by
  unfold halfEdgesIn
  apply Finset.filter_congr
  intro x hx
  rw [mem_product] at hx
  rw [h x.1 hx.1 x.2]

/-- Degrees along an injective map of edges whose ends correspond. -/
theorem degIn_image_iff {Γ Γ' : FinGraph} {F : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f F)
    {u v : ℕ} (h : ∀ e ∈ F, ∀ i, (Γ'.ends (f e) i = u ↔ Γ.ends e i = v)) :
    Γ'.degIn (F.image f) u = Γ.degIn F v := by
  rw [degIn_eq_sum, degIn_eq_sum, Finset.sum_image hf]
  apply Finset.sum_congr rfl
  intro e he
  have key : ∀ i, (if Γ'.ends (f e) i = u then 1 else 0) = (if Γ.ends e i = v then 1 else 0 : ℕ) := by
    intro i
    by_cases c : Γ.ends e i = v
    · rw [ite_eq_left ((h e he i).mpr c), ite_eq_left c]
    · rw [ite_eq_right (mt (h e he i).mp c), ite_eq_right c]
  rw [key 0, key 1]

/-- The contribution `[ends e 0 = v] + [ends e 1 = v]` of one edge to a degree. -/
theorem degIn_singleton (Γ : FinGraph) (e v : ℕ) :
    Γ.degIn {e} v = (if Γ.ends e 0 = v then 1 else 0) + (if Γ.ends e 1 = v then 1 else 0) := by
  rw [degIn_eq_sum, Finset.sum_singleton]

theorem degIn_pair (Γ : FinGraph) {e f : ℕ} (hef : e ≠ f) (v : ℕ) :
    Γ.degIn {e, f} v = ((if Γ.ends e 0 = v then 1 else 0) + (if Γ.ends e 1 = v then 1 else 0)) +
      ((if Γ.ends f 0 = v then 1 else 0) + (if Γ.ends f 1 = v then 1 else 0)) := by
  rw [degIn_eq_sum, Finset.sum_pair hef]

/-! ## Graphs agreeing on their edges -/

/-- Same vertices and edges, and the ends agree on the edges. -/
structure SameOn (Γ Γ' : FinGraph) : Prop where
  vs : Γ.Vs = Γ'.Vs
  es : Γ.Es = Γ'.Es
  ends : ∀ e ∈ Γ.Es, ∀ i, Γ.ends e i = Γ'.ends e i

namespace SameOn

variable {Γ Γ' : FinGraph} (h : SameOn Γ Γ')
include h

theorem symm : SameOn Γ' Γ :=
  ⟨h.vs.symm, h.es.symm, fun e he i ↦ (h.ends e (h.es ▸ he) i).symm⟩

theorem halfEdgesIn_eq (v : ℕ) : Γ.halfEdgesIn Γ.Es v = Γ'.halfEdgesIn Γ'.Es v := by
  rw [← h.es]; exact halfEdgesIn_congr h.ends v

theorem edgesIn_eq (X : Finset ℕ) : Γ.edgesIn X = Γ'.edgesIn X := by
  unfold edgesIn
  rw [← h.es]
  apply Finset.filter_congr
  intro e he
  constructor
  · intro hh i
    have := hh i
    rwa [h.ends e he i] at this
  · intro hh i
    rw [h.ends e he i]; exact hh i

theorem bd_eq (X : Finset ℕ) : Γ.bd X = Γ'.bd X := by
  unfold bd
  rw [← h.es]
  apply Finset.filter_congr
  intro e he
  rw [h.ends e he 0, h.ends e he 1]

theorem isClosed (hc : Γ.IsClosed) : Γ'.IsClosed := by
  intro e he i
  rw [← h.vs, ← h.ends e (h.es ▸ he) i]
  exact hc e (h.es ▸ he) i

theorem isCubic (hc : Γ.IsCubic) : Γ'.IsCubic := by
  intro v hv
  unfold deg degIn
  rw [← h.halfEdgesIn_eq]
  exact hc v (h.vs ▸ hv)

theorem isColouring {c : ℕ → Color} (hc : Γ.IsColouring c) : Γ'.IsColouring c := by
  refine ⟨fun e he ↦ hc.1 e (h.es ▸ he), fun v hv h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  rw [← h.halfEdgesIn_eq] at hh₁ hh₂
  exact hc.2 v (h.vs ▸ hv) h₁ hh₁ h₂ hh₂

theorem colourable_iff : Γ.Colourable ↔ Γ'.Colourable :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, h.isColouring hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, h.symm.isColouring hc⟩⟩

theorem isSnark (hs : IsSnark Γ) : IsSnark Γ' :=
  ⟨⟨h.isClosed hs.1.1, h.isCubic hs.1.2⟩, fun hc ↦ hs.2 (h.colourable_iff.mpr hc)⟩

theorem isSimple (hs : IsSimple Γ) : IsSimple Γ' := by
  refine ⟨fun e he ↦ ?_, fun e he f hf hef ↦ ?_⟩
  · have he' := h.es ▸ he
    rw [← h.ends e he' 0, ← h.ends e he' 1]
    exact hs.1 e he'
  · have he' := h.es ▸ he
    have hf' := h.es ▸ hf
    rw [← h.ends e he' 0, ← h.ends e he' 1, ← h.ends f hf' 0, ← h.ends f hf' 1]
    exact hs.2 e he' f hf' hef

theorem inducedConnected {X : Finset ℕ} (hc : InducedConnected Γ X) : InducedConnected Γ' X := by
  refine ⟨hc.1, fun Y hY hne hYX ↦ ?_⟩
  obtain ⟨e, he, hcr⟩ := hc.2 Y hY hne hYX
  have heE : e ∈ Γ.Es := (mem_edgesIn.mp he).1
  refine ⟨e, h.edgesIn_eq X ▸ he, ?_⟩
  rwa [← h.ends e heE 0, ← h.ends e heE 1]

theorem twoConnected (hc : TwoConnected Γ) : TwoConnected Γ' := by
  refine ⟨?_, h.vs ▸ hc.2.1, fun v hv ↦ ?_⟩
  · have := h.inducedConnected hc.1
    unfold Connected
    rwa [← h.vs]
  · have := h.inducedConnected (hc.2.2 v (h.vs ▸ hv))
    rwa [← h.vs]

end SameOn

/-! ## Two-connectivity from cuts -/

theorem card_le_degIn_of_incident {Γ : FinGraph} {S : Finset ℕ} {v : ℕ}
    (h : ∀ e ∈ S, ∃ i, Γ.ends e i = v) : S.card ≤ Γ.degIn S v := by
  rw [degIn_eq_sum, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨i, hi⟩ := h e he
  have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl
  · rw [ite_eq_left hi]; omega
  · rw [ite_eq_left hi]; omega

/-- A closed cubic graph with more than two vertices in which every nontrivial cut has at least
two edges is `2`-connected. -/
theorem twoConnected_of_cuts {Γ : FinGraph} (hcl : Γ.IsClosed) (hcub : Γ.IsCubic)
    (hcard : 2 < Γ.Vs.card)
    (hcut : ∀ Y ⊆ Γ.Vs, Y.Nonempty → Y ≠ Γ.Vs → 2 ≤ (Γ.bd Y).card) : TwoConnected Γ := by
  have hconn : ∀ Y ⊆ Γ.Vs, Y.Nonempty → Y ≠ Γ.Vs →
      ∃ e ∈ Γ.edgesIn Γ.Vs, ¬ (Γ.ends e 0 ∈ Y ↔ Γ.ends e 1 ∈ Y) := by
    intro Y hY hne hYV
    have h2 := hcut Y hY hne hYV
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (Γ.bd Y).card by omega)
    rw [mem_bd] at he
    exact ⟨e, mem_edgesIn.mpr ⟨he.1, hcl e he.1⟩, he.2⟩
  have hVne : Γ.Vs.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨⟨hVne, hconn⟩, hcard, fun v hv ↦ ⟨?_, ?_⟩⟩
  · apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hv]
    omega
  · intro Y hY hne hYW
    by_contra hno
    push Not at hno
    set W := Γ.Vs.erase v with hW
    set Z := W \ Y with hZ
    have hvY : v ∉ Y := fun h ↦ by have := hY h; simp [hW] at this
    have hvZ : v ∉ Z := by simp [hZ, hW]
    have hYV : Y ⊆ Γ.Vs := fun x hx ↦ (Finset.mem_erase.mp (hY hx)).2
    have hZV : Z ⊆ Γ.Vs := fun x hx ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
    have hZne : Z.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty, hZ, Finset.sdiff_eq_empty_iff_subset] at h0
      exact hYW (Finset.Subset.antisymm hY h0)
    -- every edge leaving `Y` or `Z` is at `v`
    have hatv : ∀ U, (U = Y ∨ U = Z) → ∀ e ∈ Γ.bd U, ∃ i, Γ.ends e i = v := by
      intro U hU e he
      rw [mem_bd] at he
      by_contra hnv
      push Not at hnv
      have hin : e ∈ Γ.edgesIn W := by
        rw [mem_edgesIn]
        exact ⟨he.1, fun i ↦ Finset.mem_erase.mpr ⟨hnv i, hcl e he.1 i⟩⟩
      have hYe := hno e hin
      rcases hU with rfl | rfl
      · exact he.2 hYe
      · apply he.2
        have h0 : Γ.ends e 0 ∈ W := (mem_edgesIn.mp hin).2 0
        have h1 : Γ.ends e 1 ∈ W := (mem_edgesIn.mp hin).2 1
        simp only [hZ, Finset.mem_sdiff, h0, h1, true_and]
        exact not_congr hYe
    have hdisj : Disjoint (Γ.bd Y) (Γ.bd Z) := by
      rw [Finset.disjoint_left]
      intro e heY heZ
      obtain ⟨i, hi⟩ := hatv Y (Or.inl rfl) e heY
      have hY' := (mem_bd.mp heY).2
      have hZ' := (mem_bd.mp heZ).2
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · rw [hi] at hY' hZ'
        have hu : Γ.ends e 1 ∈ Y := by tauto
        have hu' : Γ.ends e 1 ∈ Z := by tauto
        exact (Finset.mem_sdiff.mp hu').2 hu
      · rw [hi] at hY' hZ'
        have hu : Γ.ends e 0 ∈ Y := by tauto
        have hu' : Γ.ends e 0 ∈ Z := by tauto
        exact (Finset.mem_sdiff.mp hu').2 hu
    have h1 := hcut Y hYV hne (fun h ↦ hvY (h ▸ hv))
    have h2 := hcut Z hZV hZne (fun h ↦ hvZ (h ▸ hv))
    have hS : (Γ.bd Y ∪ Γ.bd Z).card ≤ Γ.degIn (Γ.bd Y ∪ Γ.bd Z) v := by
      apply card_le_degIn_of_incident
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hatv Y (Or.inl rfl) e he
      · exact hatv Z (Or.inr rfl) e he
    have hle : Γ.degIn (Γ.bd Y ∪ Γ.bd Z) v ≤ Γ.degIn Γ.Es v :=
      degIn_mono (Finset.union_subset (bd_subset Y) (bd_subset Z)) v
    have h3 : Γ.degIn Γ.Es v = 3 := hcub v hv
    rw [Finset.card_union_of_disjoint hdisj] at hS
    omega

/-! ## Bridgeless graphs from the cut hypothesis -/

theorem card_bd_ne_one_of_card_le_one {Γ : FinGraph} (hcub : Γ.IsCubic)
    (hloop : ∀ e ∈ Γ.Es, Γ.ends e 0 ≠ Γ.ends e 1) {S : Finset ℕ} (hS : S ⊆ Γ.Vs)
    (hc : S.card ≤ 1) : (Γ.bd S).card ≠ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    have : Γ.bd ∅ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_bd] at he
      simp at he
    rw [this]; simp
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    have h3 := three_mul_card_eq hcub hS
    have hE : Γ.edgesIn {v} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_edgesIn] at he
      have h0 := he.2 0
      have h1 := he.2 1
      rw [Finset.mem_singleton] at h0 h1
      exact hloop e he.1 (h0.trans h1.symm)
    rw [hE, Finset.card_singleton] at h3
    simp at h3
    omega

/-- The cut hypothesis of Proposition 3.2 makes a closed loopless cubic graph bridgeless. -/
theorem bridgeless_of_cuts {G : FinGraph} (hcl : G.IsClosed) (hcub : G.IsCubic)
    (hloop : ∀ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1)
    (hcut : ∀ S ⊆ G.Vs, 2 ≤ S.card → 2 ≤ (G.Vs \ S).card → 4 ≤ (G.bd S).card) :
    Bridgeless G := by
  intro Y hY h1
  by_cases hY2 : 2 ≤ Y.card
  · by_cases hC2 : 2 ≤ (G.Vs \ Y).card
    · have := hcut Y hY hY2 hC2; omega
    · have hb := bd_compl hcl Y
      apply card_bd_ne_one_of_card_le_one (S := G.Vs \ Y) hcub hloop Finset.sdiff_subset (by omega)
      rw [hb]; exact h1
  · exact card_bd_ne_one_of_card_le_one hcub hloop hY (by omega) h1

/-! ## Free ends of `G.pole X` -/

theorem mem_freeEnds_pole {G : FinGraph} {X : Finset ℕ} {h : ℕ × Fin 2} :
    h ∈ freeEnds (G.pole X) ↔ h.1 ∈ G.edgesIn X ∪ G.bd X ∧ G.ends h.1 h.2 ∉ X := by
  unfold freeEnds halfEdges
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  rfl

/-- The free ends of `G.pole X` whose edge has its other end at `c` correspond to the edges of
`δ(X)` at `c`. -/
theorem card_freeEnds_pole_fibre {G : FinGraph} {X : Finset ℕ} (c : ℕ) :
    ((freeEnds (G.pole X)).filter fun h ↦ G.ends h.1 (Fin.rev h.2) = c).card =
      if c ∈ X then G.degIn (G.bd X) c else 0 := by
  split_ifs with hc
  · unfold degIn
    apply Finset.card_nbij' (fun h ↦ (h.1, Fin.rev h.2)) (fun h ↦ (h.1, Fin.rev h.2))
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter, mem_freeEnds_pole] at hh
      rw [Finset.mem_coe, mem_halfEdgesIn]
      refine ⟨?_, hh.2⟩
      rcases Finset.mem_union.mp hh.1.1 with he | he
      · exact absurd ((mem_edgesIn.mp he).2 h.2) hh.1.2
      · exact he
    · intro h hh
      rw [Finset.mem_coe, mem_halfEdgesIn] at hh
      rw [Finset.mem_coe, Finset.mem_filter, mem_freeEnds_pole]
      simp only [Fin.rev_rev]
      refine ⟨⟨Finset.mem_union_right _ hh.1, ?_⟩, hh.2⟩
      intro hin
      have hb := (mem_bd.mp hh.1).2
      have hi2 : h.2 = 0 ∨ h.2 = 1 := by omega
      rcases hi2 with h2 | h2
      · rw [h2] at hh hin
        exact hb ⟨fun _ ↦ hin, fun _ ↦ hh.2 ▸ hc⟩
      · rw [h2] at hh hin
        exact hb ⟨fun _ ↦ hh.2 ▸ hc, fun _ ↦ hin⟩
    · intro h _; simp
    · intro h _; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh heq
    rw [mem_freeEnds_pole] at hh
    rcases Finset.mem_union.mp hh.1 with he | he
    · exact hh.2 ((mem_edgesIn.mp he).2 h.2)
    · have hb := (mem_bd.mp he).2
      have hi2 : h.2 = 0 ∨ h.2 = 1 := by omega
      rcases hi2 with h2 | h2
      · rw [h2] at hh heq
        exact hb ⟨fun h0 ↦ absurd h0 hh.2, fun h1 ↦ absurd (heq ▸ h1) hc⟩
      · rw [h2] at hh heq
        exact hb ⟨fun h0 ↦ absurd (heq ▸ h0) hc, fun h1 ↦ absurd h1 hh.2⟩

/-- `G.pole X` has `|δ(X)|` free ends. -/
theorem card_freeEnds_pole {G : FinGraph} {X : Finset ℕ} :
    (freeEnds (G.pole X)).card = (G.bd X).card := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun h : ℕ × Fin 2 ↦ G.ends h.1 (Fin.rev h.2))
    (s := freeEnds (G.pole X)) (t := X) (by
      intro h hh
      simp only [Finset.mem_coe] at hh ⊢
      rw [mem_freeEnds_pole] at hh
      rcases Finset.mem_union.mp hh.1 with he | he
      · exact absurd ((mem_edgesIn.mp he).2 h.2) hh.2
      · have hb := (mem_bd.mp he).2
        have hi2 : h.2 = 0 ∨ h.2 = 1 := by omega
        rcases hi2 with h2 | h2
        · rw [h2] at hh ⊢
          by_contra h1
          exact hb ⟨fun h0 ↦ absurd h0 hh.2, fun h1' ↦ absurd h1' h1⟩
        · rw [h2] at hh ⊢
          by_contra h0
          exact hb ⟨fun h0' ↦ absurd h0' h0, fun h1 ↦ absurd h1 hh.2⟩)
  rw [hsum]
  have : ∀ c ∈ X, ((freeEnds (G.pole X)).filter fun h ↦ G.ends h.1 (Fin.rev h.2) = c).card =
      G.degIn (G.bd X) c := by
    intro c hc
    rw [card_freeEnds_pole_fibre, ite_eq_left hc]
  rw [Finset.sum_congr rfl this, sum_degIn_eq]
  rw [Finset.sum_congr rfl (fun e he ↦ endsIn_of_mem_bd he)]
  simp

/-! ## Fibres as subtypes -/

theorem card_fibre_subtype {α : Type*} [DecidableEq α] (F : Finset α) (p : α → Prop)
    [DecidablePred p] [Fintype {x : F // p x.1}] :
    Fintype.card {x : F // p x.1} = (F.filter p).card := by
  rw [← Fintype.card_coe (F.filter p)]
  apply Fintype.card_congr
  exact {
    toFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
    invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
