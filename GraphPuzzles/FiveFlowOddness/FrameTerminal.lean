module

public import GraphPuzzles.FiveFlowOddness.FrameBasic

@[expose] public section

/-!
# The missed vertices and the odd components

A vertex set that no edge of the matching `N` leaves has the parity of the number of its vertices
missed by `N`.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Frame

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F N : Finset E}

omit [DecidableEq E] in
/-- The degrees in `N` over a set that no edge of `N` leaves have an even sum. -/
theorem even_sum_degreeIn (K : Finset V)
    (hK : ∀ e ∈ N, G.endAt e 0 ∈ K ↔ G.endAt e 1 ∈ K) : Even (∑ w ∈ K, G.degreeIn N w) := by
  simp_rw [degreeIn_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.even_sum _ fun e he ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases h : G.endAt e 0 ∈ K
  · simp [h, (hK e he).1 h]
  · have h' : G.endAt e 1 ∉ K := fun h' ↦ h ((hK e he).2 h')
    simp [h, h']

omit [DecidableEq E] in
/-- A set that no edge of the matching leaves has the parity of its number of missed vertices. -/
theorem even_card_add_missed (hN : ∀ w, G.degreeIn N w ≤ 1) (K : Finset V)
    (hK : ∀ e ∈ N, G.endAt e 0 ∈ K ↔ G.endAt e 1 ∈ K) :
    Even (K.card + (K.filter fun w ↦ G.degreeIn N w = 0).card) := by
  have h1 : ∑ w ∈ K, G.degreeIn N w + (K.filter fun w ↦ G.degreeIn N w = 0).card = K.card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have := hN w
    split_ifs <;> omega
  obtain ⟨a, ha⟩ := even_sum_degreeIn K hK
  exact ⟨a + (K.filter fun w ↦ G.degreeIn N w = 0).card, by omega⟩

omit [DecidableEq E] in
/-- The degree in the set of all edges is the degree. -/
theorem degreeIn_univ (w : V) : G.degreeIn Finset.univ w = G.degree w := by
  unfold degreeIn degree
  rw [Finset.univ_product_univ]
  exact (Fintype.card_subtype _).symm

omit [DecidableEq V] [DecidableEq E] in
theorem fadj_symm {a b : V} (h : FAdj G F a b) : FAdj G F b a := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

/-- The missed vertices correspond to the odd components. -/
theorem terminalStatement : TerminalStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G F N hcubic _ hfr
  have hself : ∀ a, a ∈ comp G F a := fun a ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ a, .refl⟩
  constructor
  · refine Finset.card_le_card_of_injOn (comp G F) (fun a ha ↦ ?_) fun a ha b hb hab ↦ ?_
    · have ha0 : G.degreeIn N a = 0 := by simpa [terminals] using ha
      have hmiss : ((comp G F a).filter fun w ↦ G.degreeIn N w = 0) = {a} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          exact (hfr.one a w ha0 h2 (by simpa [comp] using h1)).symm
        · rintro rfl
          exact ⟨hself w, ha0⟩
      have h1 := even_card_add_missed hfr.matching (comp G F a) (fun e he ↦ by
        have hadj : FAdj G F (G.endAt e 0) (G.endAt e 1) := ⟨e, hfr.sub he, .inl ⟨rfl, rfl⟩⟩
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.tail hadj, fun h ↦ h.tail (fadj_symm hadj)⟩)
      rw [hmiss, Finset.card_singleton, Nat.even_add_one, Nat.not_even_iff_odd] at h1
      simp only [oddComponents, comps, Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), h1⟩
    · refine hfr.one a b (by simpa [terminals] using ha) (by simpa [terminals] using hb) ?_
      have h1 : b ∈ comp G F a := by rw [hab]; exact hself b
      simpa [comp] using h1
  · have h1 := even_card_add_missed hfr.matching Finset.univ (fun e _ ↦ by simp)
    have h2 := even_sum_degreeIn (G := G) (N := Finset.univ) Finset.univ (fun e _ ↦ by simp)
    simp only [degreeIn_univ, hcubic, Finset.sum_const, smul_eq_mul] at h2
    have h3 : Even (Finset.univ : Finset V).card :=
      (Nat.even_mul.1 h2).resolve_right (by decide)
    exact (Nat.even_add.1 h1).1 h3

end Frame
end FiveFlowOddness
end GraphPuzzles
