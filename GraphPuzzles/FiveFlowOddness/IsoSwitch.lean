module

public import GraphPuzzles.FiveFlowOddness.IsoBasic

@[expose] public section

/-!
# Switching an even subgraph along an even set of matching edges

`F` is even, `N` a matching inside `F`, and `Z ⊆ Fᶜ ∪ N` is even. The symmetric difference
`switch F Z` is even; it covers all vertices covered by `F` and all vertices covered by `Z`, and
its odd components are at most as many as the vertices missed by `N`.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Iso

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The symmetric difference. -/
def switch (F Z : Finset E) : Finset E := (F \ Z) ∪ (Z \ F)

/-- The degrees at `w` in the four parts `N \ Z`, `N ∩ Z`, `Z \ F`, `F \ N`. -/
theorem degree_parts (G : LoopMultigraph V E) {F N Z : Finset E} (hN : N ⊆ F)
    (hZ : Z ⊆ Fᶜ ∪ N) (w : V) :
    ∃ a b c r : ℕ, G.degreeIn N w = a + b ∧ G.degreeIn F w = a + b + r ∧
      G.degreeIn Z w = b + c ∧ G.degreeIn (switch F Z) w = a + r + c ∧
      G.degreeIn ((N \ Z) ∪ (Z \ F)) w = a + c ∧ a + b + r + c ≤ G.degree w := by
  have key : ∀ e ∈ Z, e ∈ F → e ∈ N := fun e he hF ↦ by
    have := hZ he
    simp only [Finset.mem_union, Finset.mem_compl] at this
    tauto
  have hsub : ∀ e ∈ N, e ∈ F := fun e he ↦ hN he
  have d1 : Disjoint (N \ Z) (N ∩ Z) :=
    Finset.disjoint_left.2 fun e ↦ by simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have d2 : Disjoint N (F \ N) :=
    Finset.disjoint_left.2 fun e ↦ by simp only [Finset.mem_sdiff]; tauto
  have d3 : Disjoint (N ∩ Z) (Z \ F) :=
    Finset.disjoint_left.2 fun e ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter]; have := hsub e; tauto
  have d4 : Disjoint (N \ Z) (F \ N) :=
    Finset.disjoint_left.2 fun e ↦ by simp only [Finset.mem_sdiff]; tauto
  have d5 : Disjoint ((N \ Z) ∪ (F \ N)) (Z \ F) :=
    Finset.disjoint_left.2 fun e ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_union]; have := hsub e; tauto
  have d6 : Disjoint (N \ Z) (Z \ F) :=
    Finset.disjoint_left.2 fun e ↦ by simp only [Finset.mem_sdiff]; tauto
  have d7 : Disjoint F (Z \ F) :=
    Finset.disjoint_left.2 fun e ↦ by simp only [Finset.mem_sdiff]; tauto
  have e1 : N = (N \ Z) ∪ (N ∩ Z) := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
  have e2 : F = N ∪ (F \ N) := (Finset.union_sdiff_of_subset hN).symm
  have e3 : Z = (N ∩ Z) ∪ (Z \ F) := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    have := key e; have := hsub e; tauto
  have e4 : switch F Z = ((N \ Z) ∪ (F \ N)) ∪ (Z \ F) := by
    ext e; simp only [switch, Finset.mem_sdiff, Finset.mem_union]
    have := key e; have := hsub e; tauto
  have h1 : G.degreeIn N w = _ := (congrArg (G.degreeIn · w) e1).trans (degreeIn_union G d1 w)
  have h2 : G.degreeIn F w = _ := (congrArg (G.degreeIn · w) e2).trans (degreeIn_union G d2 w)
  have h3 : G.degreeIn Z w = _ := (congrArg (G.degreeIn · w) e3).trans (degreeIn_union G d3 w)
  have h4 := degreeIn_union G d5 w
  rw [← e4, degreeIn_union G d4] at h4
  have h5 := degreeIn_le_degree G (F ∪ (Z \ F)) w
  rw [degreeIn_union G d7] at h5
  exact ⟨_, _, _, _, h1, by rw [h2, h1], h3, h4, degreeIn_union G d6 w, by rw [← h1, ← h2]; exact h5⟩

/-- Step 1 of the lane: in a cubic graph an even set `Z ⊆ Fᶜ ∪ N` does not meet a vertex of
degree zero in `F`, if `F` has the least number of such vertices. -/
theorem no_even_at_isolated (hT : TerminalStatement.{u, v}) (G : LoopMultigraph V E)
    {F N : Finset E} (hdeg : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hodd : (oddComponents G F).card ≤ 4)
    (hmin : ∀ F', G.IsEvenEdgeSet F' → (oddComponents G F').card ≤ 4 →
      (isolated G F).card ≤ (isolated G F').card)
    (hN : IsFrame G F N) {Z : Finset E} (hZ : Z ⊆ Fᶜ ∪ N) (hZe : G.IsEvenEdgeSet Z) {x : V}
    (hx : G.degreeIn F x = 0) : G.degreeIn Z x = 0 := by
  by_contra hxZ
  have hFd := (G.isEvenEdgeSet_iff_even_degree F).1 hF
  have hZd := (G.isEvenEdgeSet_iff_even_degree Z).1 hZe
  have heven : G.IsEvenEdgeSet (switch F Z) := by
    rw [isEvenEdgeSet_iff_even_degree]
    intro w
    obtain ⟨a, b, c, r, h1, h2, h3, h4, h5, h6⟩ := degree_parts G hN.sub hZ w
    have := hFd w
    have := hZd w
    rw [h2] at *
    rw [h3] at *
    rw [h4]
    rw [Nat.even_iff] at *
    omega
  have hcard : (oddComponents G (switch F Z)).card ≤ 4 := by
    refine le_trans ?_ ((hT V E G F N hdeg hF hN).1.trans hodd)
    have hsub : (N \ Z) ∪ (Z \ F) ⊆ switch F Z :=
      Finset.union_subset_union (Finset.sdiff_subset_sdiff hN.sub subset_rfl) subset_rfl
    refine (card_oddComponents_le G hsub).trans (Finset.card_le_card fun w hw ↦ ?_)
    simp only [terminals, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨a, b, c, r, h1, h2, h3, h4, h5, h6⟩ := degree_parts G hN.sub hZ w
    have e1 := hFd w
    have e2 := hZd w
    have e3 := hN.matching w
    rw [hdeg w] at h6
    rw [h2] at e1
    rw [h3] at e2
    rw [Nat.even_iff] at e1 e2
    omega
  have hlt : (isolated G (switch F Z)).card < (isolated G F).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)
    · intro w hw
      simp only [isolated, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨a, b, c, r, h1, h2, h3, h4, h5, h6⟩ := degree_parts G hN.sub hZ w
      have e1 := hFd w
      have e3 := hN.matching w
      rw [h2] at e1
      rw [Nat.even_iff] at e1
      omega
    · simpa [isolated] using hx
    · simp only [isolated, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨a, b, c, r, h1, h2, h3, h4, h5, h6⟩ := degree_parts G hN.sub hZ x
      omega
  exact absurd (hmin _ heven hcard) (not_le.2 hlt)

end Iso
end FiveFlowOddness
end GraphPuzzles
