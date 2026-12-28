module

public import GraphPuzzles.FiveFlowOddness.IsoSwitch

@[expose] public section

/-!
# At most one vertex off the circuits

`isoStatement`: an even subgraph with at most four odd components and the least number of
vertices of degree zero has at most one such vertex. The edges of `Fᶜ ∪ N` in no even subset of
`Fᶜ ∪ N` (`rigid F N`) contain no cycle, and their degrees are 3 at a vertex of degree zero in
`F`, 1 at another vertex missed by `N`, and 0 or 2 elsewhere.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Iso

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edges of `Fᶜ ∪ N` lying in no even subset of `Fᶜ ∪ N`. -/
noncomputable def rigid (G : LoopMultigraph V E) (F N : Finset E) : Finset E :=
  @Finset.filter E (fun e ↦ ∀ Z ⊆ Fᶜ ∪ N, G.IsEvenEdgeSet Z → e ∉ Z) (Classical.decPred _)
    (Fᶜ ∪ N)

theorem mem_rigid {G : LoopMultigraph V E} {F N : Finset E} {e : E} :
    e ∈ rigid G F N ↔ e ∈ Fᶜ ∪ N ∧ ∀ Z ⊆ Fᶜ ∪ N, G.IsEvenEdgeSet Z → e ∉ Z :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

theorem rigid_subset (G : LoopMultigraph V E) (F N : Finset E) : rigid G F N ⊆ Fᶜ ∪ N :=
  fun _ he ↦ (mem_rigid.1 he).1

theorem not_hasCycleIn_rigid (G : LoopMultigraph V E) (F N : Finset E) (X : Finset V) :
    ¬ HasCycleIn G (rigid G F N) X := by
  rintro ⟨C, ⟨e, he⟩, hsub, heven, -⟩
  exact (mem_rigid.1 (hsub he)).2 C (hsub.trans (rigid_subset G F N)) heven he

/-- Either all edges of `Fᶜ ∪ N` at `w` are rigid, or some even `Z ⊆ Fᶜ ∪ N` meets `w`. -/
theorem rigid_or (G : LoopMultigraph V E) (F N : Finset E) (w : V) :
    G.degreeIn (rigid G F N) w = G.degreeIn (Fᶜ ∪ N) w ∨
      ∃ Z ⊆ Fᶜ ∪ N, G.IsEvenEdgeSet Z ∧ 0 < G.degreeIn Z w ∧
        G.degreeIn (rigid G F N) w + G.degreeIn Z w ≤ G.degreeIn (Fᶜ ∪ N) w := by
  have hsplit := degreeIn_union G (S := rigid G F N) (T := (Fᶜ ∪ N) \ rigid G F N)
    Finset.disjoint_sdiff w
  rw [Finset.union_sdiff_of_subset (rigid_subset G F N)] at hsplit
  rcases Nat.eq_zero_or_pos (G.degreeIn ((Fᶜ ∪ N) \ rigid G F N) w) with h0 | hpos
  · left; omega
  · right
    obtain ⟨e, he, i, hi⟩ := (degreeIn_pos G).1 hpos
    have hex : ∃ Z ⊆ Fᶜ ∪ N, G.IsEvenEdgeSet Z ∧ e ∈ Z := by
      by_contra hcon
      push Not at hcon
      exact (Finset.mem_sdiff.1 he).2
        (mem_rigid.2 ⟨(Finset.mem_sdiff.1 he).1, hcon⟩)
    obtain ⟨Z, hZ, hZe, heZ⟩ := hex
    refine ⟨Z, hZ, hZe, (degreeIn_pos G).2 ⟨e, heZ, i, hi⟩, ?_⟩
    have hdis : Disjoint (rigid G F N) Z :=
      Finset.disjoint_left.2 fun f hf ↦ (mem_rigid.1 hf).2 Z hZ hZe
    rw [← degreeIn_union G hdis]
    exact degreeIn_mono G (Finset.union_subset (rigid_subset G F N) hZ) w

/-- The degrees of the rigid set. -/
theorem degreeIn_rigid (G : LoopMultigraph V E) {F N : Finset E}
    (hdeg : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F) (hN : IsFrame G F N)
    (hiso : ∀ Z ⊆ Fᶜ ∪ N, G.IsEvenEdgeSet Z → ∀ x, G.degreeIn F x = 0 → G.degreeIn Z x = 0)
    (w : V) :
    (G.degreeIn F w = 0 → G.degreeIn N w = 0 ∧ G.degreeIn (rigid G F N) w = 3) ∧
    (G.degreeIn F w ≠ 0 → G.degreeIn N w = 0 → G.degreeIn (rigid G F N) w = 1) ∧
    (G.degreeIn N w ≠ 0 → G.degreeIn (rigid G F N) w = 0 ∨ G.degreeIn (rigid G F N) w = 2) := by
  have hd : Disjoint Fᶜ N :=
    Finset.disjoint_left.2 fun e he heN ↦ (Finset.mem_compl.1 he) (hN.sub heN)
  have h1 := degreeIn_union G hd w
  have h2 := degreeIn_add_compl G F w
  have h3 := hdeg w
  have h4 := (G.isEvenEdgeSet_iff_even_degree F).1 hF w
  have h5 := hN.matching w
  have h6 := degreeIn_mono G hN.sub w
  rw [Nat.even_iff] at h4
  rcases rigid_or G F N w with h | ⟨Z, hZ, hZe, hpos, hle⟩
  · omega
  · have h7 := (G.isEvenEdgeSet_iff_even_degree Z).1 hZe w
    have h8 := hiso Z hZ hZe w
    rw [Nat.even_iff] at h7
    omega

/-- An even subgraph with at most four odd components and the least number of vertices of degree
zero has at most one such vertex. -/
theorem isoStatement (hT : TerminalStatement.{u, v}) : IsoStatement.{u, v} := by
  intro V E _ _ _ _ G F N hdeg _ hF hodd hmin hN
  have hdegs := degreeIn_rigid G hdeg hF hN fun Z hZ hZe x hx ↦
    no_even_at_isolated hT G hdeg hF hodd hmin hN hZ hZe hx
  have hterm : (terminals G N).card ≤ 4 := (hT V E G F N hdeg hF hN).1.trans hodd
  set B := rigid G F N with hB
  set W := Finset.univ.filter fun w ↦ 0 < G.degreeIn B w with hW
  by_contra hcon
  have hsubI : isolated G F ⊆ terminals G N := fun w hw ↦ by
    simp only [isolated, terminals, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ((hdegs w).1 hw).1
  have hWne : W.Nonempty := by
    obtain ⟨x, hx⟩ : (isolated G F).Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨x, ?_⟩
    simp only [isolated, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hW, ((hdegs x).1 hx).2]
  have hin : insideCard G B W = B.card := by
    unfold insideCard
    rw [Finset.filter_true_of_mem]
    intro e he
    have hmem : ∀ i, G.endAt e i ∈ W := fun i ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (degreeIn_pos G).2 ⟨e, he, i, rfl⟩⟩
    exact ⟨hmem 0, hmem 1⟩
  have hlt : B.card < W.card := by
    by_contra h
    exact not_hasCycleIn_rigid G F N W
      (Forest.pigeonStatement V E G B W hWne (by rw [hin]; omega))
  -- `deg_B + [w missed] ≥ 2 [w ∈ W] + 2 [w isolated]` at every vertex
  have hsum : ∑ w, (2 * (if w ∈ W then 1 else 0) + 2 * (if w ∈ isolated G F then 1 else 0)) ≤
      ∑ w, (G.degreeIn B w + (if w ∈ terminals G N then 1 else 0)) := by
    refine Finset.sum_le_sum fun w _ ↦ ?_
    obtain ⟨c1, c2, c3⟩ := hdegs w
    simp only [hW, isolated, terminals, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    G.sum_degreeIn] at hsum
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    at hsum
  omega

end Iso
end FiveFlowOddness
end GraphPuzzles
