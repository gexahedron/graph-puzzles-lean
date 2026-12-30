module

public import GraphPuzzles.NineHalves.S2Statements
public import GraphPuzzles.NineHalves.S2NumBasic
public import GraphPuzzles.NineHalves.S2JaeMain
public import GraphPuzzles.NineHalves.S13CutBasic
public import GraphPuzzles.FrankPermutation.SecondMain
public import GraphPuzzles.Matching.MatchingIso

@[expose] public section

/-! # Cyclic edge connectivity and the minimal counterexample hypotheses -/

namespace GraphPuzzles
namespace NineHalves
namespace S2Bas

open LoopMultigraph SixFlow FiveFlowOddness RemovableCircuits

universe u v u' v'

section General

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- The degrees of an even edge set are even. -/
theorem even_degreeIn {G : LoopMultigraph V E} {C : Finset E} (hC : G.IsEvenEdgeSet C) (w : V) :
    Even (G.degreeIn C w) := by
  rw [← ZMod.natCast_eq_zero_iff_even, FrankPermutation.Second.degreeIn_eq_sum]
  have h := hC w
  simp only [edgeIncidence_eq_ite] at h
  push_cast
  exact h

omit [DecidableEq E] in
/-- An even edge set has at most as many vertices as edges. -/
theorem card_support_le {G : LoopMultigraph V E} {C : Finset E} (hC : G.IsEvenEdgeSet C) :
    (G.edgeSupport C).card ≤ C.card := by
  have h1 : ∑ w ∈ G.edgeSupport C, 2 ≤ ∑ w ∈ G.edgeSupport C, G.degreeIn C w := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    obtain ⟨-, e, he, i, hi⟩ := Finset.mem_filter.1 hw
    have h2 : 0 < G.degreeIn C w := Finset.card_pos.2
      ⟨(e, i), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩, hi⟩⟩
    obtain ⟨k, hk⟩ := even_degreeIn hC w
    omega
  have h2 : ∑ w ∈ G.edgeSupport C, G.degreeIn C w ≤ ∑ _e ∈ C, 2 := by
    rw [FrankPermutation.Second.sum_degreeIn]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    split_ifs <;> omega
  simp only [Finset.sum_const, smul_eq_mul] at h1 h2
  omega

/-- The girth in v1 Lemma 2.2: the vertex set of a circuit of length `k ≤ 4` would be a shore of a
cyclic cut with at most `k` edges. -/
theorem girthAtLeast_five {G : LoopMultigraph V E} (hdeg : ∀ w, G.degree w = 3)
    (hV : 7 ≤ Fintype.card V) (hcyc : NoCyclicCutBelow G 5) : GirthAtLeast G 5 := by
  intro C hne hC
  by_contra hlt
  set X := G.edgeSupport C with hX
  have hin : ∀ e ∈ C, Inside G X e := fun e he ↦
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, e, he, 0, rfl⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, e, he, 1, rfl⟩⟩
  have h1 : X.card ≤ C.card := card_support_le hC
  have h2 : C.card ≤ insideCard G Finset.univ X :=
    Finset.card_le_card fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hin e he⟩
  have h3 := Forest.cutCountStatement V E G hdeg X
  have h4 : Xᶜ.card = Fintype.card V - X.card := Finset.card_compl X
  have h5 : HasCycle G Xᶜ := by
    by_contra h
    have h6 := Forest.forestStatement V E G hdeg Xᶜ (Finset.card_pos.1 (by omega)) h
    rw [Shore.cutCard_compl] at h6
    omega
  have := hcyc X ⟨⟨C, hne, Finset.subset_univ _, hC, hin⟩, h5⟩
  omega

end General

/-- A 3-edge-colouring is carried along an isomorphism. -/
theorem isColourable_of_iso {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'} {E₂ : Type v'}
    [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    {G : LoopMultigraph V₁ E₁} {H : LoopMultigraph V₂ E₂}
    (f : EndpointIso G H) (h : Frank.IsColourable H) : Frank.IsColourable G := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e ↦ c (f.edgeEquiv e), fun e e' hne i j hij ↦ ?_⟩
  refine hc _ _ (f.edgeEquiv.injective.ne hne) (f.endEquiv e i) (f.endEquiv e' j) ?_
  rw [← f.map_endAt, ← f.map_endAt, hij]

variable {n : ℕ} [NeZero n]

/-- Two consecutive labels of the rim `A` are not adjacent on `B`. -/
theorem not_adj_true (F : Frame n) (h : NoCommonAdjacency (S2Num.perm F)) (u : Fin n) :
    ¬ F.Adj true u (F.succ false u) := by
  have h1 := h (F.pos false u)
  have h2 : S2Num.perm F (finRotate n (F.pos false u)) = F.pos true (F.succ false u) := by
    rw [finRotate_apply]; rfl
  have h3 : S2Num.perm F (F.pos false u) = F.pos true u := by simp [S2Num.perm]
  rw [h2, h3, finRotate_apply, finRotate_apply] at h1
  rintro (h4 | h4)
  · exact h1.1 (by rw [← h4, S2Dist.pos_succ])
  · exact h1.2 (by rw [← S2Dist.pos_succ, h4])

/-- **v1 Lemma 2.2** (`pre:basic`). -/
theorem preBasicStatement : PreBasicStatement := by
  intro n _ F hcyc
  have hc : NoCyclicCutBelow (permGraph (S2Num.perm F)) 5 :=
    S2Num.noCyclicCutBelow_of_iso (S2Num.permIso F) hcyc
  have h5 : 5 ≤ n := by
    obtain ⟨X, hX, h⟩ := S13Cut.rims_cut (π := S2Num.perm F) (NeZero.pos n)
    have := hc X hX
    omega
  obtain ⟨-, hN, hP, hE⟩ := S13Cut.fcBasicStatement n (S2Num.perm F) (by omega) hc
  refine ⟨h5, girthAtLeast_five (S2Num.degree_graph F) ?_ hcyc, ?_, fun h ↦ ?_, fun h ↦
    isColourable_of_iso (S2Num.permIso F) (hE h)⟩
  · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  · rintro u v ⟨rfl | rfl, h⟩
    · exact not_adj_true F hN _ h
    · exact not_adj_true F hN _ h.symm
  · obtain ⟨f⟩ := hP h
    exact ⟨(S2Num.permIso F).trans f⟩

/-- At the target 9/2, every signing of a counterexample has an obstruction. -/
theorem preCounterStatement : PreCounterStatement := by
  intro n _ F hF s hs h
  exact hF.none ⟨s, hs, h⟩

end S2Bas
end NineHalves
end GraphPuzzles
