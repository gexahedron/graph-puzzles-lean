module

public import GraphPuzzles.FrankNonStrong.StatementsPre
public import GraphPuzzles.FrankPermutation.FOrientMain
public import GraphPuzzles.FrankPermutation.FFlowMain
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.ShoreFlowMain

@[expose] public section

/-!
# Section 2: small cuts, strong orientations, weights

`cuts`, `strong`, `weight`, `unit`, `zero`: Lemmas 2.4(ii), 2.5, 2.6, 2.7 and 2.8.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem cutCard_compl (G : LoopMultigraph V E) (S : Finset V) : cutCard G Sᶜ = cutCard G S :=
  congrArg Finset.card (ShoreFlow.ports_compl (G := G) (X := S))

/-- A nonempty proper set of a cyclically 4-edge-connected cubic graph has a cut of at least three
edges, with equality only for a single vertex or its complement. -/
theorem small_cut {G : LoopMultigraph V E} (h3 : ∀ v, G.degree v = 3)
    (hc : NoCyclicCutBelow G 4) {S : Finset V} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    3 ≤ cutCard G S ∧ (cutCard G S = 3 → S.card = 1 ∨ Sᶜ.card = 1) := by
  have hSc : Sᶜ.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.compl_eq_empty_iff]
    exact hS'
  have h1 := hS.card_pos
  have h2 := hSc.card_pos
  by_cases hA : HasCycle G S
  · by_cases hB : HasCycle G Sᶜ
    · have := hc S ⟨hA, hB⟩
      omega
    · have := Forest.forestStatement V E G h3 Sᶜ hSc hB
      rw [cutCard_compl] at this
      omega
  · have := Forest.forestStatement V E G h3 S hS hA
    omega

/-- A 2-colouring constant along all edges but `e` is constant in a 3-edge-connected graph. -/
theorem const_of_threeConnected {G : LoopMultigraph V E} (h : IsThreeEdgeConnected G) (e : E)
    (c : V → Bool) (hc : ∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1)) (a b : V) :
    c a = c b := by
  by_contra hab
  have h1 := h (Finset.univ.filter fun v ↦ c v = c a) ⟨a, by simp⟩
    ⟨b, by simpa using fun h ↦ hab h.symm⟩
  have h2 : cutCard G (Finset.univ.filter fun v ↦ c v = c a) ≤ 1 := by
    refine Finset.card_le_one.2 fun f hf g hg ↦ ?_
    have key : ∀ f, Crosses G (Finset.univ.filter fun v ↦ c v = c a) f → f = e := by
      intro f hf
      by_contra hne
      have := hc f hne
      simp only [Crosses, Finset.mem_filter, Finset.mem_univ, true_and, this] at hf
      tauto
    rw [key f (Finset.mem_filter.1 hf).2, key g (Finset.mem_filter.1 hg).2]
  omega

theorem threeConnected {G : LoopMultigraph V E} (hG : IsSnark G) : IsThreeEdgeConnected G := by
  rintro X hX ⟨v, hv⟩
  exact (small_cut hG.cubic hG.cyclic hX fun h ↦ hv (h ▸ Finset.mem_univ v)).1

theorem cuts : CutsStatement.{u, v} := by
  intro V E _ _ _ _ G hG
  exact ⟨fun S h1 h2 ↦ small_cut hG.cubic hG.cyclic h1 h2, threeConnected hG,
    const_of_threeConnected (threeConnected hG)⟩

omit [DecidableEq E] in
/-- Lemma 2.5(i) for the spanning subgraph of the edges with nonzero value. -/
theorem reaches_of_circulation (G : LoopMultigraph V E) (h : E → ℤ)
    (hc : ∀ c : V → Bool, (∀ f, h f ≠ 0 → c (G.endAt f 0) = c (G.endAt f 1)) → ∀ a b, c a = c b)
    (hd : ∀ v, divergence G h v = 0) :
    ∀ a b, Reaches G (orientationOf h) {e | h e = 0} a b := by
  rw [FOrient.reaches_iff_exit]
  intro X ⟨a, ha⟩ hX
  obtain ⟨b, hb⟩ : ∃ b, b ∉ X := by
    by_contra hcon
    push Not at hcon
    exact hX (Finset.eq_univ_iff_forall.2 hcon)
  by_contra hno
  push Not at hno
  have hsub := FFlow.outWeight_sub G h X
  rw [Finset.sum_eq_zero fun v _ ↦ hd v] at hsub
  have h0 : outWeight G h X = 0 := by
    rw [FFlow.outWeight_eq]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with hex
    · by_contra hne
      exact hno e (fun h0 : h e = 0 ↦ hne (by rw [h0, abs_zero])) hex
    · rfl
  have h1 : outWeight G h Xᶜ = 0 := by omega
  rw [FFlow.outWeight_eq, Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ by
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl)] at h1
  have := hc (fun v ↦ decide (v ∈ X)) (fun f hf ↦ ?_) a b
  · simp [ha, hb] at this
  · rw [decide_eq_decide]
    by_contra hne
    have hcr : Crosses G X f := by unfold Crosses; tauto
    rcases (FFlow.crosses_iff G h X f).1 hcr with h2 | h2
    · exact hno f hf h2
    · have h3 := h1 f (Finset.mem_univ _)
      simp only [Finset.mem_compl, h2, not_false_eq_true, not_true_eq_false, and_self,
        ↓reduceIte, abs_eq_zero] at h3
      exact hf h3

theorem strong : StrongStatement.{u, v} := by
  intro V E _ _ _ _ G h
  refine ⟨fun hc h0 hd ↦ ?_, reaches_of_circulation G h, fun hG h0 hS ↦ ?_⟩
  · have := reaches_of_circulation G h (fun c hc' ↦ hc c fun e ↦ hc' e (h0 e)) hd
    rwa [show {e | h e = 0} = (∅ : Set E) from Set.eq_empty_iff_forall_notMem.2 h0] at this
  · exact (FFlow.flowStatement FOrient.strongExitStatement V E G h (threeConnected hG) h0).1 hS

theorem weight : WeightStatement.{u, v} := by
  intro V E _ _ _ _ G h h0 e S he
  have hex : ∀ f, Crosses G S f → f ≠ e → IsExit G (orientationOf h) Sᶜ f := by
    intro f hf hne
    rcases (FFlow.crosses_iff G h S f).1 hf with h1 | h1
    · exact absurd (he.2 f h1) hne
    · exact ⟨Finset.mem_compl.2 h1.1, fun h2 ↦ Finset.mem_compl.1 h2 h1.2⟩
  have hw := ((FFlow.outWeightStatement V E G h S).2.2.2 h0 e he).2
  refine ⟨hex, hw, ?_⟩
  have hle : (((Finset.univ.filter (Crosses G S)).erase e).card : ℤ) ≤ outWeight G h Sᶜ := by
    rw [FFlow.outWeight_eq, ← Finset.sum_filter, Finset.card_eq_sum_ones]
    push_cast
    refine le_trans (Finset.sum_le_sum fun f _ ↦ Int.one_le_abs (h0 f)) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf ↦ ?_) fun f _ _ ↦ abs_nonneg _
    rw [Finset.mem_erase, Finset.mem_filter] at hf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hex f hf.2.2 hf.1⟩
  have hc : cutCard G S ≤ ((Finset.univ.filter (Crosses G S)).erase e).card + 1 :=
    Nat.sub_le_iff_le_add.1 Finset.pred_card_le_card_erase
  rw [hw] at hle
  omega

theorem unit : UnitStatement.{u, v} := by
  intro V E _ _ _ _ G k _ _ hk h h0 hs e hl hdiv
  by_contra hnd
  rw [(FOrient.deletableStatement V E G _ hs e).1, not_not] at hnd
  obtain ⟨S, hS⟩ := hnd
  have h1 := hk S (FOrient.cyclicExitStatement V E G _ hs e S hl hS)
  have h2 := (weight V E G h h0 e S hS).2.2
  have h3 := hdiv S hS.1.1 hS.1.2
  omega

theorem zero : ZeroStatement.{u, v} := FFlow.unitLocalStatement

end Pre
end FrankNonStrong
end GraphPuzzles
