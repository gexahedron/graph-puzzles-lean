module

public import GraphPuzzles.EvenCycles.AlgoCDC8

@[expose] public section

/-!
# Lemma 7.2, step (i), the mathematics: Kaiser's exchange with the swap exhibited

* `exists_improving_swap`: cdc_lean's proof of `hasKaiserImprovementStep_of_condition`
  (Kaiser's local exchange), restated so that the improving colouring is visibly a swap
  `swapColor χ e e'` of two edge objects. The proof is cdc_lean's, verbatim, except for the
  statement and the final witness. This is what makes a search over the `O(m²)` swaps a
  correct algorithm.
* `level_lt_card`: finite Kaiser levels are smaller than the number of vertices (every proper
  refinement adds a class); cdc_lean proves stabilization without a bound.
* `isSpanningTree_of_no_cyclic`: a connected edge set without cyclic edges is a spanning tree.
* `projected_trees`: the argument of cdc_lean's `exists_three_spanningTrees_omitting_each_edge`
  for a given packing of the doubled graph.
-/

namespace GraphPuzzles.EvenCycles.Algo

open CDCLean CDCLean.FiniteGraph

section Kaiser

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : FiniteGraph V E)

/-- **Kaiser's improvement step, with the swap exhibited.** The proof is cdc_lean's proof of
`hasKaiserImprovementStep_of_condition`; only the statement and the last witness differ. -/
theorem exists_improving_swap [Nonempty V] {k : ℕ}
    (hcond : G.SatisfiesTreePackingCondition (k + 1)) (χ : E → Fin (k + 1))
    (hprefix : G.PrefixTrees χ) (hdisc : ¬ G.Connects (residualClass χ)) :
    ∃ e e' : E, G.PrefixTrees (swapColor χ e e') ∧
      (G.residualComponents (swapColor χ e e') < G.residualComponents χ ∨
        G.residualComponents (swapColor χ e e') = G.residualComponents χ ∧
          G.minSuperfluousLevel (swapColor χ e e') < G.minSuperfluousLevel χ) := by
  classical
  have hsup : G.HasSuperfluousEdge χ :=
    G.hasSuperfluousEdge_of_condition_of_disconnected hprefix hdisc hcond
  let m := G.minSuperfluousLevel χ
  obtain ⟨e, hsuper⟩ := G.minSuperfluousLevel_spec hsup
  have hmin : ∀ f n, G.IsSuperfluousAt χ f n → m ≤ n := by
    intro f n hfn
    exact G.minSuperfluousLevel_le ⟨f, hfn⟩
  obtain ⟨i, e', j, p, he'T, he'path, hjm, hj, hpath⟩ :=
    G.exists_min_level_tree_edge_on_path_anchored_of_superfluous hprefix hsuper
  let χ' := swapColor χ e e'
  have hprefix' : G.PrefixTrees χ' :=
    G.prefixTrees_swap_of_path_edge hprefix hsuper.1.1 he'T p he'path
  refine ⟨e, e', hprefix', ?_⟩
  by_cases hj0 : j = 0
  · left
    subst j
    exact G.residualComponents_swap_lt_of_cyclic_of_not_reachable
      hsuper.1.1 he'T hsuper.1
      (G.not_reachable_residual_of_level_zero hprefix hdisc hj)
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    have he'Reach :
        G.ReachableIn (residualClass χ)
          (G.endAt e' 0) (G.endAt e' 1) :=
      G.reachable_residual_of_positive_level hprefix hdisc hjpos hj
    have hcomp :
        G.residualComponents χ' = G.residualComponents χ :=
      G.residualComponents_swap_eq_of_cyclic_of_reachable
        hsuper.1.1 he'T hsuper.1 he'Reach
    have he'Cyc :
        G.IsCyclicEdge (residualClass χ') e' :=
      G.cyclicEdge_swap_of_cyclic_of_reachable
        hsuper.1.1 he'T hsuper.1 he'Reach
    have hEq : ∀ t : ℕ, t ≤ j →
        G.kaiserPartition χ' t = G.kaiserPartition χ t :=
      G.kaiserPartition_eq_upto_of_min_exchange
        hprefix hsuper hmin he'T he'path hjm hj hpath
    right
    refine ⟨hcomp, ?_⟩
    obtain ⟨c, hc⟩ :=
      G.exists_firstDisconnectedColor_of_finiteLevel hj
    let P := G.kaiserPartition χ j
    have hcNeTree : c ≠ i.castSucc := by
      intro hci
      apply hj.2
      change (G.refineOnce χ P).r (G.endAt e' 0) (G.endAt e' 1)
      rw [refineOnce, hc, hci]
      refine ⟨hj.1, ?_⟩
      apply SimpleGraph.Adj.reachable
      rw [G.supportGraph_adj_iff
        (G.insideEdges (colorClass χ i.castSucc) P (G.endAt e' 0))
        (G.endAt e' 0) (G.endAt e' 1)]
      exact ⟨G.loopless e', e',
        (mem_insideEdges (G := G)).mpr
          ⟨he'T, P.refl _, P.symm hj.1⟩,
        Or.inl ⟨rfl, rfl⟩⟩
    by_cases hcLast : c = Fin.last k
    · subst c
      have he'ReachErase :
          G.ReachableIn ((residualClass χ).erase e)
            (G.endAt e' 0) (G.endAt e' 1) :=
        G.reachableIn_erase_of_cyclic hsuper.1 he'Reach
      have hnotRoute :
          ¬ G.ReachableIn
            (G.insideEdges ((residualClass χ).erase e) P (G.endAt e' 0))
            (G.endAt e' 0) (G.endAt e' 1) := by
        intro hroute
        apply hj.2
        change (G.refineOnce χ P).r (G.endAt e' 0) (G.endAt e' 1)
        rw [refineOnce, hc]
        refine ⟨hj.1, ?_⟩
        apply G.reachableIn_mono _ hroute
        intro f hf
        have hf' := (mem_insideEdges (G := G)).mp hf
        apply (mem_insideEdges (G := G)).mpr
        exact ⟨Finset.mem_of_mem_erase hf'.1, hf'.2.1, hf'.2.2⟩
      apply he'ReachErase.elim_path
      intro q
      obtain ⟨f, hf, hfpath, hfCross⟩ :=
        G.exists_crossing_tree_edge_of_not_internal_reachable q hnotRoute
      obtain ⟨n, hn⟩ :=
        G.exists_finiteLevel_of_not_rel (χ := χ) (n := j) hfCross
      have hnj : n < j := by
        by_contra hnot
        have hjn : j ≤ n := Nat.le_of_not_gt hnot
        apply hfCross
        exact G.kaiserPartition_refines_of_le χ hjn hn.1
      have hn' : G.HasFiniteLevel χ' f n :=
        G.finiteLevel_of_partitions_eq_upto hEq hnj hn
      have hee' : e ≠ e' := by
        intro h
        subst e'
        have hlast : χ e = Fin.last k := mem_colorClass.mp hsuper.1.1
        have htree : χ e = i.castSucc := mem_colorClass.mp he'T
        exact (Fin.castSucc_ne_last i).symm (hlast.symm.trans htree)
      have hresClass :
          residualClass χ' = (residualClass χ).erase e ∪ {e'} :=
        residualClass_swap_of_residual_of_tree hsuper.1.1 he'T
      have he'NotRes : e' ∉ residualClass χ := by
        intro he'R
        exact (Finset.disjoint_left.mp
          (colorClass_disjoint χ (Fin.castSucc_ne_last i)) he'T he'R).elim
      have herase :
          (residualClass χ').erase e' = (residualClass χ).erase e := by
        rw [hresClass]
        ext g
        simp [hee'.symm, he'NotRes]
      have hq' :
          ∃ q' : (G.supportGraph ((residualClass χ').erase e')).Path
              (G.endAt e' 0) (G.endAt e' 1),
            G.symEdge f ∈ q'.1.edges := by
        rw [herase]
        exact ⟨q, hfpath⟩
      obtain ⟨q', hfpath'⟩ := hq'
      have hf' : f ∈ (residualClass χ').erase e' := by
        rw [herase]
        exact hf
      have hfCyc :
          G.IsCyclicEdge (residualClass χ') f :=
        G.cyclicEdge_of_mem_path_of_cyclic_edge he'Cyc q' hf' hfpath'
      have hnewSuper : G.IsSuperfluousAt χ' f n := ⟨hfCyc, hn'⟩
      have hle : G.minSuperfluousLevel χ' ≤ n :=
        G.minSuperfluousLevel_le ⟨f, hnewSuper⟩
      exact lt_of_le_of_lt hle (lt_trans hnj hjm)
    · have htreeClass :
          colorClass χ' i.castSucc =
            (colorClass χ i.castSucc).erase e' ∪ {e} := by
        have hχe : χ e = Fin.last k := mem_colorClass.mp hsuper.1.1
        have hχe' : χ e' = i.castSucc := mem_colorClass.mp he'T
        have hcol : χ e ≠ χ e' := by
          rw [hχe, hχe']
          exact (Fin.castSucc_ne_last i).symm
        have hee' : e ≠ e' := by
          intro h
          subst e'
          exact hcol rfl
        simpa [χ', hχe, hχe'] using colorClass_swap_right χ hee' hcol
      have hRefine : ∀ d : Fin (k + 1), d ≤ c →
          G.refineSetoid P (colorClass χ' d) =
            G.refineSetoid P (colorClass χ d) := by
        intro d hdc
        by_cases hdi : d = i.castSucc
        · subst d
          rw [htreeClass]
          have heRel :
              P.r (G.endAt e 0) (G.endAt e 1) :=
            G.kaiserPartition_refines_of_le χ (Nat.le_of_lt hjm)
              hsuper.2.1
          exact G.refineSetoid_exchange_eq_of_path_internal
            (hprefix i) he'T p he'path heRel hpath
        · by_cases hdlast : d = Fin.last k
          · subst d
            exfalso
            apply hcLast
            exact le_antisymm (Fin.le_last c) hdc
          · have hχe : χ e = Fin.last k := mem_colorClass.mp hsuper.1.1
            have hχe' : χ e' = i.castSucc := mem_colorClass.mp he'T
            have hcol : χ e ≠ χ e' := by
              rw [hχe, hχe']
              exact (Fin.castSucc_ne_last i).symm
            have hee' : e ≠ e' := by
              intro h
              subst e'
              exact hcol rfl
            have hdNeE : d ≠ χ e := by simpa [hχe] using hdlast
            have hdNeE' : d ≠ χ e' := by simpa [hχe'] using hdi
            rw [colorClass_swap_other χ hee' hdNeE hdNeE']
      have hbad : ¬ G.InternallyConnected (colorClass χ c) P :=
        G.firstDisconnectedColor_spec hc
      have hbad' : ¬ G.InternallyConnected (colorClass χ' c) P := by
        intro h
        apply hbad
        exact (G.internallyConnected_iff_of_refineSetoid_eq
          (hRefine c le_rfl)).mp h
      have hbefore' : ∀ d : Fin (k + 1), d < c →
          G.InternallyConnected (colorClass χ' d) P := by
        intro d hdc
        exact (G.internallyConnected_iff_of_refineSetoid_eq
          (hRefine d (le_of_lt hdc))).mpr
          (G.firstDisconnectedColor_internal_of_lt hc hdc)
      have hc' : G.firstDisconnectedColor χ' P = some c :=
        G.firstDisconnectedColor_eq_some_of_spec hbad' hbefore'
      have hnext :
          G.kaiserPartition χ' (j + 1) =
            G.kaiserPartition χ (j + 1) := by
        change G.refineOnce χ' (G.kaiserPartition χ' j) =
          G.refineOnce χ (G.kaiserPartition χ j)
        rw [hEq j le_rfl]
        change G.refineOnce χ' P = G.refineOnce χ P
        unfold refineOnce
        rw [hc', hc]
        exact hRefine c le_rfl
      have hj' : G.HasFiniteLevel χ' e' j := by
        constructor
        · rw [hEq j le_rfl]
          exact hj.1
        · rw [hnext]
          exact hj.2
      have hle : G.minSuperfluousLevel χ' ≤ j :=
        G.minSuperfluousLevel_le ⟨e', he'Cyc, hj'⟩
      exact lt_of_le_of_lt hle hjm

omit [DecidableEq V] [DecidableEq E] in
/-- A proper refinement has more classes. -/
theorem card_quotient_lt {P Q : Setoid V} (hle : ∀ u v, Q.r u v → P.r u v)
    (hne : ∃ u v, P.r u v ∧ ¬ Q.r u v) : Nat.card (Quotient P) < Nat.card (Quotient Q) := by
  classical
  obtain ⟨u, v, huv, hnuv⟩ := hne
  let f : Quotient Q → Quotient P := Quotient.map id (fun a b h => hle a b h)
  have hsurj : Function.Surjective f := by
    intro x
    induction x using Quotient.inductionOn with
    | h a => exact ⟨Quotient.mk Q a, rfl⟩
  have hninj : ¬ Function.Injective f := by
    intro hinj
    apply hnuv
    have : f (Quotient.mk Q u) = f (Quotient.mk Q v) := Quotient.sound huv
    exact Quotient.exact (hinj this)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective f hsurj hninj

omit [DecidableEq V] [DecidableEq E] in
/-- A nonstable Kaiser step is a proper refinement. -/
theorem kaiser_step_proper {k : ℕ} (χ : E → Fin k) (s : ℕ)
    (hs : G.firstDisconnectedColor χ (G.kaiserPartition χ s) ≠ none) :
    Nat.card (Quotient (G.kaiserPartition χ s)) <
      Nat.card (Quotient (G.kaiserPartition χ (s + 1))) := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hs
  apply card_quotient_lt
  · intro u v h; exact G.kaiserPartition_succ_refines χ s h
  · have hbad := G.firstDisconnectedColor_spec hi
    unfold InternallyConnected at hbad
    push Not at hbad
    obtain ⟨u, v, huv, hnr⟩ := hbad
    refine ⟨u, v, huv, ?_⟩
    change ¬ (G.refineOnce χ (G.kaiserPartition χ s)).r u v
    unfold refineOnce
    rw [hi]
    exact fun h => hnr h.2

omit [DecidableEq V] [DecidableEq E] in
/-- **Kaiser levels are bounded**: a finite level `t` satisfies `t + 2 ≤ |V|`. -/
theorem level_bound {k : ℕ} (χ : E → Fin k) (e : E) (t : ℕ) (h : G.HasFiniteLevel χ e t) :
    t + 2 ≤ Fintype.card V := by
  classical
  have hns : ∀ s ≤ t, G.firstDisconnectedColor χ (G.kaiserPartition χ s) ≠ none := by
    intro s hs hnone
    have h1 := G.kaiserPartition_stable_after hnone (t - s)
    have h2 := G.kaiserPartition_stable_after hnone (t + 1 - s)
    rw [show s + (t - s) = t by omega] at h1
    rw [show s + (t + 1 - s) = t + 1 by omega] at h2
    apply h.2
    rw [h2, ← h1]
    exact h.1
  have hcard : ∀ s ≤ t + 1, s + 1 ≤ Nat.card (Quotient (G.kaiserPartition χ s)) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact Nat.one_le_iff_ne_zero.mpr
        (Nat.card_ne_zero.mpr ⟨⟨Quotient.mk _ (G.endAt e 0)⟩, inferInstance⟩)
    | succ s ih =>
      intro hs
      have := kaiser_step_proper G χ s (hns s (by omega))
      have := ih (by omega)
      omega
  have hle : Nat.card (Quotient (G.kaiserPartition χ (t + 1))) ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective
  have := hcard (t + 1) le_rfl
  omega

/-- **A connected edge set without cyclic edges is a spanning tree.** -/
theorem isSpanningTree_of_no_cyclic [Nonempty V] (R : Finset E) (hR : G.Connects R)
    (hno : ∀ e ∈ R, ¬ G.IsCyclicEdge R e) : G.IsSpanningTree R := by
  obtain ⟨T, hTR, hT⟩ := G.exists_isSpanningTree_subset_of_connects R hR
  have h1 := G.card_add_components_le_of_no_cyclic R hno
  have h2 : 1 ≤ Nat.card (G.supportGraph R).ConnectedComponent :=
    Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr
      ⟨⟨(G.supportGraph R).connectedComponentMk (Classical.arbitrary V)⟩, inferInstance⟩)
  have h3 := Finset.card_le_card hTR
  have h4 := hT.2
  exact ⟨hR, by omega⟩

end Kaiser

section Projection

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (H : FiniteGraph V E)

/-- The argument of cdc_lean's `exists_three_spanningTrees_omitting_each_edge`, for a given
packing `U` of three spanning trees of the doubled graph. -/
theorem projected_trees [Nonempty V] (U : Fin 3 → Finset (E × Fin 2))
    (hUtree : ∀ i, (H.doubleGraph).IsSpanningTree (U i))
    (hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    (∀ i, H.IsSpanningTree ((U i).image Prod.fst)) ∧
      ∀ e : E, ∃ i : Fin 3, e ∉ (U i).image Prod.fst := by
  classical
  let T : Fin 3 → Finset E := fun i => (U i).image Prod.fst
  have hTtree : ∀ i, H.IsSpanningTree (T i) := by
    intro i
    have hconn : H.Connects (T i) := by
      refine { preconnected := ?_ }
      intro u v
      apply FiniteGraph.reachable_of_adj_reachable
        (H := (H.doubleGraph).supportGraph (U i))
        (K := H.supportGraph (T i))
      · intro x y hxy
        rw [(H.doubleGraph).supportGraph_adj_iff (U i) x y] at hxy
        apply SimpleGraph.Adj.reachable
        rw [H.supportGraph_adj_iff (T i) x y]
        rcases hxy with ⟨hxy, e, heU, hends⟩
        refine ⟨hxy, e.1, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨e, heU, rfl⟩
        · simpa [doubleGraph] using hends
      · exact (hUtree i).1.preconnected u v
    have hinj : Set.InjOn Prod.fst (U i : Set (E × Fin 2)) := by
      intro a ha b hb hab
      apply (H.doubleGraph).symEdge_injOn_of_spanningTree (hUtree i) ha hb
      simp [symEdge, doubleGraph, hab]
    have hcard : (T i).card = (U i).card := by
      exact Finset.card_image_of_injOn hinj
    exact ⟨hconn, by rw [hcard]; exact (hUtree i).2⟩
  refine ⟨hTtree, ?_⟩
  intro e
  by_contra hall
  push Not at hall
  choose x hxU hxe using fun i => Finset.mem_image.mp (hall i)
  let j : Fin 3 → Fin 2 := fun i => (x i).2
  have hjinj : Function.Injective j := by
    intro i k hj
    have hx : x i = x k := by
      apply Prod.ext
      · exact (hxe i).trans (hxe k).symm
      · exact hj
    by_contra hik
    exact (Finset.disjoint_left.mp (hUdisj i k hik)
      (hxU i) (hx ▸ hxU k)).elim
  have hle := Fintype.card_le_of_injective j hjinj
  norm_num at hle

end Projection


end GraphPuzzles.EvenCycles.Algo
