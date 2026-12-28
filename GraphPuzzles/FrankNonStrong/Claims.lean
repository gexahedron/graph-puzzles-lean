module

public import GraphPuzzles.FrankNonStrong.Main

@[expose] public section

/-!
# Frank number of non-strong snarks: the results of the paper

*Graph Puzzles IV.10-preview: Frank number of non-strong snarks*. The definitions are in
`Defs.lean`, the steps of the proof in the files `Statements*.lean`, and the proof is assembled in
`Main.lean`. The results are restated here, in the namespace
`GraphPuzzles.FrankNonStrong.Claims`.

A snark is `IsSnark G`: connected, simple, cubic, of girth at least five, cyclically
4-edge-connected, without a 3-edge-colouring. An edge is critical (`IsCriticalEdge`) if the graph
without its two ends is 3-edge-colourable, and a snark is non-strong (`IsNonStrong`) if it has a
critical edge. `FrankNumberEq G 2` says that two strong orientations cover the edges by their
deletable edges and no single strong orientation does. The Petersen graph is excluded by
`¬ Nonempty (EndpointIso G petersen)`.

Two inputs occur as hypotheses:

* `census : GMRCensus`, the census of Goedgebeur, Máčajová and Renders: every snark on at most 36
  vertices other than the Petersen graph has Frank number two;
* `interval : IntervalSpec.check = true`, the closed computation of Lemma 5.12.

The results:

* Theorem 1.2 — `Claims.theorem_1_2`, and with Jaeger's definition of a strong snark —
  `Claims.theorem_1_2_jaeger` (both inputs);
* Corollary 1.3 — `Claims.corollary_1_3_i`, `Claims.corollary_1_3_ii`, `Claims.corollary_1_3_iii`
  (both inputs);
* Theorem 3.5 — `Claims.theorem_3_5` (no input);
* Theorem 4.1 — `Claims.theorem_4_1` (no input);
* Theorem 5.1 — `Claims.theorem_5_1` (both inputs);
* Theorem 6.1 — `Claims.theorem_6_1` (no input);
* Lemma 7.1 — `Claims.lemma_7_1` (no input);
* Nedela and Škoviera, Proposition 4.2, for snarks — `Claims.nedela_skoviera_4_2`, and the
  equivalence of the two definitions of a strong snark — `Claims.nonStrong_iff_not_jaegerStrong`
  (no input).
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Claims

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.2.** Every non-strong snark other than the Petersen graph has Frank number two.

[R11] "Frank number two" is `FrankNumberEq G 2`: two strong orientations such that every edge is
      deletable in at least one of them, and no such family of one or zero orientations. The paper
      defines the Frank number for 3-edge-connected graphs; every snark is 3-edge-connected
      (`CutsStatement`), so no hypothesis is missing.
[R12] "Other than the Petersen graph" means not isomorphic to it. -/
theorem theorem_1_2 (census : GMRCensus) (interval : IntervalSpec.check = true)
    (G : LoopMultigraph V E) (hG : IsSnark G) (hns : IsNonStrong G)
    (hP : ¬ Nonempty (EndpointIso G petersen)) : FrankNumberEq G 2 :=
  main census interval V E G hG hns hP

/-- **Theorem 1.2 with Jaeger's definition.** A snark other than the Petersen graph that is not
strong in the sense of Jaeger (some graph `G ∼ e` is 3-edge-colourable) has Frank number two. -/
theorem theorem_1_2_jaeger (census : GMRCensus) (interval : IntervalSpec.check = true)
    (G : LoopMultigraph V E) (hG : IsSnark G) (hns : ¬ IsJaegerStrong G)
    (hP : ¬ Nonempty (EndpointIso G petersen)) : FrankNumberEq G 2 :=
  main census interval V E G hG ((jaeger V E G hG).2 hns) hP

/-- **Corollary 1.3 (i).** A critical or bicritical snark other than the Petersen graph has Frank
number two. -/
theorem corollary_1_3_i (census : GMRCensus) (interval : IntervalSpec.check = true)
    (G : LoopMultigraph V E) (hG : IsSnark G) (hP : ¬ Nonempty (EndpointIso G petersen))
    (h : IsCritical G ∨ IsBicriticalSnark G) : FrankNumberEq G 2 :=
  (corollary census interval V E G hG hP).1 h

/-- **Corollary 1.3 (ii).** A snark other than the Petersen graph that is hypohamiltonian, or in
which some circuit contains all vertices but one, has Frank number two. -/
theorem corollary_1_3_ii (census : GMRCensus) (interval : IntervalSpec.check = true)
    (G : LoopMultigraph V E) (hG : IsSnark G) (hP : ¬ Nonempty (EndpointIso G petersen))
    (h : IsHypohamiltonian G ∨ HasNearHamiltonCircuit G) : FrankNumberEq G 2 :=
  (corollary census interval V E G hG hP).2.1 h

/-- **Corollary 1.3 (iii).** A snark other than the Petersen graph with a 2-factor that consists
of two circuits has Frank number two. -/
theorem corollary_1_3_iii (census : GMRCensus) (interval : IntervalSpec.check = true)
    (G : LoopMultigraph V E) (hG : IsSnark G) (hP : ¬ Nonempty (EndpointIso G petersen))
    (h : HasTwoCircuitFactor G) : FrankNumberEq G 2 :=
  (corollary census interval V E G hG hP).2.2 h

/-- **Theorem 3.5.** If a critical edge `e` and a non-critical edge `f` of a snark have a common
end, then the snark has a Frank pair. -/
theorem theorem_3_5 (G : LoopMultigraph V E) (hG : IsSnark G) (e f : E) (i j : Fin 2)
    (hef : G.endAt e i = G.endAt f j) (he : IsCriticalEdge G e) (hf : ¬ IsCriticalEdge G f) :
    HasPair G :=
  adjacentStatement V E G hG e f i j hef he hf

/-- **Theorem 4.1.** A cyclically 5-edge-connected snark that has a critical edge and has no Frank
pair has a circuit that contains all vertices but one. -/
theorem theorem_4_1 (G : LoopMultigraph V E) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (hns : IsNonStrong G) (hno : ¬ HasPair G) : HasNearHamiltonCircuit G :=
  oneCritStatement V E G hG h5 hns hno

/-- **Theorem 5.1.** A cyclically 5-edge-connected snark in which some circuit contains every
vertex except one has a Frank pair unless it is the Petersen graph. -/
theorem theorem_5_1 (census : GMRCensus) (interval : IntervalSpec.check = true)
    (G : LoopMultigraph V E) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (hC : HasNearHamiltonCircuit G) (hP : ¬ Nonempty (EndpointIso G petersen)) : HasPair G :=
  nearHamStatement census interval V E G hG h5 hC hP

/-- **Theorem 6.1.** Every critical snark that has a cyclic 4-edge cut has a Frank pair. -/
theorem theorem_6_1 (G : LoopMultigraph V E) (hG : IsSnark G) (hcr : IsCritical G)
    (X : Finset V) (hX : IsCyclicCut G X) (h4 : cutCard G X = 4) : HasPair G :=
  fourCutStatement V E G hG hcr X hX h4

/-- **Lemma 7.1.** An edge `e` of a snark is critical if and only if the snark has a 2-factor `F`
with exactly two odd circuits, one through each end of `e`. -/
theorem lemma_7_1 (G : LoopMultigraph V E) (hG : IsSnark G) (e : E) :
    IsCriticalEdge G e ↔ ∃ F : Finset E, IsTwoFactor G F ∧ ∃ Cu Cv : Finset V, Cu ≠ Cv ∧
      oddComponents G F = {Cu, Cv} ∧ G.endAt e 0 ∈ Cu ∧ G.endAt e 1 ∈ Cv :=
  twoFactorStatement V E G hG e

/-- **Nedela and Škoviera, Proposition 4.2**, for snarks. Each end of an edge `e` of a snark has
two other neighbours, and `e` is critical if and only if the graph `G ∼ e` is
3-edge-colourable. -/
theorem nedela_skoviera_4_2 (G : LoopMultigraph V E) (hG : IsSnark G) (e : E) :
    (∃ nb, IsOtherEnds G e nb) ∧
    ∀ nb, IsOtherEnds G e nb → (IsCriticalEdge G e ↔ IsColourable (suppressed G e nb)) :=
  suppressStatement V E G hG e

/-- A snark is non-strong if and only if it is not strong in the sense of Jaeger. -/
theorem nonStrong_iff_not_jaegerStrong (G : LoopMultigraph V E) (hG : IsSnark G) :
    IsNonStrong G ↔ ¬ IsJaegerStrong G :=
  jaeger V E G hG

end Claims
end FrankNonStrong
end GraphPuzzles
