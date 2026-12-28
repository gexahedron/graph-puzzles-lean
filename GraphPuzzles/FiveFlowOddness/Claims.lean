module

public import GraphPuzzles.FiveFlowOddness.Main

@[expose] public section

/-!
# Nowhere-zero 5-flows on cubic graphs of weak oddness at most four: the results of the paper

*Graph Puzzles V.6-preview: Nowhere-zero 5-flows on cubic graphs of weak oddness at most four*.
The definitions are in `Defs.lean`, the steps of the proof in `Statements.lean`, and the proof is
assembled in `Main.lean`. The results of the paper are restated here, in the namespace
`GraphPuzzles.FiveFlowOddness.Claims`.

* Theorem 1.1 — `Claims.theorem_1_1`;
* Corollary 1.2 — `Claims.corollary_1_2`;
* Proposition 5.1 — `Claims.proposition_5_1`.

All of them are unconditional.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Claims

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.1.** A bridgeless cubic graph that has an even factor with at most four
components of odd order has a nowhere-zero 5-flow. The even factor is an edge set `F` with all
degrees even; the components of the spanning subgraph with edge set `F` include its isolated
vertices. -/
theorem theorem_1_1 (G : LoopMultigraph V E) (hb : G.IsBridgeless) (h3 : ∀ v, G.degree v = 3)
    (F : Finset E) (hF : G.IsEvenEdgeSet F) (hodd : (oddComponents G F).card ≤ 4) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5 :=
  five_flow_of_even_factor G hb h3 F hF hodd

/-- **Corollary 1.2.** A bridgeless cubic graph of oddness at most four has a nowhere-zero
5-flow: `F` is a 2-factor with at most four circuits of odd length. -/
theorem corollary_1_2 (G : LoopMultigraph V E) (hb : G.IsBridgeless) (h3 : ∀ v, G.degree v = 3)
    (F : Finset E) (hF : ∀ v, G.degreeIn F v = 2) (hodd : (oddComponents G F).card ≤ 4) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5 :=
  five_flow_of_two_factor G hb h3 F hF hodd

/-- **Proposition 5.1.** A counterexample to Theorem 1.1 with the fewest vertices has no cyclic
cut with fewer than six edges. -/
theorem proposition_5_1 (G : LoopMultigraph V E) (h : MinCounter G) : NoCyclicCutBelow G 6 :=
  noCyclicCutBelow_six G h

end Claims
end FiveFlowOddness
end GraphPuzzles
