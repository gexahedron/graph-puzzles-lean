module

public import GraphPuzzles.EvenCycles.AlgoStepCut12

@[expose] public section

/-!
# GP III.4, §7: the `3`-edge-connectivity test and the case step `cut` of Theorem 1.3

The recursion of §7 (`AlgoRec3`) tests a cubic instance for `3`-edge-connectivity
(the field `not3EC` of `Steps`) and dispatches a cubic instance with a `2`-edge cut (the case
`CaseCut`) to the step of Lemma 3.1 (`lem:3ec`; existential proof `TwoCut5.lemma_3_1`).

* `not3EC_ok`: the program `not3ECT` (`AlgoStepCut2`) tries all ordered pairs of darts; for a
  pair it deletes the two edges and computes the set reachable from the first vertex (bit-mask
  closure `reachFromT` of `AlgoGraph`); a pair whose reached set misses a vertex is a cut of at
  most two edges. Correct for every valid instance (the cubic hypothesis is not needed), cost
  `≤ 300 (μ + nm + 1)^5`.
* `stepOK_cut`: the program `cutStep` (`AlgoStepCut12`) finds a `2`-edge cut by the same search,
  refines the two sides along bridges of the parts until no part has a bridge separating its
  ends (`cutParts`, `AlgoStepCut4`: the cyclic decomposition `B₁, …, B_m` of the proof), and
  computes the parities `s_k = σ(H_k)`. Case 1 (all `s_k = 0`, no marked cut edge): one call on
  each open part `B_k` (`openPart`), output the union. Case 2: one call on each closed part
  `K_k` (`closedPart`, the ends joined by a marked edge of parity `s_k` with the fresh name
  `nm`), the two paths through `H_k` read off the returned cycles (`ext1`/`ext0`,
  `AlgoStepCut6`), extended along the cut edges (`Track.extend`), the paths of the first
  flexible part exchanged if the first ring has odd parity, glued into the two cycles of the
  ring plus the remaining cycles (`ring_track`, `AlgoStepCut7`; output correctness
  `glue_good`, `AlgoStepCut10`). Local cost `≤ 50000 (μ + nm + 1)^6` (bulk charges documented
  in `AlgoStepCut11`, `AlgoStepCut12`).
-/

namespace GraphPuzzles.EvenCycles.AlgoStepCutClaims

open GraphPuzzles.EvenCycles.Algo GraphPuzzles.EvenCycles.Algo.StepCut

/-- **The `3`-edge-connectivity test** (field `not3EC` of `StepsOK S 300 5`): on every valid
cubic instance, `not3ECT` answers whether the frame is not `3`-edge-connected, at a cost
`≤ 300 (μ + nm + 1)^5`. -/
theorem not3EC_ok : ∀ I, ValidI I → (frameI I).Cubic →
    ((not3ECT I).val = true ↔ ¬ (frameI I).ThreeEC) ∧
      (not3ECT I).cost ≤ 300 * (μI I + nmI I + 1) ^ 5 :=
  fun I hI _ => not3ECT_ok I hI

/-- **Lemma 3.1 as a step of the recursion of §7** (field `cut` of `StepsOK S 50000 6`): on
every valid instance of the case `CaseCut` (cubic, not `3`-edge-connected), `cutStep` makes one
recursive call per part of the cyclic decomposition along `2`-edge cuts, on valid instances of
smaller measure whose measures add up to at most `μ`, with names at most one larger, and
returns an even-cycle decomposition of the instance whenever the calls do, at a local cost
`≤ 50000 (μ + nm + 1)^6`. -/
theorem stepOK_cut : StepOK μI nmI ValidI GoodI CaseCut cutStep 50000 6 := cutStep_ok

end GraphPuzzles.EvenCycles.AlgoStepCutClaims
