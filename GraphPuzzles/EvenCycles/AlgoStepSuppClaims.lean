module

public import GraphPuzzles.EvenCycles.AlgoStepSupp8

@[expose] public section

/-!
# GP III.4, §7: the case steps `supp` and `theta` of Theorem 1.3

The recursion of §7 (`AlgoRec3`) dispatches an instance whose frame is not
cubic (the case `CaseSupp`) to the step `suppStep`, one vertex of degree two of Lemma 2.4
(`Pres.lemma_2_4`), and a cubic `3`-edge-connected unmarked instance with two vertices (the
case `CaseTheta`) to `thetaStep`, the theta graph of Lemma 4.2 (`Pres.theta_hasECD`).
Both follow the existential proofs (`AlgoStepSupp8`):

* `suppStep`: the first dangling dart `(v, k)`; if both other darts of `v` go to the same
  vertex `u`, the frame is a cycle of length two and the output is computed directly
  (`base_cycle`: Lemma 2.3 on the cyclic chain of digons, then `p_v`, `p_u` restored by
  subdividing, [LWCY21, Lemma 3.1]); otherwise `v` is suppressed (`Frame.suppress`): case A
  (the chain of the path `u v w` has an odd digon) with a new mark of the same parity
  (`stepA`, sub-instance `suppAI`, restoration by Lemma 2.1 `HasECD.chain_restore`), case B
  with the incidence vertices identified (`stepB`, sub-instance `suppBI`, restoration by
  Operation II `HasECD.unsplit`); in both `p_v` is restored (`hasECD_of_pathChain`). One
  recursive call, on a valid instance of measure one less and with no new names.
* `thetaStep`: no recursive call; the two paths through the oriented cyclic chain of the three
  digons of `H = L(K)`, or its three digons (Lemma 2.3, `hasECD_cyclic_chain`).

Every restoration is a program on the returned step lists (`AlgoStepSupp1`–`AlgoStepSupp4`)
mirroring the existential lemma: `subdivOut` (`HasECD.subdivide`), `cycChainOut`
(`hasECD_cyclic_chain`), `chainRestoreOut` (`twoTrack_of_odd`, `TwoTrack.merge`,
`TwoTrack.expand`), `unsplitOut` (`IsDecomp.deg_four`, `SCycle.reroute_star`).

`stepOK_supp` is the field `supp` of `StepsOK S 20000 2`, `stepOK_theta` the field `theta` of
`StepsOK S 1000 1` (`AlgoRec3.StepsOK`; bulk charges documented in `AlgoStepSupp8`).
-/

namespace GraphPuzzles.EvenCycles.AlgoStepSuppClaims

open GraphPuzzles.EvenCycles.Algo GraphPuzzles.EvenCycles.Algo.Supp

/-- **Lemma 2.4 (one vertex of degree two) as a step of the recursion of §7**: on every valid
instance of the case `CaseSupp`, `suppStep` makes at most one recursive call, on a valid
instance of measure one less and with no new names, and returns an even-cycle decomposition
of the instance whenever the call does, at a local cost `≤ 20000 (μ + nm + 1)²`. -/
theorem stepOK_supp : StepOK μI nmI ValidI GoodI CaseSupp suppStep 20000 2 := suppStep_ok

/-- **Lemma 4.2 (the theta graph) as a step of the recursion of §7**: on every valid instance
of the case `CaseTheta`, `thetaStep` returns an even-cycle decomposition without recursive
calls, at cost `≤ 1000 (μ + nm + 1)`. -/
theorem stepOK_theta : StepOK μI nmI ValidI GoodI CaseTheta thetaStep 1000 1 := thetaStep_ok

end GraphPuzzles.EvenCycles.AlgoStepSuppClaims
