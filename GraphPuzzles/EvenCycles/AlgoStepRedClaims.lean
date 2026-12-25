module

public import GraphPuzzles.EvenCycles.AlgoStepRed5

@[expose] public section

/-!
# GP III.4, §7: the case step `red` of Theorem 1.3 (Lemma 4.2)

The recursion of §7 (`AlgoRec3`) dispatches a cubic `3`-edge-connected instance
with an unmarked dart `d = (u, i)` such that `z_u = 0` or `u` is incident with a marked edge
(the case `CaseRed`) to the step `redStep` (`AlgoStepRed5`), the first part of Lemma 4.2
(`lem:simple-odd`, `Pres.reduce_unmarked`):

* the dart is chosen by the fixed order (first record, then first dart: `findRed`);
* the edge `e` of `d` is deleted and `x_e` split into `p_u` (old name) and `p_v` (the fresh name
  `nmI I`): the sub-instance `subI` decodes to `Frame.cutEdge` with `Pres.splitPres`
  (`frameI_subI`, `presI_subI`), it is valid (`validI_subI`), of smaller measure
  (`μI_subI_lt`: the two ends of `e` leave `V₃`) and with names at most `1` larger
  (`nmI_subI_le`);
* one recursive call on it;
* the split is undone on the returned cycles by the program `undoR` = `identAt`
  (`AlgoStepRed3`) = `identOut` (`AlgoStepRed2`): the construction of `HasECD.identify`
  (exchange of `q_u` and `d_u` between the two cycles through them, and of the two edges of an
  odd digon when `z_u = 1`), on step lists (`delV`, `replE`, `renS` of `AlgoStepRed1`).

`stepOK_red` is the field `red` of `StepsOK S 2000 1` (`AlgoRec3.StepsOK`): local cost at most
`2000 (μ + nm + 1)` beyond the recursive call (bulk charges documented in `AlgoStepRed5`).
-/

namespace GraphPuzzles.EvenCycles.AlgoStepRedClaims

open GraphPuzzles.EvenCycles.Algo GraphPuzzles.EvenCycles.Algo.StepRed

/-- **Lemma 4.2 (first part) as a step of the recursion of §7**: on every valid instance of
the case `CaseRed`, `redStep` makes one recursive call, on a valid instance of smaller measure
with names at most `4` larger, and returns an even-cycle decomposition of the instance whenever
the call does, at a local cost `≤ 2000 (μ + nm + 1)`. -/
theorem stepOK_red : StepOK μI nmI ValidI GoodI CaseRed redStep 2000 1 := redStep_ok

end GraphPuzzles.EvenCycles.AlgoStepRedClaims
