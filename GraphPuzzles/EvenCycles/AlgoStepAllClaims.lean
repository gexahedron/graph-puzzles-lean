module

public import GraphPuzzles.EvenCycles.AlgoStepAll8

@[expose] public section

/-!
# GP III.4, §7: the case step `allMk` of Theorem 1.3 (Lemma 4.1)

The recursion of §7 (`AlgoRec3`) dispatches a cubic `3`-edge-connected instance
in which every dart is marked (the case `CaseAll`) to the step `allStep` (`AlgoStepAll7`), the
construction of Lemma 4.1 (`lem:all-marked`, `Pres.lemma_4_1`), with no recursive call:

* the loopless cubic multigraph `K` of the frame is encoded with one edge per canonical dart
  (`cdsV`, `esV`); it is isomorphic to the frame's `toLMG` (`isoK`, `AlgoStepAll3`), hence
  loopless, cubic and `3`-edge-connected in cdc_lean's sense (`Kof_loopless`, `Kof_cubic`,
  `threeEC_Kof`);
* Lemma 7.2's program `cdcT` (`AlgoCDC9.cdcT_spec`) computes a cycle double
  cover of `K` as edge masks; transported to the frame (`Lof`, `AlgoStepAll4`) every edge lies
  in exactly two of its circuits;
* each circuit is walked as an Euler tour (`tourV`, `exists_tour_j`) and lifted to a cycle of
  `H` (`cycV`): one triangle edge per vertex, one path through each mark, the role of the
  circuit (first or second through the edge) selecting the path, so the two circuits through
  an edge take complementary paths (`pair_bD`) and the lifted cycles partition `E(H)`
  (`sum_cycL`, via `Pres.lift` of `AllMarked2`);
* the parities are corrected by exchanging the two paths through the marks of a set `J` of
  edges with `∑_{e ∈ C_j ∩ J} 1 = parity_j` for every circuit `j` — the `T`-join of the graph
  `Γ` of the cover used in the proof of Lemma 4.1 (`Pres.Γ`, `exists_boundary_eq`); the
  program finds `J` by Gaussian elimination over `F₂` (`solveF2` in `AlgoF2`), whose
  completeness is applied to the `T`-join of the proof (`solV_spec`);
* the output cycles are even and partition `E(H)` (`outV_good`).

`stepOK_all` is the field `all` of `StepsOK S (2·10^16) 13` (`AlgoRec3.StepsOK`): local cost
at most `2·10^16 (μ + nm + 1)^13`, dominated by Lemma 7.2's bound `19000 (n + 2m + 8)^13`
(`cost_allStep_bound`, `AlgoStepAll8`; bulk charges documented in `AlgoStepAll7`).
-/

namespace GraphPuzzles.EvenCycles.AlgoStepAllClaims

open GraphPuzzles.EvenCycles.Algo GraphPuzzles.EvenCycles.Algo.StepAll

/-- **Correctness of `allStep`**: on a valid instance of `CaseAll` the output is the list of
the step lists of an even-cycle decomposition of `H` (whatever the recursive calls return). -/
theorem allStep_good (I : Inst) (hV : ValidI I) (hA : CaseAll I) (rec : Inst → Timed Out) :
    GoodI I (allStep rec I).val := by
  rw [val_allStep]; exact outV_good hV hA

/-- **Cost of `allStep`** on a valid instance of `CaseAll`. -/
theorem allStep_cost (I : Inst) (hV : ValidI I) (hA : CaseAll I) (rec : Inst → Timed Out) :
    (allStep rec I).cost ≤ 20000000000000000 * (μI I + nmI I + 1) ^ 13 :=
  cost_allStep_bound hV hA rec

/-- **Lemma 4.1 as a step of the recursion of §7**: on every valid instance of the case
`CaseAll`, `allStep` makes no recursive call and returns an even-cycle decomposition of the
instance, at a local cost `≤ 2·10^16 (μ + nm + 1)^13`. -/
theorem stepOK_all : StepOK μI nmI ValidI GoodI CaseAll allStep 20000000000000000 13 := by
  intro I hV hA
  refine ⟨[], by simp, by simp, by simp, fun rec _ => ⟨allStep_good I hV hA rec, ?_⟩⟩
  simp only [List.map_nil, List.sum_nil, add_zero]
  exact allStep_cost I hV hA rec

end GraphPuzzles.EvenCycles.AlgoStepAllClaims
