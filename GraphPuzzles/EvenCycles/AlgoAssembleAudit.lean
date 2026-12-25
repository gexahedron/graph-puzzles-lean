module

public import GraphPuzzles.EvenCycles.AlgoAssembleClaims
meta import GraphPuzzles.EvenCycles.AlgoAssembleClaims

@[expose] public section

/-! Exact axiom guards for the assembly of Theorem 1.3, and runs of the cycle
program `cycI` of the `cap` step on the initial instances of `K₄` and `K₃,₃`. -/

/--
info: 'GraphPuzzles.EvenCycles.Algo.StepAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.StepAt.mono

/--
info: 'GraphPuzzles.EvenCycles.Algo.StepOK.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.StepOK.mono

/--
info: 'GraphPuzzles.EvenCycles.Algo.CycleSpec.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.CycleSpec.mono

/--
info: 'GraphPuzzles.EvenCycles.Algo.StepsOK.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.StepsOK.mono

/--
info: 'GraphPuzzles.EvenCycles.Algo.Assemble.Not3ECOK.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.Assemble.Not3ECOK.mono

/--
info: 'GraphPuzzles.EvenCycles.Algo.Assemble.cycleSpec_cycI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.Assemble.cycleSpec_cycI

/--
info: 'GraphPuzzles.EvenCycles.Algo.Assemble.cycNodup_cycI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.Assemble.cycNodup_cycI

/--
info: 'GraphPuzzles.EvenCycles.Algo.Assemble.stepsOK_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.Assemble.stepsOK_of_le

/--
info: 'GraphPuzzles.EvenCycles.Algo.Assemble.stepsOK_stepsA_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.Assemble.stepsOK_stepsA_le

/--
info: 'GraphPuzzles.EvenCycles.AlgoAssembleClaims.signing_of_stepOKs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoAssembleClaims.signing_of_stepOKs

/--
info: 'GraphPuzzles.EvenCycles.AlgoAssembleClaims.subdivision_of_stepOKs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoAssembleClaims.subdivision_of_stepOKs

/--
info: 'GraphPuzzles.EvenCycles.AlgoAssembleClaims.theorem_1_3_of_stepOKs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoAssembleClaims.theorem_1_3_of_stepOKs

/--
info: 'GraphPuzzles.EvenCycles.AlgoAssembleClaims.lemma_7_1_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoAssembleClaims.lemma_7_1_inst

/-! `K₄`: the records list each vertex with its three neighbours; `cycI` returns a triangle
(complement one vertex). `K₃,₃` (sides `{0,1,2}`, `{3,4,5}`): a `4`-cycle, complement the edge
`03`. -/

#guard ((GraphPuzzles.EvenCycles.Algo.initT [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 4
  (List.replicate 12 0)).val.map fun r => (r.v, r.d0.mv, r.d1.mv, r.d2.mv)) =
    [(0, 1, 2, 3), (1, 0, 2, 3), (2, 0, 1, 3), (3, 0, 1, 2)]

#guard (GraphPuzzles.EvenCycles.Algo.Assemble.cycI (GraphPuzzles.EvenCycles.Algo.initT
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 4 (List.replicate 12 0)).val).val = [2, 3, 1]

#guard (GraphPuzzles.EvenCycles.Algo.Assemble.cycI (GraphPuzzles.EvenCycles.Algo.initT
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)] 6
  (List.replicate 18 0)).val).val = [4, 2, 5, 1]
