module

public import GraphPuzzles.EvenCycles.AlgoRecClaims
meta import GraphPuzzles.EvenCycles.AlgoRecClaims

@[expose] public section

/-! Exact standard-axiom guards for the claims of `AlgoRecClaims` (GP III.4, Theorem 1.3 from
the case steps), and runs of the computable parts of the programs. -/

/--
info: 'GraphPuzzles.EvenCycles.AlgoRecClaims.recursion_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoRecClaims.recursion_of_steps

/--
info: 'GraphPuzzles.EvenCycles.AlgoRecClaims.theorem_1_3_signing_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoRecClaims.theorem_1_3_signing_of_steps

/--
info: 'GraphPuzzles.EvenCycles.AlgoRecClaims.theorem_1_3_subdivision_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoRecClaims.theorem_1_3_subdivision_of_steps

/-! The computable parts run. The theta graph (two vertices, three parallel edges): the initial
instance has two records, each with three darts and no marks; its pool has six entries. -/

#guard (GraphPuzzles.EvenCycles.Algo.initT [(0, 1), (0, 1), (0, 1)] 2 [0, 1, 0, 1, 0, 0]).val.length = 2

#guard (GraphPuzzles.EvenCycles.Algo.poolOf
  (GraphPuzzles.EvenCycles.Algo.initT [(0, 1), (0, 1), (0, 1)] 2 [0, 1, 0, 1, 0, 0]).val).length = 6

#guard ((GraphPuzzles.EvenCycles.Algo.initT [(0, 1), (0, 1), (0, 1)] 2
  [0, 1, 0, 1, 0, 0]).val.map fun r => (r.v, r.d0.mv, r.d1.mv, r.d2.mv)) =
    [(0, 1, 1, 1), (1, 0, 0, 0)]

#guard (GraphPuzzles.EvenCycles.Algo.expandT [1, 2] [[0, 1]]).val = [[(0, 0), (1, 0), (1, 1)]]
