module

public import GraphPuzzles.EvenCycles.AlgoClaims
meta import GraphPuzzles.EvenCycles.AlgoClaims

@[expose] public section

/-! Exact standard-axiom guards for the formalised algorithmic claims of GP III.4, §7. -/

/--
info: 'GraphPuzzles.EvenCycles.AlgoClaims.lemma_7_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoClaims.lemma_7_2

/--
info: 'GraphPuzzles.EvenCycles.AlgoClaims.lemma_7_2_trees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoClaims.lemma_7_2_trees

/--
info: 'GraphPuzzles.EvenCycles.AlgoClaims.lemma_7_2_from_trees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoClaims.lemma_7_2_from_trees

/-! The programs run. The theta graph (two vertices, three parallel edges) through the whole
algorithm; `K₄` through steps (ii)–(iv) from the three vertex stars at `0, 1, 2`. (The Kaiser
search of step (i) is far too slow in the interpreter on `K₄`; its correctness and cost are
proved, not tested.) -/

#guard (GraphPuzzles.EvenCycles.Algo.cdcT [(0, 1), (0, 1), (0, 1)] 2).val = [3, 6, 5]

#guard (GraphPuzzles.EvenCycles.Algo.cdcFromTreesT
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 4 7 25 42).val = [21, 56, 11, 38]
