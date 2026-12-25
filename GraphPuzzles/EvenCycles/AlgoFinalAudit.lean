module

public import GraphPuzzles.EvenCycles.AlgoFinal

@[expose] public section

/-! Exact axiom guards for Theorem 1.3 (`AlgoFinal`) and Lemma 7.1. -/

/--
info: 'GraphPuzzles.EvenCycles.AlgoFinal.theorem_1_3_signing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoFinal.theorem_1_3_signing

/--
info: 'GraphPuzzles.EvenCycles.AlgoFinal.theorem_1_3_subdivision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoFinal.theorem_1_3_subdivision

/--
info: 'GraphPuzzles.EvenCycles.AlgoCycleClaims.lemma_7_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoCycleClaims.lemma_7_1
