module

public import GraphPuzzles.FiveFlowOddness.Claims

@[expose] public section

/-! Exact axiom guards for `FiveFlowOddness` (Graph Puzzles V.6, nowhere-zero 5-flows on cubic
graphs of weak oddness at most four). Every claim is unconditional. -/

/--
info: 'GraphPuzzles.FiveFlowOddness.Claims.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FiveFlowOddness.Claims.theorem_1_1

/--
info: 'GraphPuzzles.FiveFlowOddness.Claims.corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FiveFlowOddness.Claims.corollary_1_2

/--
info: 'GraphPuzzles.FiveFlowOddness.Claims.proposition_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FiveFlowOddness.Claims.proposition_5_1

/--
info: 'GraphPuzzles.FiveFlowOddness.Sign.signStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FiveFlowOddness.Sign.signStatement

/--
info: 'GraphPuzzles.FiveFlowOddness.CountB.linearFormStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FiveFlowOddness.CountB.linearFormStatement

/--
info: 'GraphPuzzles.FiveFlowOddness.Endgame.endgameStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FiveFlowOddness.Endgame.endgameStatement
