module

public import GraphPuzzles.Claims.StrongFiveCycleDoubleCover

@[expose] public section

/-! Exact axiom guards for the strong-five paper endpoints and the numerical defect bridge. -/

/--
info: 'GraphPuzzles.Claims.prescribed_circuit_five_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.prescribed_circuit_five_iff

/--
info: 'GraphPuzzles.Claims.critical_entire_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.critical_entire_five

/--
info: 'GraphPuzzles.Claims.critical_strong_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.critical_strong_five

/--
info: 'GraphPuzzles.Claims.permutation_entire_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.permutation_entire_five

/--
info: 'GraphPuzzles.Claims.permutation_strong_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.permutation_strong_five

/--
info: 'GraphPuzzles.Claims.hexagonal_core_strong_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.hexagonal_core_strong_five

/--
info: 'GraphPuzzles.Claims.defect_three_strong_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.defect_three_strong_five

/--
info: 'GraphPuzzles.LoopMultigraph.OrdinaryCircuit.exists_fiveCycleDoubleCover_iff_complementColoring' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.OrdinaryCircuit.exists_fiveCycleDoubleCover_iff_complementColoring

/--
info: 'GraphPuzzles.LoopMultigraph.OrdinaryCircuit.exists_fiveCycleDoubleCover_iff_properOff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.OrdinaryCircuit.exists_fiveCycleDoubleCover_iff_properOff

/--
info: 'GraphPuzzles.LoopMultigraph.Hexagon.ExteriorColoring.hasStrongCycleDoubleCover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.Hexagon.ExteriorColoring.hasStrongCycleDoubleCover

/--
info: 'GraphPuzzles.LoopMultigraph.MatchingTriple.IsOptimal.exists_hexagonalCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.MatchingTriple.IsOptimal.exists_hexagonalCore

/--
info: 'GraphPuzzles.LoopMultigraph.HasColoringDefect.hasHexagonalCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.HasColoringDefect.hasHexagonalCore

/--
info: 'GraphPuzzles.LoopMultigraph.defectThreeHexagon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.defectThreeHexagon

/--
info: 'GraphPuzzles.LoopMultigraph.HasColoringDefect.strong_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.HasColoringDefect.strong_five
