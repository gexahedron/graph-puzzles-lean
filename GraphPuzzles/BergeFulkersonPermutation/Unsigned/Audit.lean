module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims

@[expose] public section

/-! Axiom checks for the unsigned selection theorem and its applications. -/

/--
info: 'GraphPuzzles.BergeFulkersonPermutation.Unsigned.windows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.BergeFulkersonPermutation.Unsigned.windows

/--
info: 'GraphPuzzles.BergeFulkersonPermutation.Unsigned.selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.BergeFulkersonPermutation.Unsigned.selection

/--
info: 'GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims.exists_two_trial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims.exists_two_trial

/--
info: 'GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims.theorem_1_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims.theorem_1_odd

/--
info: 'GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims.theorem_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims.theorem_2

/--
info: 'GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims.theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.BergeFulkersonPermutation.Unsigned.Claims.theorem_1
