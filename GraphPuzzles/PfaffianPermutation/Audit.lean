module

public import GraphPuzzles.PfaffianPermutation.Claims
public import GraphPuzzles.PfaffianPermutation.Examples
public import GraphPuzzles.PfaffianPermutation.SChildrenExample

@[expose] public section

/-! Exact axiom guards for `PfaffianPermutation` (Graph Puzzles IV.8, Pfaffian orientations of
cycle permutation graphs). `theorem_1_1`, `corollary_1_2`, `theorem_1_1_model` and
`theorem_1_1_arrangement` take the hypothesis `Computations`: the five closed Boolean terms
`Search.checkA`, `Search.checkB`, `WinSpec.easy9a`, `WinSpec.easy13`, `WinSpec.records` are
`true`. `proposition_4_1`, `lemma_5_2` and `proposition_6_1` take the computations of their
sections. These are arguments of the theorems and do not appear among the axioms. The other
claims and the two examples are unconditional. -/

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.theorem_1_1

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.corollary_1_2

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.theorem_1_1_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.theorem_1_1_model

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.theorem_1_1_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.theorem_1_1_arrangement

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.supports_are_matchings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.supports_are_matchings

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_2_1

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_2_1_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_2_1_converse

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_2_2_i' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_2_2_i

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_2_2_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_2_2_ii

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_2_2_iii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_2_2_iii

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_2_2_iv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_2_2_iv

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_2_3

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_3_1

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.kotzig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.kotzig

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.proposition_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.proposition_4_1

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_5_1

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_5_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_5_2

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.proposition_6_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.proposition_6_1

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_7_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_7_1

/--
info: 'GraphPuzzles.PfaffianPermutation.Claims.lemma_8_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Claims.lemma_8_1

/--
info: 'GraphPuzzles.PfaffianPermutation.Examples.petersen_not_pfaffian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Examples.petersen_not_pfaffian

/--
info: 'GraphPuzzles.PfaffianPermutation.Examples.prism_pfaffian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PfaffianPermutation.Examples.prism_pfaffian
