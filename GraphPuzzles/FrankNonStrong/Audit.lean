module

public import GraphPuzzles.FrankNonStrong.Claims

@[expose] public section

/-! Exact axiom guards for `FrankNonStrong` (Graph Puzzles IV.10, Frank number of non-strong
snarks). The census `GMRCensus` and the closed computation `IntervalSpec.check = true` are
hypotheses of Theorems 1.2 and 5.1 and of Corollary 1.3; they are not axioms. -/

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.theorem_1_2

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.theorem_1_2_jaeger' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.theorem_1_2_jaeger

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.corollary_1_3_i' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.corollary_1_3_i

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.corollary_1_3_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.corollary_1_3_ii

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.corollary_1_3_iii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.corollary_1_3_iii

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.theorem_3_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.theorem_3_5

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.theorem_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.theorem_4_1

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.theorem_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.theorem_5_1

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.theorem_6_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.theorem_6_1

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.lemma_7_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.lemma_7_1

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.nedela_skoviera_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.nedela_skoviera_4_2

/--
info: 'GraphPuzzles.FrankNonStrong.Claims.nonStrong_iff_not_jaegerStrong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FrankNonStrong.Claims.nonStrong_iff_not_jaegerStrong
