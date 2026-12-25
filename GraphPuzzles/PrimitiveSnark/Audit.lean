module

public import GraphPuzzles.PrimitiveSnark.Claims

@[expose] public section

/-! Exact axiom guards for `PrimitiveSnark` (Graph Puzzles IV.5, primitive snarks).

Theorem 1.1, Corollary 1.2 and the remark take `SmallSnarkCensus` as an explicit hypothesis;
no axiom stands in for it. -/

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.theorem_1_1

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.corollary_1_2

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.proposition_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.proposition_1_3

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.remark_loopless_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.remark_loopless_factors

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.lemma_2_1

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.irreducible_iff_isBicritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.irreducible_iff_isBicritical

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.lemma_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.lemma_2_3

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.lemma_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.lemma_3_1

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.proposition_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.proposition_3_2

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.lemma_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.lemma_4_2

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.proposition_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.proposition_4_1

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.blanusa_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.blanusa_facts

/--
info: 'GraphPuzzles.PrimitiveSnark.Claims.petersen_dumbbell_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.PrimitiveSnark.Claims.petersen_dumbbell_facts

/-- The census enters only as a hypothesis of these three. -/
example : GraphPuzzles.PrimitiveSnark.SmallSnarkCensus → GraphPuzzles.PrimitiveSnark.MainStatement :=
  GraphPuzzles.PrimitiveSnark.Claims.theorem_1_1

example : GraphPuzzles.PrimitiveSnark.BridgesStatement :=
  GraphPuzzles.PrimitiveSnark.Claims.proposition_1_3
