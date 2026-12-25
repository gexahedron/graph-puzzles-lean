module

public import GraphPuzzles.Claims.SnarkFactorisation

@[expose] public section

/-! Exact axiom guards for the factorisation paper and its principal constructions. -/

/--
info: 'GraphPuzzles.Claims.factorisation_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.factorisation_criterion

/--
info: 'GraphPuzzles.Claims.hypohamiltonian_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.hypohamiltonian_factorisation

/--
info: 'GraphPuzzles.Claims.permutation_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.permutation_factorisation

/--
info: 'GraphPuzzles.Claims.hypohamiltonian_permutation_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.hypohamiltonian_permutation_factorisation

/--
info: 'GraphPuzzles.Claims.hypohamiltonian_factor_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.hypohamiltonian_factor_step

/--
info: 'GraphPuzzles.Claims.permutation_factor_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.permutation_factor_step

/--
info: 'GraphPuzzles.Claims.hypohamiltonian_permutation_factor_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.Claims.hypohamiltonian_permutation_factor_step

/--
info: 'GraphPuzzles.DecompSystem.unique_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.DecompSystem.unique_chain

/--
info: 'GraphPuzzles.FinGraph.atomProperty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.atomProperty

/--
info: 'GraphPuzzles.FinGraph.unique_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.unique_factorisation

/--
info: 'GraphPuzzles.FinGraph.exists_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.exists_factorisation

/--
info: 'GraphPuzzles.FinGraph.goodClass_bicritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.goodClass_bicritical

/--
info: 'GraphPuzzles.FinGraph.goodClass_hypohamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.goodClass_hypohamiltonian

/--
info: 'GraphPuzzles.FinGraph.goodClass_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.goodClass_permutation

/--
info: 'GraphPuzzles.FinGraph.goodClass_hp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.goodClass_hp

/--
info: 'GraphPuzzles.FinGraph.hypohamiltonian_unique_factorisation_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.hypohamiltonian_unique_factorisation_class

/--
info: 'GraphPuzzles.FinGraph.permutation_unique_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.permutation_unique_factorisation

/--
info: 'GraphPuzzles.FinGraph.hp_unique_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.hp_unique_factorisation

/--
info: 'GraphPuzzles.FinGraph.hypohamiltonian_exists_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.hypohamiltonian_exists_factorisation

/--
info: 'GraphPuzzles.FinGraph.permutation_exists_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.permutation_exists_factorisation

/--
info: 'GraphPuzzles.FinGraph.hp_exists_factorisation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.hp_exists_factorisation

/--
info: 'GraphPuzzles.FinGraph.hypohamiltonian_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.hypohamiltonian_factors

/--
info: 'GraphPuzzles.FinGraph.permutation_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.permutation_factors

/--
info: 'GraphPuzzles.FinGraph.hp_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.hp_factors

/--
info: 'GraphPuzzles.FinGraph.hypohamiltonian_terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.hypohamiltonian_terminal_iff

/--
info: 'GraphPuzzles.FinGraph.permutation_terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.permutation_terminal_iff

/--
info: 'GraphPuzzles.FinGraph.IsHypohamiltonianSnark.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.IsHypohamiltonianSnark.step

/--
info: 'GraphPuzzles.FinGraph.IsPermutationSnark.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.IsPermutationSnark.step

/--
info: 'GraphPuzzles.FinGraph.IsHPSnark.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.IsHPSnark.step

/--
info: 'GraphPuzzles.FinGraph.IsHypohamiltonianSnark.isBicriticalSnark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.IsHypohamiltonianSnark.isBicriticalSnark

/--
info: 'GraphPuzzles.FinGraph.IsPermGraph.cycSep_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FinGraph.IsPermGraph.cycSep_structure

/--
info: 'GraphPuzzles.LoopMultigraph.DotProduct.pattern_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.DotProduct.pattern_cases

/--
info: 'GraphPuzzles.LoopMultigraph.DotProduct.descent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.LoopMultigraph.DotProduct.descent
