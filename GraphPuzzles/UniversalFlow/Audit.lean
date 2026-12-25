module

public import GraphPuzzles.UniversalFlow.Claims

@[expose] public section

/-! Exact axiom guards for *A universal `S⁵`-flow* and the 6-flow library it uses. -/

/--
info: 'GraphPuzzles.UniversalFlow.Claims.card_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.card_P

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P_centrallySymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P_centrallySymmetric

/--
info: 'GraphPuzzles.UniversalFlow.Claims.norm_of_mem_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.norm_of_mem_P

/--
info: 'GraphPuzzles.UniversalFlow.Claims.coord_of_mem_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.coord_of_mem_P

/--
info: 'GraphPuzzles.UniversalFlow.Claims.card_P1_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.card_P1_P2

/--
info: 'GraphPuzzles.UniversalFlow.Claims.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.theorem_1_1

/--
info: 'GraphPuzzles.UniversalFlow.Claims.no_S5_flow_of_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.no_S5_flow_of_bridge

/--
info: 'GraphPuzzles.UniversalFlow.Claims.PFlow_of_sixFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.PFlow_of_sixFlow

/--
info: 'GraphPuzzles.UniversalFlow.Claims.lam_comp_PFlow'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.lam_comp_PFlow'

/--
info: 'GraphPuzzles.UniversalFlow.Claims.lam_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.lam_spec

/--
info: 'GraphPuzzles.UniversalFlow.Claims.seymour_six_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.seymour_six_flow

/--
info: 'GraphPuzzles.UniversalFlow.Claims.seymour_cdcLean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.seymour_cdcLean

/--
info: 'GraphPuzzles.UniversalFlow.Claims.tutte_lifting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.tutte_lifting

/--
info: 'GraphPuzzles.UniversalFlow.Claims.circulation_of_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.circulation_of_even

/--
info: 'GraphPuzzles.UniversalFlow.Claims.thomassen_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.thomassen_pairs

/--
info: 'GraphPuzzles.UniversalFlow.Claims.proposition_5_1_root_system' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.proposition_5_1_root_system

/--
info: 'GraphPuzzles.UniversalFlow.Claims.proposition_5_1_type_E6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.proposition_5_1_type_E6

/--
info: 'GraphPuzzles.UniversalFlow.Claims.proposition_5_1_sqrt3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.proposition_5_1_sqrt3

/--
info: 'GraphPuzzles.UniversalFlow.Claims.proposition_5_1_sqrt3'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.proposition_5_1_sqrt3'

/--
info: 'GraphPuzzles.SixFlow.hoffman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.SixFlow.hoffman

/--
info: 'GraphPuzzles.SixFlow.exists_closable_of_threeEdgeConnected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.SixFlow.exists_closable_of_threeEdgeConnected

/--
info: 'GraphPuzzles.SixFlow.exists_pairFlow_of_closable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.SixFlow.exists_pairFlow_of_closable

/--
info: 'GraphPuzzles.SixFlow.exists_sixFlow_of_pairFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.SixFlow.exists_sixFlow_of_pairFlow

/--
info: 'GraphPuzzles.SixFlow.exists_pairFlow_of_isBridgeless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.SixFlow.exists_pairFlow_of_isBridgeless

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P112_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P112_universal

/--
info: 'GraphPuzzles.UniversalFlow.Claims.PFlow_eq_iota_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.PFlow_eq_iota_comp

/--
info: 'GraphPuzzles.UniversalFlow.Claims.iota_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.iota_isometry

/--
info: 'GraphPuzzles.UniversalFlow.Claims.flow_of_even_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.flow_of_even_cover

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P12_flow_of_fourFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P12_flow_of_fourFlow

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P12_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P12_spec

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P40_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P40_spec

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P240_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P240_spec

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P40_flow_of_fiveCDC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P40_flow_of_fiveCDC

/--
info: 'GraphPuzzles.UniversalFlow.Claims.least_k_le_four_of_fiveCDC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.least_k_le_four_of_fiveCDC

/--
info: 'GraphPuzzles.UniversalFlow.Claims.least_k_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.least_k_le_five

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P240_flow_of_perfectMatchings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P240_flow_of_perfectMatchings

/--
info: 'GraphPuzzles.UniversalFlow.Claims.cubic_unitFlow_bipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.cubic_unitFlow_bipartite

/--
info: 'GraphPuzzles.UniversalFlow.Claims.K4_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.K4_spec

/--
info: 'GraphPuzzles.UniversalFlow.Claims.least_k_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.least_k_ge_two

/--
info: 'GraphPuzzles.UniversalFlow.Claims.Phi7_type_E7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.Phi7_type_E7

/--
info: 'GraphPuzzles.UniversalFlow.Claims.Phi6_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.Phi6_spec

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P112_eq_roots_outside_Z7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P112_eq_roots_outside_Z7

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P12_type_A3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P12_type_A3

/--
info: 'GraphPuzzles.UniversalFlow.Claims.P40_type_D5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.P40_type_D5

/--
info: 'GraphPuzzles.UniversalFlow.Claims.proposition_5_1_type_E6'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.proposition_5_1_type_E6'

/--
info: 'GraphPuzzles.UniversalFlow.Claims.flow_rotated_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.UniversalFlow.Claims.flow_rotated_copy
