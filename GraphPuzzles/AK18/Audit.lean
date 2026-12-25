module

public import GraphPuzzles.AK18.Claims

@[expose] public section

/-! Exact axiom guards for the `AK18` lane (Agol–Krushkal, Theorem 1.2; Theorem 240). -/

/--
info: 'GraphPuzzles.AK18.Claims.five_dvd_flowPoly_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.AK18.Claims.five_dvd_flowPoly_zero

/--
info: 'GraphPuzzles.AK18.Claims.theorem_240' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.AK18.Claims.theorem_240

/--
info: 'GraphPuzzles.AK18.five_dvd_of_diagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.AK18.five_dvd_of_diagram

/--
info: 'GraphPuzzles.AK18.Wiring.diagramHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.AK18.Wiring.diagramHyp

/--
info: 'GraphPuzzles.AK18.Wiring.flowPoly_wU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.AK18.Wiring.flowPoly_wU
