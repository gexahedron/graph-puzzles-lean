module

public import GraphPuzzles.FourColour.Claims

@[expose] public section

/-! Exact axiom guards for Tait's reduction of the four-colour theorem. -/

/--
info: 'GraphPuzzles.FourColour.Claims.fourColourMap_of_hypermap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.fourColourMap_of_hypermap

/--
info: 'GraphPuzzles.FourColour.Claims.hypermapOfMap_planar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.hypermapOfMap_planar

/--
info: 'GraphPuzzles.FourColour.Claims.exists_cut_of_sameCycle_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.exists_cut_of_sameCycle_face

/--
info: 'GraphPuzzles.FourColour.Claims.isBridgelessMap_of_isBridgeless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.isBridgelessMap_of_isBridgeless

/--
info: 'GraphPuzzles.FourColour.Claims.properOff_taitColouring' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.properOff_taitColouring

/--
info: 'GraphPuzzles.FourColour.Claims.taitStatement_of_fourColourMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.taitStatement_of_fourColourMap

/--
info: 'GraphPuzzles.FourColour.Claims.taitStatement_of_fourColourHypermap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.taitStatement_of_fourColourHypermap

/--
info: 'GraphPuzzles.FourColour.Claims.not_isPlanar_of_fourColourMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.not_isPlanar_of_fourColourMap

/--
info: 'GraphPuzzles.FourColour.Claims.golden_strict_of_fourColourMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.golden_strict_of_fourColourMap

/--
info: 'GraphPuzzles.FourColour.Claims.golden_strict_of_fourColourHypermap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.FourColour.Claims.golden_strict_of_fourColourHypermap
