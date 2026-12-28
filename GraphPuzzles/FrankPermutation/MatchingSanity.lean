module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath

@[expose] public section

/-!
# Sanity checks for the statements of the part `matching`

Two small grids. `petersenStep` is the uniform grid with `p = q = 1` (the Petersen graph).
`stepEleven` is the full grid with `p = 1`, `q = 3`, `n = m = 11`, which is not uniform.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace MatchingSanity

open PM

/-- The grid of the Petersen graph: `α x = x + 1`, `β x = x - 3 = x + 2`. -/
def petersenStep : StepData 5 := ⟨finRotate 5, finRotate 5 ^ 2, fun _ ↦ 1, fun _ ↦ 1, 1, 1⟩

/-- The grid with `p = 1`, `q = 3` in which every point is a mark: `α x = x + 1`,
`β x = x - 7 = x + 4`. -/
def stepEleven : StepData 11 := ⟨finRotate 11, finRotate 11 ^ 4, fun _ ↦ 1, fun _ ↦ 1, 1, 3⟩

example : petersenStep.m = 5 ∧ stepEleven.m = 11 := by decide

example : petersenStep.turn.turn.turn.turn.α = petersenStep.α ∧
    stepEleven.turn.p = 3 ∧ stepEleven.turn.q = 1 := by decide

/-- `WindowStatement` for the two grids. -/
example : ∀ x, stepEleven.half.westPartner (stepEleven.westPartner x 0).1
      (stepEleven.westPartner x 0).2 = (x, 0) ∧
    stepEleven.half.eastPartner (stepEleven.eastPartner x 0).1
      (stepEleven.eastPartner x 0).2 = (x, 0) := by decide +kernel

/-- `BalanceStatement`: here `Δ_w = Δ_e = 0`, and both sums are `22 = (q - p) m` in the turned
frame. -/
example : stepEleven.deltaW = 0 ∧ stepEleven.deltaE = 0 ∧ stepEleven.turn.deltaW = 22 ∧
    stepEleven.turn.deltaE = 22 := by decide +kernel

/-- The uniform grid of the Petersen graph has all sums zero: the case of equality. -/
example : petersenStep.deltaW = 0 ∧ petersenStep.deltaE = 0 ∧ petersenStep.turn.deltaW = 0 ∧
    petersenStep.turn.deltaE = 0 := by decide +kernel

/-- The two descriptions of the path have the expected sizes. -/
example : (full 2 3).card = 11 ∧ (trim 2 4).card = 12 ∧ pairCount (full 2 3) HPair = 5 ∧
    pairCount (full 2 3) VPair = 5 ∧ pairCount (trim 2 4) HPair = 6 ∧
    pairCount (trim 2 4) VPair = 5 := by decide +kernel

end MatchingSanity
end FrankPermutation
end GraphPuzzles
