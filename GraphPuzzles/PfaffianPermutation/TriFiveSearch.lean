module

public import GraphPuzzles.PfaffianPermutation.TriFiveStatements

@[expose] public section

/-!
# The case `m = 5` of Lemma 3.1: the finite computations
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriFive

/-- The numbers of words with `2, …, 7` letters are `2, 4, 6, 6, 2, 0`. -/
theorem level_length : (List.range 7).map (fun m ↦ (level m).length) = [1, 2, 4, 6, 6, 2, 0] := by
  decide +kernel

theorem level_six : level 6 = [] := by decide +kernel

/-- The words that end with the letter `1`. -/
theorem level_seven : ∀ m < 6, 0 < m → ∀ u ∈ level m, u.getD m 0 = 1 → u ∈ seven := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem tupleStatement : TupleStatement := by
  unfold TupleStatement
  decide +kernel

end TriFive
end PfaffianPermutation
end GraphPuzzles
