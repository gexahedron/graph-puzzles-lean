module

public import GraphPuzzles.NineHalves.S6RegBasic

@[expose] public section

/-! # Existence and minimum size of a substantial shore -/

namespace GraphPuzzles
namespace NineHalves
namespace S6Reg

theorem locSubstantialStatement (hSeven : AcSevenStatement) : LocSubstantialStatement :=
  fun _ _ _ hF _ hZ ↦ ⟨IsSubstantial.compl hZ, ⟨IsSubstantial.odd hZ, IsSubstantial.odd (IsSubstantial.compl hZ)⟩,
    IsSubstantial.nine_le hSeven hF hZ, IsSubstantial.nine_le hSeven hF (IsSubstantial.compl hZ)⟩

theorem locExistsStatement : LocExistsStatement := fun _ _ _ hF ↦ exists_isRegion hF

end S6Reg
end NineHalves
end GraphPuzzles
