module

public import GraphPuzzles.NineHalves.S3LabBasic

@[expose] public section

/-! # Reversal of an alternating path -/

namespace GraphPuzzles
namespace NineHalves
namespace S3Lab

/-- A label path can be read backwards. -/
theorem sgPathReverseStatement : SgPathReverseStatement := fun _ _ F hn c l h ↦
  ⟨altRim c l.length, isLabelPath_reverse F h, pathMatching_reverse F hn h.2.2,
    liftedPath_reverse c l⟩

end S3Lab
end NineHalves
end GraphPuzzles
