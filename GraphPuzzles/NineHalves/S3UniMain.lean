module

public import GraphPuzzles.NineHalves.S3Statements
public import GraphPuzzles.NineHalves.S2BasMain
public import GraphPuzzles.NineHalves.S3UniBasic

@[expose] public section

/-! # Signs on the union of two matchings -/

namespace GraphPuzzles
namespace NineHalves
namespace S3Uni

/-- A label in a union of circuits of `Q` can be given the value `-1`. -/
theorem sgUnionSignStatement : SgUnionSignStatement := by
  intro n _ F hcyc hn x y S hS hx hy u hu
  have h5 := (S2Bas.preBasicStatement n F hcyc).1
  obtain ⟨σ, hσ⟩ := exists_isRootSign F hn (by omega) x y
  rcases hσ.sign u with h | h
  · exact ⟨_, S3Root.IsRootSign.flip hσ hS hx hy, by simp [hu, h]⟩
  · exact ⟨σ, hσ, h⟩

end S3Uni
end NineHalves
end GraphPuzzles
