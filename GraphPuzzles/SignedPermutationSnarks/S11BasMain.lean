module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# Signed permutation snarks: the standing facts of Section 11

The facts (S1), (S2), (S3) are Lemma 10.5, the graph `H` is simple by the lemma on common
intervals, and every test has a shore by Lemma 10.6 because all tests fail.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Bas

/-- The standing facts of Section 11. -/
theorem s11BaseStatement (hB : S11NeedBoundaryStatement) (hT : S11NeedTightStatement)
    (hK : S11NeedBitsStatement) (hR : S11NeedShoreRStatement) (hE : S11NeedShoreEStatement)
    (hI : S9NoIntervalStatement) : S11BaseStatement := by
  intro ι _ T h1 h2 h3 h4 h5 hF
  exact
    { odd := h1.odd
      five := h1.five
      breaks := h5
      simple := (hI ι T h1 h3 h4 h5).2
      S1a := fun X hX ↦ (hB ι T h1 h2 h3 h4 h5 X hX).1
      S1b := fun X hX ↦ (hB ι T h1 h2 h3 h4 h5 X hX).2
      S2runs := fun X hX ↦ (hT ι T h1 h2 h3 h4 h5 X hX).1
      S2conn := fun X hX ↦ (hT ι T h1 h2 h3 h4 h5 X hX).2.1
      S2deg := fun X hX ↦ (hT ι T h1 h2 h3 h4 h5 X hX).2.2
      S3 := hK ι T h1 h2 h3 h4 h5
      shoreR := fun d r hr hb ↦ hR ι T h1 h2 h3 h4 h5 d r hr hb
        (hF _ (Or.inl ⟨d, r, ⟨hr, hb, Or.inl h5⟩, rfl⟩))
      shoreE := fun x hx ↦ hE ι T h1 h2 h3 h4 h5 x hx (hF _ (Or.inr ⟨x, hx, h5, rfl⟩)) }

end S11Bas
end SignedPermutationSnarks
end GraphPuzzles
