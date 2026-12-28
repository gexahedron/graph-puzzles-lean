module

public import GraphPuzzles.PfaffianPermutation.AssembleMain
public import GraphPuzzles.PfaffianPermutation.BasicMain
public import GraphPuzzles.PfaffianPermutation.BridgeMain
public import GraphPuzzles.PfaffianPermutation.CutsMain
public import GraphPuzzles.PfaffianPermutation.FifteenMain
public import GraphPuzzles.PfaffianPermutation.RestrictMain
public import GraphPuzzles.PfaffianPermutation.SignMain
public import GraphPuzzles.PfaffianPermutation.SquareMain
public import GraphPuzzles.PfaffianPermutation.VariantMain

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: assembly

The statements of `Statements.lean` are proved here. Each theorem applies the theorem of its part
(the modules `<Part>Main.lean`). The four statements `TriangleStatement`, `SmallStatement`,
`EasyStatement` and `ReductionStatement` (Lemma 3.1, Proposition 4.1, Lemma 5.2 and
Proposition 6.1 of *Graph Puzzles IV.8*) are proved in the paper with the accompanying programs;
they are not proved here and enter `arrangement`, `model` and `main` as explicit hypotheses.
Every other theorem of this file is unconditional. The results in the form of the paper are in
`Claims.lean`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

universe u v u' v'

/-! ### The model and the graph -/

/-- A Pfaffian orientation is carried by an isomorphism. -/
theorem pfaffianIso : PfaffianIsoStatement.{u, v, u', v'} :=
  Bridge.pfaffianIsoStatement

/-- A Tait colouring is carried back by an isomorphism. -/
theorem taitIso : TaitIsoStatement.{u, v, u', v'} :=
  Bridge.taitIsoStatement

/-- A proper colouring of the model is a Tait colouring of its graph. -/
theorem taitOfColourable : TaitOfColourableStatement :=
  Bridge.taitOfColourableStatement

/-- Reversing the direction of one rim does not change the graph. -/
theorem revColour : RevColourStatement :=
  Bridge.revColourStatement

/-! ### Section 2: supports and the sign rule -/

/-- The supports are the sets of spokes of the perfect matchings. -/
theorem supportMatching : SupportMatchingStatement :=
  Basic.supportMatchingStatement

/-- **Lemma 2.1**, the last assertion. -/
theorem signConverse : SignConverseStatement :=
  Sign.signConverseStatement

/-- **Lemma 2.1.** -/
theorem sign : SignStatement :=
  Sign.signStatement

/-- **Lemma 2.2(i).** -/
theorem agreement : AgreementStatement :=
  Basic.agreementStatement

/-- **Lemma 2.2(ii).** -/
theorem agreementSign : AgreementSignStatement :=
  Basic.agreementSignStatement

/-- **Lemma 2.2(iii)**, the triple rule. -/
theorem triple : TripleStatement :=
  Basic.tripleStatement

/-- **Lemma 2.2(iv).** -/
theorem noDirectedTriangle : NoDirectedTriangleStatement :=
  Basic.noDirectedTriangleStatement

/-- **Lemma 2.3.** -/
theorem square : SquareStatement :=
  Square.squareStatement

/-- The restriction of an arrangement to a support. -/
theorem restrict : RestrictStatement :=
  Restrict.restrictStatement

/-- Reversing both rows or exchanging them. -/
theorem variant : VariantStatement :=
  Variant.variantStatement

/-! ### Sections 7 and 8 -/

/-- **Lemma 7.1.** -/
theorem cuts : CutsStatement :=
  Cuts.cutsStatement

/-- **Lemma 8.1.** -/
theorem fifteen : FifteenStatement :=
  Fifteen.fifteenStatement

/-! ### The theorem, given the four statements that rest on the computations -/

/-- Theorem 1.1 for arrangements. -/
theorem arrangement (hTri : TriangleStatement) (hSmall : SmallStatement) (hEasy : EasyStatement)
    (hRed : ReductionStatement) : ArrangementStatement :=
  Assemble.arrangementStatement square hTri hSmall hEasy hRed restrict variant cuts fifteen

/-- Theorem 1.1 for the model. -/
theorem model (hTri : TriangleStatement) (hSmall : SmallStatement) (hEasy : EasyStatement)
    (hRed : ReductionStatement) : ModelStatement :=
  Assemble.modelStatement (arrangement hTri hSmall hEasy hRed) sign revColour

/-- **Theorem 1.1.** -/
theorem main (hTri : TriangleStatement) (hSmall : SmallStatement) (hEasy : EasyStatement)
    (hRed : ReductionStatement) : MainStatement.{u, v} :=
  Assemble.mainStatement (model hTri hSmall hEasy hRed) pfaffianIso taitIso taitOfColourable

end PfaffianPermutation
end GraphPuzzles
