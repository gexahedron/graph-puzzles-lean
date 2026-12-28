module

public import GraphPuzzles.PfaffianPermutation.WinMain
public import GraphPuzzles.PfaffianPermutation.WinReadMain
public import GraphPuzzles.PfaffianPermutation.WinRowsMain
public import GraphPuzzles.PfaffianPermutation.WinSuppMain
public import GraphPuzzles.PfaffianPermutation.WinExtMain
public import GraphPuzzles.PfaffianPermutation.WinGraphMain

@[expose] public section

/-!
# Lemma 5.2 from the window computations

`WinSpec.easy9a` and `WinSpec.easy13` are the closed computations of Lemma 5.2 of
*Graph Puzzles IV.8*: the admissible windows of lengths three and four for `H_{9a}` and `H_{13}`,
the window graph of length four, and the check that the links met by the states of every
component with an arc receive at most two colours of the given Tait colouring. Everything else of
Section 5 is proved.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

/-- **Lemma 5.2**, from the two window computations. -/
theorem easy (h9a : WinSpec.easy9a = true) (h13 : WinSpec.easy13 = true) : EasyStatement :=
  Win.easyStatement h9a h13 WinRead.windowWalkStatement WinRead.windowPartsStatement
    WinRows.rowsStatement WinSupp.supportsStatement WinSupp.supportSignStatement
    WinExt.extendStatement WinGraph.classesStatement WinGraph.classGapsStatement
    WinGraph.colouringStatement WinGraph.chooseStatement WinGraph.variantAnchorsStatement

end PfaffianPermutation
end GraphPuzzles
