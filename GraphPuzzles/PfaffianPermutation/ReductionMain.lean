module

public import GraphPuzzles.PfaffianPermutation.RecMain
public import GraphPuzzles.PfaffianPermutation.EasyMain
public import GraphPuzzles.PfaffianPermutation.RecCopyMain
public import GraphPuzzles.PfaffianPermutation.RecLenMain
public import GraphPuzzles.PfaffianPermutation.RecTripleMain
public import GraphPuzzles.PfaffianPermutation.RecStateMain
public import GraphPuzzles.PfaffianPermutation.RecRoundMain
public import GraphPuzzles.PfaffianPermutation.RecSpecMain

@[expose] public section

/-!
# Proposition 6.1 from the computation of the records

`WinSpec.records` is the closed computation of Sections 6 and 9 of *Graph Puzzles IV.8*: the
windows of lengths one to six for `H_{9b}` after the comparison of lengths, the cyclic states, the
records, the initial relation by (P1) and (P2), the nine rounds with the refinement after the
sixth, and the fifteen types that remain. Everything else of Sections 6 and 9 is proved: the choice
of the least copy, the comparison of lengths, the records of the triples that occur, Lemma 9.1 and
the invariant of the rounds.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

/-- **Proposition 6.1**, from the computation of the records and Lemma 5.2. -/
theorem reduction (h : WinSpec.records = true) (hEasy : EasyStatement) : ReductionStatement :=
  Rec.reductionStatement h hEasy WinRead.windowWalkStatement WinRead.windowPartsStatement
    WinRows.rowsStatement WinSupp.supportsStatement WinSupp.supportSignStatement
    WinExt.extendStatement WinGraph.colouringStatement WinGraph.chooseStatement
    WinGraph.variantAnchorsStatement RecCopy.minimalStatement RecCopy.variantSupportStatement
    RecCopy.namingStatement RecLen.intervalStatement RecLen.unitsStatement
    RecTriple.recordAtStatement RecTriple.recordUniqueStatement RecTriple.shareStatement
    RecTriple.pairStatement RecTriple.occupiedStatement RecState.rankedStatement
    RecLen.lexStatement RecState.cyclicStatement RecRound.roundStatement RecSpec.initialStatement
    RecSpec.gapsOfStatement RecSpec.excludedStatement

end PfaffianPermutation
end GraphPuzzles
