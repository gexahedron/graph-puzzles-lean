module

public import GraphPuzzles.PfaffianPermutation.TriAssembleMain
public import GraphPuzzles.PfaffianPermutation.TriIndepMain
public import GraphPuzzles.PfaffianPermutation.TriLongMain
public import GraphPuzzles.PfaffianPermutation.TriOrdersMain
public import GraphPuzzles.PfaffianPermutation.TriSevenMain
public import GraphPuzzles.PfaffianPermutation.TriFiveMain

@[expose] public section

/-!
# Lemma 3.1: a triangle in the agreement graph

The five steps of Section 3 of *Graph Puzzles IV.8* are put together. The finite enumerations of
the section are evaluated by the kernel.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

/-- **Lemma 3.1.** -/
theorem triangle : TriangleStatement :=
  TriAssemble.triangleStatement TriIndep.oddCycleStatement TriLong.longCycleStatement
    TriOrders.cycleOrdersStatement TriSeven.sevenStatement TriFive.fiveStatement

end PfaffianPermutation
end GraphPuzzles
