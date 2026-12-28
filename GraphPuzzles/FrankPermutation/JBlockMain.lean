module

public import GraphPuzzles.FrankPermutation.JBlockCuts
public import GraphPuzzles.FrankPermutation.JBlockNormal
public import GraphPuzzles.FrankPermutation.JBlockSplit

@[expose] public section

/-!
# Common intervals and the reduced graph

The contract theorems on common intervals: Lemmas 13.3, 13.4 and 13.5 of *Graph Puzzles IV.9*
and the normal position of the even block.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JBlock

/-- Lemma 13.3 (`jt:lem:intervals`). -/
theorem intervalsStatement (h : ModelCutsStatement) : IntervalsStatement := intervals h

/-- A common interval of size `m` can be brought to the end of both rims. -/
theorem blockNormalStatement : BlockNormalStatement := blockNormal

/-- Lemma 13.4 (`jt:lem:nosplit`). -/
theorem noSplitStatement : NoSplitStatement := noSplit

/-- Lemma 13.5 (`jt:lem:H`). -/
theorem reducedSnarkStatement : ReducedSnarkStatement := reducedSnark

end JBlock
end FrankPermutation
end GraphPuzzles
