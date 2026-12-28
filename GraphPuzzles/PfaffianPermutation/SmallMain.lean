module

public import GraphPuzzles.PfaffianPermutation.SChildrenDeduce
public import GraphPuzzles.PfaffianPermutation.SPointsMain
public import GraphPuzzles.PfaffianPermutation.STestsMain
public import GraphPuzzles.PfaffianPermutation.SCandMain
public import GraphPuzzles.PfaffianPermutation.SCoverMain
public import GraphPuzzles.PfaffianPermutation.SUniqueMain
public import GraphPuzzles.PfaffianPermutation.SEndsMain

@[expose] public section

/-!
# Proposition 4.1 from the two searches

`Search.checkA` and `Search.checkB` are the closed computations of Section 4 of
*Graph Puzzles IV.8*: the search of statement (a) ends only in arrangements equivalent to
`H_5`, `H_{9a}`, `H_{9b}`, `H_{13}`, and the search of statement (b) ends in no arrangement.
Everything else of Section 4 is proved: the tests discard no arrangement, the covered arrows,
Kotzig's theorem and the bridge of the remaining graph, the steps (R2) and (R3), and the
comparison of the position vectors.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

open Search in
/-- **Proposition 4.1**, from the two searches. -/
theorem small (hA : checkA = true) (hB : checkB = true) : SmallStatement :=
  SChildren.smallStatement' hA hB STests.groupStatement
    (SCand.candStatement SPoints.pointsStatement SPoints.distStatement STests.groupStatement)
    STests.representedStatement
    (SCover.sweepStatement SPoints.pointsStatement SPoints.distStatement SCover.patternStatement)
    SUnique.bridgeStatement SEnds.initAStatement SEnds.initBStatement SEnds.completeStatement
    SEnds.vectorStatement SEnds.equivTriangleStatement

end PfaffianPermutation
end GraphPuzzles
