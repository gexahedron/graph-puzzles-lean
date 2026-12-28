module

public import GraphPuzzles.FrankPermutation.PathStopVertical

@[expose] public section

/-!
# Lane `pathstop`: the contract theorems

Sections 10.3 and 10.4 of *Graph Puzzles IV.9*, from the structure of the marks
(`MarksStatement`) and the initial path (`PathInitialStatement`).
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace PathStop

/-- Section 10.3, a horizontal stop. -/
theorem pathHorizontalStatement (hM : MarksStatement) (hI : PathInitialStatement) :
    PathHorizontalStatement := horizontal hM hI

/-- Section 10.4, a vertical stop. -/
theorem pathVerticalStatement (hM : MarksStatement) (hI : PathInitialStatement) :
    PathVerticalStatement := vertical hM hI

end PathStop
end FrankPermutation
end GraphPuzzles
