module

public import GraphPuzzles.PfaffianPermutation.SEndsComplete
public import GraphPuzzles.PfaffianPermutation.SEndsVector

@[expose] public section

/-!
# Initial states, complete states and position vectors

Five statements of `SearchStatements.lean` on the two searches of Section 4 of
*Graph Puzzles IV.8*, proved without hypotheses.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SEnds

/-- **Section 4.2, initial states of (a).** -/
theorem initAStatement : Search.InitAStatement := initAStatement'

/-- **Section 4.2, initial states of (b).** -/
theorem initBStatement : Search.InitBStatement := initBStatement'

/-- **Complete states.** -/
theorem completeStatement : Search.CompleteStatement := completeStatement'

/-- **Section 4.5, the comparison of position vectors.** -/
theorem vectorStatement : Search.VectorStatement := vectorStatement'

/-- **Section 4.5, the triangles.** -/
theorem equivTriangleStatement : Search.EquivTriangleStatement := equivTriangleStatement'

end SEnds
end PfaffianPermutation
end GraphPuzzles
