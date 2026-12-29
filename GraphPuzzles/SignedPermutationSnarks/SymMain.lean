module

public import GraphPuzzles.SignedPermutationSnarks.SymClosed
public import GraphPuzzles.SignedPermutationSnarks.SymBreaks

@[expose] public section

/-!
# Lemma 2.8, changes of the cut form, Lemma 7.1
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Sym

/-- **Lemma 2.8.** -/
theorem symmetryStatement : SymmetryStatement := symmetry

/-- `Closed` does not depend on the cut form. -/
theorem closedSymStatement : ClosedSymStatement := closedSym

/-- **Lemma 7.1**, in the language of strips. -/
theorem breaksSymStatement : BreaksSymStatement := breaksSym

end Sym
end SignedPermutationSnarks
end GraphPuzzles
