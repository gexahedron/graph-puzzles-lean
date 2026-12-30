module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finish
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness3
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness4
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness5
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness6
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness7
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness8
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness9
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness10
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Witness11

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

/-- Every window in a putative counterexample has one of the retained codes. -/
theorem windows : Good 11 finiteKept11 :=
  finiteGood certified3.rejected certified4.rejected certified5.rejected
    certified6.rejected certified7.rejected certified8.rejected
    certified9.rejected certified10.rejected certified11.rejected

/-- Some two-label trial on the prescribed first rim succeeds. -/
theorem selection : Selection := selection_of_windows windows finiteUniform

/-- In particular, it is impossible that every two-label trial fails. -/
theorem noTwoHyp {n : ℕ} (F : Frame n) : ¬ TwoHyp F := by
  intro h
  obtain ⟨i,l,hl,lt,hs⟩ := selection n F.π h.1 h.2.1
  exact h.2.2 i l hl lt hs

/-- The selected trial yields a cover with the two prescribed singletons. -/
theorem model : TwoModelStatement := twoModel_of_selection selection

universe u v

/-- The first two matchings each have one spoke for either chosen rim. -/
theorem oddDisplay : TwoDisplayStatement.{u,v} := twoDisplay_of_selection selection

/-- A cover exists for any display, including even rims. -/
theorem allDisplays : DisplayStatement.{u,v} := display_of_selection selection

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
