module

public import GraphPuzzles.PfaffianPermutation.SearchSpec
open GraphPuzzles.PfaffianPermutation

/-- Prints the two closed computations of Section 4. -/
public def main : IO Unit := do
  IO.println s!"Search.checkA = {Search.checkA}"
  IO.println s!"Search.checkB = {Search.checkB}"
