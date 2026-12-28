module

public import GraphPuzzles.PfaffianPermutation.WinSpecEasy
public import GraphPuzzles.PfaffianPermutation.WinSpecRecords
open GraphPuzzles.PfaffianPermutation

/-- Prints the three closed computations of Sections 5, 6 and 9. -/
public def main : IO Unit := do
  IO.println s!"WinSpec.easy9a = {WinSpec.easy9a}"
  IO.println s!"WinSpec.easy13 = {WinSpec.easy13}"
  IO.println s!"WinSpec.records = {WinSpec.records}"
