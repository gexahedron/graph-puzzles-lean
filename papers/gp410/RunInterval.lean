module

public import GraphPuzzles.FrankNonStrong.IntervalSpec
open GraphPuzzles.FrankNonStrong

/-- Prints the closed computation of Lemma 5.12. -/
public def main : IO Unit := do
  IO.println s!"IntervalSpec.check = {IntervalSpec.check}"
