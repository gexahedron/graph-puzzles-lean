module

public import GraphPuzzles.FrankNonStrong.FiniteCheck
public import GraphPuzzles.FrankNonStrong.FiniteShore
public import GraphPuzzles.FrankNonStrong.FiniteTwentyFive

@[expose] public section

/-!
# Lemmas 5.11–5.14: the contract theorems of the lane `finite`

In namespace `GraphPuzzles.FrankNonStrong.Finite`:
* `blockOrderStatement` (`FiniteOrder.lean`), without hypotheses;
* `finiteStatement` (`FiniteCheck.lean`), from `IntervalSpec.check = true`;
* `statesStatement` (`FiniteShore.lean`);
* `twentyFiveStatement` (`FiniteTwentyFive.lean`).
-/
