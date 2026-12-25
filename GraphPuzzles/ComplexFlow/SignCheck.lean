module

public import GraphPuzzles.ComplexFlow.PetersenData

@[expose] public section

/-!
# Steps 2 and 3 of Lemma 2.1 as a finite check

A *sign pattern* `σ : Fin 10 → Bool` records, for each vertex `c` with neighbours
`nb c 0, nb c 1, nb c 2`, whether the turns along `nb c 0 → c → nb c 1` (and hence, by the sign
rule, along the cyclic successors) are positive.  The turn along `x → c → y` is then positive
exactly when `(x, y)` is a cyclic successor pair and `σ c`, or a cyclic predecessor pair and
`¬ σ c`.

Step 1 of Lemma 2.1 (proved analytically in `Step1.lean`) says that no pentagon has exactly one
or exactly four positive turns.  Steps 2 and 3 of the paper deduce from this alone that some
automorphism of the Petersen graph carries the paper's five cycles (the nine-cycle, the three
pentagons and the hexagon) onto cycles all of whose turns are positive.  This is a statement
about the `1024` sign patterns, and we check it by kernel evaluation.
-/

namespace GraphPuzzles.ComplexFlow

/-- Whether `(x, y)` is a cyclic successor pair of neighbours of `c`. -/
def succPair (x c y : Fin 10) : Bool :=
  (x == nb c 0 && y == nb c 1) || (x == nb c 1 && y == nb c 2) || (x == nb c 2 && y == nb c 0)

/-- The sign of the turn along `x → c → y` determined by a sign pattern. -/
def turnPos (σ : Fin 10 → Bool) (x c y : Fin 10) : Bool :=
  if succPair x c y then σ c else !σ c

/-- A vertex list read as a function on positions. -/
def toFun {n : ℕ} (l : List (Fin 10)) (k : Fin n) : Fin 10 := l.getD k 0

/-- The twelve pentagons, as functions `Fin 5 → Fin 10`. -/
def pentF : List (Fin 5 → Fin 10) := pentagons.map toFun

/-- The nine-cycle `u₀ v₀ w₀ u₁ v₁ w₁ u₂ v₂ w₂` of Lemma 2.1. -/
def nineC : Fin 9 → Fin 10 := ![1, 2, 3, 4, 9, 7, 5, 8, 6]
/-- The pentagon `u₀ w₂ v₁ u₁ s`. -/
def pentA : Fin 5 → Fin 10 := ![1, 6, 9, 4, 0]
/-- The pentagon `u₁ w₀ v₂ u₂ s`. -/
def pentB : Fin 5 → Fin 10 := ![4, 3, 8, 5, 0]
/-- The pentagon `u₂ w₁ v₀ u₀ s`. -/
def pentC : Fin 5 → Fin 10 := ![5, 7, 2, 1, 0]
/-- The hexagon `v₀ w₁ v₁ w₂ v₂ w₀`. -/
def hexC : Fin 6 → Fin 10 := ![2, 7, 9, 6, 8, 3]

/-- The turns along a closed walk: the triples `(prev, cur, next)`. -/
def triplesOf {n : ℕ} [NeZero n] (cyc : Fin n → Fin 10) : List (Fin 10 × Fin 10 × Fin 10) :=
  (List.finRange n).map fun k => (cyc (k - 1), cyc k, cyc (k + 1))

/-- No pentagon may have exactly one or exactly four positive turns. -/
def noSplit5 (b : Fin 5 → Bool) : Bool :=
  ((List.finRange 5).filter b).length != 1 && ((List.finRange 5).filter b).length != 4

/-- The sign condition of Step 1 on one pentagon. -/
def pentOK (σ : Fin 10 → Bool) (P : Fin 5 → Fin 10) : Bool :=
  noSplit5 fun k => turnPos σ (P (k - 1)) (P k) (P (k + 1))

/-- Conclusion of Step 1: no pentagon has exactly one or exactly four positive turns. -/
def noSplit (σ : Fin 10 → Bool) : Bool := pentF.all (pentOK σ)

/-- The thirty turns along the paper's five cycles. -/
def stdTriples : List (Fin 10 × Fin 10 × Fin 10) :=
  triplesOf nineC ++ triplesOf pentA ++ triplesOf pentB ++ triplesOf pentC ++ triplesOf hexC

/-- All turns along the images of the paper's five cycles under `π` are positive. -/
def goodAut (σ : Fin 10 → Bool) (π : Fin 10 → Fin 10) : Bool :=
  stdTriples.all fun t => turnPos σ (π t.1) (π t.2.1) (π t.2.2)

/-- The finite check on an explicit pattern. -/
def signCheck (σ : Fin 10 → Bool) : Bool :=
  !noSplit σ || auts.any (goodAut σ)

set_option maxRecDepth 100000 in
theorem signCheck_all_bools : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    signCheck ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true := by
  decide +kernel

end GraphPuzzles.ComplexFlow
