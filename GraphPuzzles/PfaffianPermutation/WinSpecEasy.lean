module

public import GraphPuzzles.PfaffianPermutation.WinSpecBase

@[expose] public section

/-!
# Executable specification, part 2: the computation of Lemma 5.2
-/

namespace GraphPuzzles.PfaffianPermutation.WinSpec

/-- The row `B` of `H_{9a}`. -/
def H9a : List Nat := [0, 4, 1, 7, 2, 6, 3, 8, 5]

/-- The row `B` of `H_{13}`. -/
def H13 : List Nat := [0, 10, 1, 12, 3, 11, 5, 9, 7, 4, 6, 2, 8]

/-- The colouring for `H_{9a}`. -/
def colouring9a : Colouring where
  spokes := [3, 3, 2, 2, 3, 3, 2, 1, 3]
  linksA := [2, 1, 3, 1, 2, 1, 3, 2, 1]
  linksB := [2, 1, 2, 3, 1, 3, 1, 2, 1]

/-- The colouring for `H_{13}`. -/
def colouring13 : Colouring where
  spokes := [3, 3, 2, 1, 1, 2, 3, 1, 1, 3, 3, 1, 2]
  linksA := [2, 1, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 1]
  linksB := [1, 2, 1, 3, 2, 3, 1, 2, 3, 2, 1, 3, 2]

/-- The window graph of length four, from the windows `W3` and `W4` of lengths three and four: it
passes its check, and for each nontrivial component some colour is absent from the links of the
gaps of the labels of its states. -/
def easyFrom (H : List Nat) (c : Colouring) (W3 W4 : List Win) : Bool :=
  let G := mkGraph W3 W4
  G.ok W4 && (classes G G.all).all fun cls ↦ c.misses H.length (classGaps H.length G cls)

/-- The computation of Lemma 5.2 for one arrangement. -/
def easy (H : List Nat) (c : Colouring) : Bool :=
  c.proper H && easyFrom H c (windows H 2) (windows H 3)

/-- Lemma 5.2 for `H_{9a}`. -/
def easy9a : Bool := easy H9a colouring9a

/-- Lemma 5.2 for `H_{13}`. -/
def easy13 : Bool := easy H13 colouring13

end GraphPuzzles.PfaffianPermutation.WinSpec
