module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite3
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite4
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite5
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite6
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite7
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite8
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite9
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite10
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Finite11

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

set_option maxRecDepth 8000
set_option maxHeartbeats 24000000

theorem finiteGood
    (h3 : ∀ t ∈ finiteBad3, Rejected 3 t)
    (h4 : ∀ t ∈ finiteBad4, Rejected 4 t)
    (h5 : ∀ t ∈ finiteBad5, Rejected 5 t)
    (h6 : ∀ t ∈ finiteBad6, Rejected 6 t)
    (h7 : ∀ t ∈ finiteBad7, Rejected 7 t)
    (h8 : ∀ t ∈ finiteBad8, Rejected 8 t)
    (h9 : ∀ t ∈ finiteBad9, Rejected 9 t)
    (h10 : ∀ t ∈ finiteBad10, Rejected 10 t)
    (h11 : ∀ t ∈ finiteBad11, Rejected 11 t)
    : Good 11 finiteKept11 := by
  have g2 : Good 2 finiteKept2 := good_two
  have g3 := Width3.result g2 h3
  have g4 := Width4.result g3 h4
  have g5 := Width5.result g4 h5
  have g6 := Width6.result g5 h6
  have g7 := Width7.result g6 h7
  have g8 := Width8.result g7 h8
  have g9 := Width9.result g8 h9
  have g10 := Width10.result g9 h10
  have g11 := Width11.result g10 h11
  exact g11

theorem finiteUniform : ∀ r ∈ finiteKept11,
    (first4 r = 1105 ∨ first4 r = 260) ∧ second4 r = first4 r := by
  have hc : (finiteKept11.all fun r =>
      ((first4 r == 1105 || first4 r == 260) && second4 r == first4 r)) = true := by
    decide +kernel
  intro r hr
  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp hc r hr

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
