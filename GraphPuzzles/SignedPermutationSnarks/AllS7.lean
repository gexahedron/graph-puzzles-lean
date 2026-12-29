module

public import GraphPuzzles.SignedPermutationSnarks.AllS2to5
public import GraphPuzzles.SignedPermutationSnarks.S7CutMain
public import GraphPuzzles.SignedPermutationSnarks.S7RatMain
public import GraphPuzzles.SignedPermutationSnarks.S7RepMain
public import GraphPuzzles.SignedPermutationSnarks.S7StdMain
public import GraphPuzzles.SignedPermutationSnarks.S7ConMain
public import GraphPuzzles.SignedPermutationSnarks.S7PentMain
public import GraphPuzzles.SignedPermutationSnarks.S7RowMain
public import GraphPuzzles.SignedPermutationSnarks.S7ExpMain
public import GraphPuzzles.SignedPermutationSnarks.S7FinMain

@[expose] public section

/-!
# Signed permutation snarks: Section 7 (induction on the length), without hypotheses

The statements of Section 7 are deduced from one another; the last two are the base of the
induction (Lemma 7.2) and the reduction lemma (Lemma 7.6).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace All

theorem s7Same : S7SameStatement :=
  S7Cut.s7SameStatement Sym.closedSymStatement Sym.breaksSymStatement

theorem s7Moves : S7MovesStatement := S7Cut.s7MovesStatement

theorem s7Block : S7BlockStatement := S7Cut.s7BlockStatement

theorem s7Ratio : S7RatioStatement := S7Rat.s7RatioStatement

theorem s7DoublyOdd : S7DoublyOddStatement := S7Rat.s7DoublyOddStatement s7Same s7Block

theorem s7Repl : S7ReplStatement := S7Rep.s7ReplStatement s7Same s7Block s7Ratio

theorem s7Hyp : S7HypStatement := S7Rep.s7HypStatement s7Same s7Block s7Ratio s7DoublyOdd

theorem s7StandardA : S7StandardAStatement :=
  S7Std.s7StandardAStatement Glue.glueStatement easyA easyB

theorem s7StandardB : S7StandardBStatement := S7Std.s7StandardBStatement

theorem s7StandardC : S7StandardCStatement := S7Std.s7StandardCStatement

theorem s7Footprint : S7FootprintStatement :=
  S7Con.s7FootprintStatement s7Same s7Repl s7StandardB

theorem s7NoConstant : S7NoConstantStatement :=
  S7Con.s7NoConstantStatement s7Same s7Repl s7StandardC

theorem s7Array : S7ArrayStatement := S7Pent.s7ArrayStatement

theorem s7PentOdd : S7PentOddStatement := S7Pent.s7PentOddStatement

theorem s7PentEven : S7PentEvenStatement := S7Pent.s7PentEvenStatement

theorem s7PentRows : S7PentRowsStatement := S7Row.s7PentRowsStatement

theorem s7OddQuad : S7OddQuadStatement :=
  S7Row.s7OddQuadStatement Enc.encodeStatement Enc.blockSumStatement Four.fourCStatement
    Enc.altStatement Enc.posStatement oddThrough

theorem s7ExpandOdd : S7ExpandOddStatement :=
  S7Exp.s7ExpandOddStatement s7Same s7Moves s7PentOdd s7PentRows s7OddQuad

theorem s7ExpandEven : S7ExpandEvenStatement :=
  S7Exp.s7ExpandEvenStatement s7Same s7Moves s7PentEven s7PentRows easyB

/-- Lemma 7.2 (the base of the induction). -/
theorem base : BaseStatement := S7Fin.baseStatement

/-- Lemma 7.6 (reduction when a standard replacement has more than one break). -/
theorem reduce : ReduceStatement :=
  S7Fin.reduceStatement Sym.breaksSymStatement s7Same s7StandardA s7ExpandOdd s7ExpandEven

end All
end SignedPermutationSnarks
end GraphPuzzles
