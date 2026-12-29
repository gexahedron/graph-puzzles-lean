module

public import GraphPuzzles.SignedPermutationSnarks.AllS7
public import GraphPuzzles.SignedPermutationSnarks.S9ArcMain
public import GraphPuzzles.SignedPermutationSnarks.S9BalMain
public import GraphPuzzles.SignedPermutationSnarks.S9BitMain
public import GraphPuzzles.SignedPermutationSnarks.S9BlkMain
public import GraphPuzzles.SignedPermutationSnarks.S9BndMain
public import GraphPuzzles.SignedPermutationSnarks.S9CIMain
public import GraphPuzzles.SignedPermutationSnarks.S9CntMain
public import GraphPuzzles.SignedPermutationSnarks.S9FailMain
public import GraphPuzzles.SignedPermutationSnarks.S9NeedMain
public import GraphPuzzles.SignedPermutationSnarks.S9PMMain
public import GraphPuzzles.SignedPermutationSnarks.S9RnkMain
public import GraphPuzzles.SignedPermutationSnarks.S9RunMain
public import GraphPuzzles.SignedPermutationSnarks.S9SglMain
public import GraphPuzzles.SignedPermutationSnarks.S9TEMain
public import GraphPuzzles.SignedPermutationSnarks.S9TRMain
public import GraphPuzzles.SignedPermutationSnarks.S9ThrMain
public import GraphPuzzles.SignedPermutationSnarks.S9TutMain

@[expose] public section

/-!
# Signed permutation snarks: Section 9 (tests and failed tests), without hypotheses

The statements of Section 9 are deduced from one another and from Sections 2–7.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace All

theorem s9BreakBit : S9BreakBitStatement := S9Bit.s9BreakBitStatement

theorem s9Normalise : S9NormaliseStatement := S9Bit.s9NormaliseStatement

theorem s9BitSym : S9BitSymStatement := S9Bit.s9BitSymStatement

theorem s9ThreeBits : S9ThreeBitsStatement := S9Bit.s9ThreeBitsStatement

theorem s9Balance : S9BalanceStatement :=
  S9Bal.s9BalanceStatement Sym.closedSymStatement s9BitSym

theorem s9NeedOutside : S9NeedOutsideStatement := S9Need.s9NeedOutsideStatement s7StandardB

theorem s9NeedNoConstant : S9NeedNoConstantStatement :=
  S9Need.s9NeedNoConstantStatement s7NoConstant

theorem s9PrimitiveA : S9PrimitiveAStatement :=
  S9CI.s9PrimitiveAStatement Glue.intervalBlockStatement

theorem s9PrimitiveB : S9PrimitiveBStatement := S9CI.s9PrimitiveBStatement s9NeedOutside

theorem s9NoInterval : S9NoIntervalStatement :=
  S9CI.s9NoIntervalStatement Glue.intervalBlockStatement s9NeedOutside

theorem s9ThreeA : S9ThreeAStatement :=
  S9Thr.s9ThreeAStatement Glue.intervalBlockStatement Sym.breaksSymStatement s9NeedNoConstant
    s9BreakBit

theorem s9ThreeB : S9ThreeBStatement :=
  S9Thr.s9ThreeBStatement s9BreakBit s9PrimitiveA s9PrimitiveB

theorem s9Arc : S9ArcStatement := S9Arc.s9ArcStatement s9BreakBit

theorem s9TestGood : S9TestGoodStatement := S9Arc.s9TestGoodStatement s9BreakBit s9Normalise

theorem s9Even : S9EvenStatement := S9Arc.s9EvenStatement

theorem s9MatchBits : S9MatchBitsStatement := S9PM.s9MatchBitsStatement

theorem s9TestR : S9TestRStatement := S9TR.s9TestRStatement s9Balance s9MatchBits s9TestGood

theorem s9TestE : S9TestEStatement :=
  S9TE.s9TestEStatement s9Balance s9MatchBits s9TestGood s9Arc

theorem s9TestFlow : S9TestFlowStatement :=
  S9TE.s9TestFlowStatement s9Balance s9MatchBits s9TestGood s9Arc s9TestR s9NoInterval

theorem s9Tutte : S9TutteStatement := S9Tut.s9TutteStatement

theorem s9Count : S9CountStatement := S9Cnt.s9CountStatement

theorem s9Cost : S9CostStatement := S9Cnt.s9CostStatement

theorem s9CostBound : S9CostBoundStatement := S9Bnd.s9CostBoundStatement s9Cost

theorem s9BigComp : S9BigCompStatement := S9Bnd.s9BigCompStatement s9Cost

theorem s9NoBlock : S9NoBlockStatement := S9Blk.s9NoBlockStatement s9NoInterval s9ThreeB

theorem s9NotAllSingle : S9NotAllSingleStatement :=
  S9Sgl.s9NotAllSingleStatement s9BreakBit s9NoInterval s9Arc s9TestGood

/-- Lemma 9.11 (the structure of a failed test). -/
theorem s9Failed : S9FailedStatement :=
  S9Fail.s9FailedStatement s9Tutte s9Count s9CostBound s9BigComp s9NoBlock s9NotAllSingle
    s9TestGood s9Even s9NoInterval

theorem s9Runs : S9RunsStatement := S9Run.s9RunsStatement s9Cost

theorem s9Rank : S9RankStatement := S9Rnk.s9RankStatement

end All
end SignedPermutationSnarks
end GraphPuzzles
