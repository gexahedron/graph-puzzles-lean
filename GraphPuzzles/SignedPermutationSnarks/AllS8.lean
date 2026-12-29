module

public import GraphPuzzles.SignedPermutationSnarks.AllS7
public import GraphPuzzles.SignedPermutationSnarks.S8PosMain
public import GraphPuzzles.SignedPermutationSnarks.S8CrsMain
public import GraphPuzzles.SignedPermutationSnarks.S8AdaMain
public import GraphPuzzles.SignedPermutationSnarks.S8QuoMain
public import GraphPuzzles.SignedPermutationSnarks.S8RevMain
public import GraphPuzzles.SignedPermutationSnarks.S8CutMain
public import GraphPuzzles.SignedPermutationSnarks.S8CPaMain
public import GraphPuzzles.SignedPermutationSnarks.S8TstMain
public import GraphPuzzles.SignedPermutationSnarks.S8FstMain
public import GraphPuzzles.SignedPermutationSnarks.S8BitMain
public import GraphPuzzles.SignedPermutationSnarks.S8ThrMain
public import GraphPuzzles.SignedPermutationSnarks.S8JmpMain
public import GraphPuzzles.SignedPermutationSnarks.S8CloMain
public import GraphPuzzles.SignedPermutationSnarks.S8BckMain
public import GraphPuzzles.SignedPermutationSnarks.S8TwoMain
public import GraphPuzzles.SignedPermutationSnarks.S8TreMain
public import GraphPuzzles.SignedPermutationSnarks.S8FinMain
public import GraphPuzzles.SignedPermutationSnarks.S8FndMain
public import GraphPuzzles.SignedPermutationSnarks.S8SecMain
public import GraphPuzzles.SignedPermutationSnarks.S8STeMain

@[expose] public section

/-!
# Signed permutation snarks: Section 8 (doubly odd blocks), without hypotheses

The statements of Section 8 are deduced from one another and from Sections 2–7; the last one is
Proposition 8.1.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace All

theorem s8Pos : S8PosStatement := S8Pos.s8PosStatement

theorem s8Singles : S8SinglesStatement := S8Pos.s8SinglesStatement

theorem s8Join : S8JoinStatement := S8Pos.s8JoinStatement

theorem s8Sum : S8SumStatement := S8Pos.s8SumStatement

theorem s8CoarsePos : S8CoarsePosStatement := S8Crs.s8CoarsePosStatement s8Pos

theorem s8ConstC : S8ConstCStatement := S8Crs.s8ConstCStatement Enc.blockSumStatement

theorem s8Concat : S8ConcatStatement := S8Ada.s8ConcatStatement

theorem s8Max : S8MaxStatement := S8Ada.s8MaxStatement s7Same s7DoublyOdd s7Hyp

theorem s8Adapted : S8AdaptedStatement :=
  S8Ada.s8AdaptedStatement s7Moves s7Block s7DoublyOdd Enc.blockSumStatement

theorem s8QuotB : S8QuotBStatement :=
  S8Quo.s8QuotBStatement Four.fourBStatement compress s8Pos s8Join

theorem s8QuotC : S8QuotCStatement :=
  S8Quo.s8QuotCStatement Four.fourCStatement compress s8Pos s8Join

theorem s8Reverse : S8ReverseStatement := S8Rev.s8ReverseStatement s7Moves s8Adapted s8Pos

theorem s8Cut : S8CutStatement := S8Cut.s8CutStatement s7Moves s8Adapted

theorem s8CutPart : S8CutPartStatement := S8CPa.s8CutPartStatement s8Adapted s8Pos

theorem s8TestFlow : S8TestFlowStatement :=
  S8Tst.s8TestFlowStatement Enc.encodeStatement easyC s8Concat s8Adapted

theorem s8Test : S8TestStatement :=
  S8Tst.s8TestStatement Enc.encodeStatement easyC s8Concat s8Adapted s8QuotC

theorem s8FirstExists : S8FirstExistsStatement :=
  S8Tst.s8FirstExistsStatement Enc.encodeStatement easyC s8Concat s8Adapted s8QuotC s8Singles

theorem s8Sign : S8SignStatement := S8Fst.s8SignStatement s8Pos Enc.blockSumStatement

theorem s8First : S8FirstStatement :=
  S8Fst.s8FirstStatement s7DoublyOdd s8Max s8Adapted s8Cut s8Pos Enc.blockSumStatement

theorem s8Bits : S8BitsStatement :=
  S8Bit.s8BitsStatement s7Same s8Max s8Adapted s8Cut s8CutPart s8Pos s8ConstC
    Enc.blockSumStatement

theorem s8Cross : S8CrossStatement := S8Thr.s8CrossStatement s8Pos s8Join s8Sum

theorem s8Through : S8ThroughStatement :=
  S8Thr.s8ThroughStatement Enc.encodeStatement Four.fourAStatement Enc.blockSumStatement s8Pos
    s8Join s8Sum s8CoarsePos s8QuotB

theorem s8Jumps : S8JumpsStatement :=
  S8Jmp.s8JumpsStatement Enc.encodeStatement s8Pos s8Join s8Sum s8CoarsePos s8QuotB s8Cross

theorem s8Close : S8CloseStatement :=
  S8Clo.s8CloseStatement s7Same s8Adapted s8Cut s8Bits s8Through s8Jumps s8Concat

theorem s8CaseOne : S8CaseOneStatement :=
  S8Clo.s8CaseOneStatement s7Same s8Adapted s8Cut s8Bits s8Through s8Jumps s8Concat

theorem s8Back : S8BackStatement :=
  S8Bck.s8BackStatement s7Same s7Ratio s7DoublyOdd s7Repl s7Hyp s8Adapted s8Reverse s8Pos
    s8ConstC

theorem s8FlipB : S8FlipBStatement := S8Bck.s8FlipBStatement s7Hyp s8Adapted s8Reverse

theorem s8Alternative : S8AlternativeStatement :=
  S8Two.s8AlternativeStatement split Sym.symmetryStatement s8Adapted s8Bits s8Close s8Back

theorem s8CaseTwo : S8CaseTwoStatement :=
  S8Two.s8CaseTwoStatement split Sym.symmetryStatement s7Same s7Hyp s8Max s8Adapted s8Reverse
    s8Bits s8Close s8Back

theorem s8CaseThreeRot : S8CaseThreeRotStatement :=
  S8Tre.s8CaseThreeRotStatement s7Same s7Moves s7PentEven s8Cut s8Bits s8Jumps

theorem s8CaseThree : S8CaseThreeStatement :=
  S8Tre.s8CaseThreeStatement s7Same s7Moves s7Hyp s7PentEven s7PentRows s8Max s8Adapted
    s8Reverse s8Cut s8Bits s8Jumps s8Back s8FlipB

theorem s8Config : S8ConfigStatement :=
  S8Fin.s8ConfigStatement Sym.breaksSymStatement s8CaseOne s8CaseTwo s8CaseThree

theorem s8FindOne : S8FindOneStatement := S8Fnd.s8FindOneStatement s8Adapted s8Reverse s8Pos

theorem s8LastTwo : S8LastTwoStatement :=
  S8Fnd.s8LastTwoStatement s7NoConstant s8Adapted s8First s8Sign s8Pos

theorem s8HatAdapted : S8HatAdaptedStatement :=
  S8Sec.s8HatAdaptedStatement s7Same s7Moves s8Adapted s8Cut

theorem s8Second : S8SecondStatement :=
  S8Sec.s8SecondStatement s7Same s7Moves s8Adapted s8Cut s8CutPart s8First s8Sign s8Join s8Pos
    Enc.blockSumStatement

theorem s8SecondTest : S8SecondTestStatement :=
  S8STe.s8SecondTestStatement s8Pos s8Join s8Sum s8CoarsePos s8ConstC s8Adapted s8Test

/-- Proposition 8.1 (no doubly odd block). -/
theorem blocks : BlocksStatement :=
  S8Fin.blocksStatement Sym.breaksSymStatement s7Same s7Hyp s8Max s8Adapted s8First s8FirstExists
    s8CaseOne s8CaseTwo s8CaseThree s8FindOne s8LastTwo s8HatAdapted s8Second s8SecondTest

end All
end SignedPermutationSnarks
end GraphPuzzles
