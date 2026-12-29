module

public import GraphPuzzles.SignedPermutationSnarks.AllS9
public import GraphPuzzles.SignedPermutationSnarks.S11BasMain
public import GraphPuzzles.SignedPermutationSnarks.S11GraMain
public import GraphPuzzles.SignedPermutationSnarks.S11RunMain
public import GraphPuzzles.SignedPermutationSnarks.S11TwiMain
public import GraphPuzzles.SignedPermutationSnarks.S11FewMain
public import GraphPuzzles.SignedPermutationSnarks.S11OneMain
public import GraphPuzzles.SignedPermutationSnarks.S11StpMain
public import GraphPuzzles.SignedPermutationSnarks.S11StqMain
public import GraphPuzzles.SignedPermutationSnarks.S11SixMain
public import GraphPuzzles.SignedPermutationSnarks.S11ExiMain
public import GraphPuzzles.SignedPermutationSnarks.S11ParMain
public import GraphPuzzles.SignedPermutationSnarks.S11SidMain
public import GraphPuzzles.SignedPermutationSnarks.S11TwoMain
public import GraphPuzzles.SignedPermutationSnarks.S11MovMain
public import GraphPuzzles.SignedPermutationSnarks.S11CycMain
public import GraphPuzzles.SignedPermutationSnarks.S11ForMain
public import GraphPuzzles.SignedPermutationSnarks.S11FloMain
public import GraphPuzzles.SignedPermutationSnarks.S11FinMain

@[expose] public section

/-!
# Signed permutation snarks: Section 11 (at least five breaks)

The statements of Section 11 are deduced from one another and from Section 9. The only input from
Section 10 is the description of the shores of failed tests (Lemmas 10.5 and 10.6); it enters
through `S11BaseStatement`, so the last two theorems of this file take that description as their
hypothesis. `Main.lean` supplies it.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace All

theorem s11Neighbour : S11NeighbourStatement := S11Gra.s11NeighbourStatement

theorem s11Switch : S11SwitchStatement := S11Gra.s11SwitchStatement s9BreakBit

theorem s11Uncross : S11UncrossStatement := S11Gra.s11UncrossStatement

theorem s11Runs : S11RunsStatement := S11Run.s11RunsStatement

theorem s11Twice : S11TwiceStatement := S11Twi.s11TwiceStatement s11Neighbour

theorem s11PartsThree : S11PartsThreeStatement := S11Twi.s11PartsThreeStatement

theorem s11Few : S11FewStatement := S11Few.s11FewStatement s11Switch

theorem s11Max : S11MaxStatement := S11Few.s11MaxStatement

theorem s11MoveA : S11MoveAStatement := S11Few.s11MoveAStatement s11Switch s11Neighbour

theorem s11CaseOne : S11CaseOneStatement :=
  S11One.s11CaseOneStatement s11Few s11Switch s11Neighbour

theorem s11StepOne : S11StepOneStatement := S11Stp.s11StepOneStatement s11Uncross

theorem s11StepTwo : S11StepTwoStatement :=
  S11Stp.s11StepTwoStatement s11Uncross s11Max s11Neighbour

theorem s11StepThree : S11StepThreeStatement :=
  S11Stp.s11StepThreeStatement s11Uncross s11Max s11Neighbour

theorem s11StepFour : S11StepFourStatement :=
  S11Stq.s11StepFourStatement s11StepOne s11StepTwo s11Neighbour

theorem s11StepFive : S11StepFiveStatement :=
  S11Stq.s11StepFiveStatement s11StepThree s11Twice s11Neighbour

theorem s11StepSix : S11StepSixStatement := S11Six.s11StepSixStatement s11Runs s11Neighbour

theorem s11StepSeven : S11StepSevenStatement :=
  S11Exi.s11StepSevenStatement s11StepOne s11StepTwo s11StepFour s11StepFive s11StepSix
    s11Neighbour

/-- Lemma 11.4 (a state exists). -/
theorem s11State : S11StateStatement :=
  S11Exi.s11StateStatement s11CaseOne s11StepOne s11StepTwo s11StepFour s11StepFive s11StepSix
    s11Neighbour

theorem s11Parts : S11PartsStatement := S11Par.s11PartsStatement s11Neighbour

theorem s11Side : S11SideStatement :=
  S11Sid.s11SideStatement s11PartsThree s11Runs s11Few s11Neighbour

theorem s11NotBoth : S11NotBothStatement := S11Two.s11NotBothStatement

theorem s11OneTwo : S11OneTwoStatement := S11Two.s11OneTwoStatement s11Parts s11MoveA s11Neighbour

theorem s11BitsVD : S11BitsVDStatement := S11Two.s11BitsVDStatement

theorem s11Contra : S11ContraStatement :=
  S11Mov.s11ContraStatement s11Twice s11PartsThree s11Few s11Parts s11Neighbour

/-- Lemma 11.5 (the moves of a state). -/
theorem s11Move : S11MoveStatement :=
  S11Mov.s11MoveStatement s11Twice s11PartsThree s11Few s11MoveA s11Parts s11Side s11NotBoth
    s11OneTwo s11BitsVD s11Neighbour

theorem s11Shift : S11ShiftStatement := S11Cyc.s11ShiftStatement s11Few s11Switch s11Neighbour

theorem s11Cycle : S11CycleStatement := S11Cyc.s11CycleStatement s11Few s11Switch s11Neighbour

theorem s11TwoStep : S11TwoStepStatement := S11For.s11TwoStepStatement s11Few s11Neighbour

/-- Lemma 11.6 (the display is forced). -/
theorem s11Forced : S11ForcedStatement :=
  S11For.s11ForcedStatement s11Cycle s11Few s11Neighbour s9BreakBit

theorem s11Seq : S11SeqStatement := S11Flo.s11SeqStatement

theorem s11Dir : S11DirStatement := S11Flo.s11DirStatement

theorem s11Balance : S11BalanceStatement := S11Flo.s11BalanceStatement

/-- The flow on the forced display of length at least `7`. -/
theorem s11Flow : S11FlowStatement := S11Flo.s11FlowStatement s9Balance

/-- The standing facts of Section 11, from the description of the shores (Lemmas 10.5, 10.6). -/
theorem s11BaseOfNeed (hB : S11NeedBoundaryStatement) (hT : S11NeedTightStatement)
    (hK : S11NeedBitsStatement) (hR : S11NeedShoreRStatement) (hE : S11NeedShoreEStatement) :
    S11BaseStatement :=
  S11Bas.s11BaseStatement hB hT hK hR hE s9NoInterval

/-- Proposition 11.1, from the standing facts of Section 11. -/
theorem fiveOfBase (hBase : S11BaseStatement) : FiveStatement :=
  S11Fin.fiveStatement hBase s11State s11Move s11Forced s11Flow s9TestFlow

end All
end SignedPermutationSnarks
end GraphPuzzles
