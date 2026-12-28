module

public import GraphPuzzles.BergeFulkersonPermutation.AdjMain
public import GraphPuzzles.BergeFulkersonPermutation.BinMain
public import GraphPuzzles.BergeFulkersonPermutation.BinaryMain
public import GraphPuzzles.BergeFulkersonPermutation.CoverMain
public import GraphPuzzles.BergeFulkersonPermutation.DoubleMain
public import GraphPuzzles.BergeFulkersonPermutation.EndMain
public import GraphPuzzles.BergeFulkersonPermutation.ExtMain
public import GraphPuzzles.BergeFulkersonPermutation.FiveMain
public import GraphPuzzles.BergeFulkersonPermutation.FivePlusMain
public import GraphPuzzles.BergeFulkersonPermutation.FlankMain
public import GraphPuzzles.BergeFulkersonPermutation.FrameMain
public import GraphPuzzles.BergeFulkersonPermutation.GenMain
public import GraphPuzzles.BergeFulkersonPermutation.NoFourMain
public import GraphPuzzles.BergeFulkersonPermutation.NoLowMain
public import GraphPuzzles.BergeFulkersonPermutation.NoLowFourMain
public import GraphPuzzles.BergeFulkersonPermutation.ParityMain
public import GraphPuzzles.BergeFulkersonPermutation.QuadMain
public import GraphPuzzles.BergeFulkersonPermutation.RainMain
public import GraphPuzzles.BergeFulkersonPermutation.RulesMain
public import GraphPuzzles.BergeFulkersonPermutation.RunFiveMain
public import GraphPuzzles.BergeFulkersonPermutation.SmallMain
public import GraphPuzzles.BergeFulkersonPermutation.SsMain
public import GraphPuzzles.BergeFulkersonPermutation.TableMain
public import GraphPuzzles.BergeFulkersonPermutation.ThreeMain
public import GraphPuzzles.BergeFulkersonPermutation.TransferMain
public import GraphPuzzles.BergeFulkersonPermutation.TravMain

@[expose] public section

/-!
# Berge–Fulkerson covers of cycle permutation graphs: assembly

Every statement of `Statements.lean` is proved here without hypotheses. Each theorem applies the
theorem of its part (the modules `<Part>Main.lean`) to the statements proved before it, in the
order of the paper *Graph Puzzles I.2*. The results in the form of the paper are in `Claims.lean`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation

universe u v

/-! ### Sections 2 and 3: the parity test and the extension of a colouring to a trial -/

/-- The boundary expansion: agreement for every pairing of the terminals gives equal parities. -/
theorem transfer : TransferStatement :=
  Transfer.transferStatement

/-- The binary evaluation: binary terminal words are counted by the gap equations. -/
theorem binary : BinaryStatement :=
  Binary.binaryStatement

/-- Four groups, the sum over rainbow words has parity `f(J)`. -/
theorem rainFour : Rain4Statement :=
  Rain.rain4Statement

/-- Four groups, the sum over binary words with prescribed differences has parity `f(J)`. -/
theorem binFour : Bin4Statement :=
  Bin.bin4Statement

/-- Two groups: the rainbow and binary sums agree, and the binary sum is odd across the groups. -/
theorem twoGroup : TwoGroupStatement :=
  Parity.twoGroupStatement

/-- Four groups: the rainbow and binary sums agree, and the binary sum is odd when `m_{AC} = 1`. -/
theorem fourGroup : FourGroupStatement :=
  Parity.fourGroupStatement rainFour binFour

/-- **Lemma 3.1 (parity test).** A mark system passing one of the three tests has a colouring. -/
theorem parity : ParityStatement :=
  Parity.parityStatement transfer binary rainFour binFour

/-- Multiplicities whose mark system passes the parity test form a successful trial. -/
theorem genReal : GenRealStatement :=
  Ext.genRealStatement parity

/-! ### Section 4: frames, the traversal of `H`, and the trials in a frame -/

/-- The calculus of frames holds for rims of odd length. -/
theorem frame : FrameStatement :=
  Frame.frameStatement

/-- The standing conditions, the active vertices and the traversal of `H` for a two-label trial. -/
theorem trav : TravStatement :=
  Trav.travStatement frame

/-- The doubled edges of a two-label trial. -/
theorem dAdj : DAdjStatement :=
  Trav.dAdjStatement frame

/-- Lemma 3.1(a) for a two-label trial: no even path. -/
theorem genZero : GenZeroStatement :=
  Gen.genZeroStatement trav genReal frame

/-- Lemma 3.1(b) for a two-label trial: two even paths with alternating ends. -/
theorem genTwo : GenTwoStatement :=
  Gen.genTwoStatement trav genReal frame

/-- Lemma 3.1(c) for a two-label trial: four even paths whose word passes the test. -/
theorem genFour : GenFourStatement :=
  Gen.genFourStatement trav genReal

/-- **Lemma 4.1.** The adjacent test: `1^{-s} ≺ 0^{s}` for `s` the sign of the step. -/
theorem adj : AdjStatement :=
  Adj.adjStatement frame dAdj genZero genTwo

/-- **Lemma 4.7(i).** Direct contacts: the order of `1` and `ℓ - 1` when `0` and `ℓ` are adjacent
on `V`. -/
theorem direct : DirectStatement :=
  Adj.directStatement frame dAdj genTwo

/-- **Lemmas 4.2 and 4.3.** The three word tests for the trial on `0, ℓ` without doubled edges
inside the block. -/
theorem table : TableStatement :=
  Table.tableStatement frame dAdj genFour

/-- **Lemma 4.3(ii).** The second word test: with one fixed second mark, the other comparison
fails. -/
theorem testTwo : TestTwoStatement :=
  Rules.testTwoStatement frame table

/-- **Lemma 4.3(iii).** The forced order `X ≺ A ≺ B ≺ Y`. -/
theorem forced : ForcedStatement :=
  Rules.forcedStatement frame table

/-- **Lemma 4.5 (the inequalities for a clean trial).** -/
theorem rules : RulesStatement :=
  Rules.rulesStatement frame adj table

/-- **Lemma 4.6.** The second mark of `B` is not the first of the exterior marks. -/
theorem first : FirstStatement :=
  Rules.firstStatement frame adj table

/-! ### Section 5: three consecutive steps -/

/-- Lemma 5.1, the four-label comparison for the order `0, 1, 2, 3` on `V`. -/
theorem fourCmpA : FourCmpAStatement :=
  Quad.fourCmpAStatement genReal frame

/-- Lemma 5.1, the four-label comparison for the order `0, 3, 1, 2` on `V`. -/
theorem fourCmpB : FourCmpBStatement :=
  Quad.fourCmpBStatement genReal frame

/-- The four-label trial with one circuit (proof of Lemma 5.3(ii)), for the order `0, 2, 3, 1` on
`V` with `3⁺ = 1`. -/
theorem fourChain : FourChainStatement :=
  Quad.fourChainStatement genReal frame

/-- **Lemma 5.2 (three steps)** and the contacts at distances two and three. -/
theorem three : ThreeStatement :=
  Three.threeStatement frame fourCmpA adj direct forced rules

/-- **Lemma 5.3 (comparisons across a large pair).** -/
theorem ss : SsStatement :=
  Ss.ssStatement frame dAdj genZero genTwo fourCmpB fourChain adj three

/-- **Lemma 5.4.** The rims have length at least nine. -/
theorem small : SmallStatement :=
  Small.smallStatement frame adj three ss

/-- **Lemma 5.5 (contacts at distance four).** -/
theorem fourContact : FourContactStatement :=
  Small.fourContactStatement frame adj three

/-! ### Section 6: runs -/

/-- **Lemma 6.1 (five steps of one sign).** -/
theorem fivePlus : FivePlusStatement :=
  FivePlus.fivePlusStatement frame trav dAdj genFour adj three ss small fourContact

/-- **Lemma 6.2.** No six consecutive steps of one sign; a run begins with a small pair; no run of
three. -/
theorem runs : RunsStatement :=
  FivePlus.runsStatement frame trav dAdj genFour adj three ss small fourContact

/-- **Lemma 6.3 (no run of five).** -/
theorem runFive : RunFiveStatement :=
  RunFive.runFiveStatement frame dAdj genFour adj direct table three ss small fourContact
    fivePlus

/-! ### Section 7: five consecutive steps -/

/-- **Lemma 7.1 (five steps with contacts).** -/
theorem five : FiveStatement :=
  Five.fiveStatement frame dAdj genTwo genFour adj direct rules three ss small fourContact runs
    runFive

/-! ### Section 8: runs of four -/

/-- **Lemma 8.1 (neighbours of a low).** -/
theorem low : LowStatement :=
  Flank.lowStatement frame adj three small five

/-- **Lemma 8.2 (flanks of a run of four).** -/
theorem flank : FlankStatement :=
  Flank.flankStatement frame dAdj genFour adj three small runs runFive five

/-- **Lemma 8.3**, first and third lines of (17): two comparisons from the three-step trials. -/
theorem outer : OuterStatement :=
  Flank.outerStatement frame dAdj genFour adj testTwo three small runs runFive five

/-- **Lemma 8.4.** A low does not precede a run of four. -/
theorem noLowFour : NoLowFourStatement :=
  NoLowFour.noLowFourStatement frame adj rules three small fourContact runs five low flank outer

/-- **Lemma 8.5.** No three consecutive steps have the same sign. -/
theorem noFour : NoFourStatement :=
  NoFour.noFourStatement frame adj table forced rules three small fourContact runs runFive five
    flank outer noLowFour

/-! ### Section 9: doublets and singletons -/

/-- **Lemma 9.1.** The comparison for three steps `s, -u, -v` with `s > u + v`. -/
theorem shortFirst : ShortFirstStatement :=
  Double.shortFirstStatement frame adj first small

/-- **Lemma 9.2 (two adjacent doublets).** -/
theorem doublets : DoubletsStatement :=
  Double.doubletsStatement frame adj three small fourContact five low flank noFour

/-- **Lemma 9.3.** No contact at distance five; the rule table holds for five steps. -/
theorem noFive : NoFiveStatement :=
  Double.noFiveStatement frame adj rules first three small fourContact five low flank noFour

/-- **Lemma 9.4(ii).** The smaller of two adjacent doublets has doublets on both sides. -/
theorem smallerDoublet : SmallerDoubletStatement :=
  Double.smallerDoubletStatement frame adj rules first three small fourContact five low flank
    noFour

/-- **Lemma 9.4(i).** A singleton between two doublets exceeds each doublet plus the near step of
the other. -/
theorem peak : PeakStatement :=
  Double.peakStatement frame adj rules first three small fourContact five low flank noFour

/-! ### Section 10: the end of the proof -/

/-- **Lemma 10.1.** No low singleton. -/
theorem noLow : NoLowStatement :=
  NoLow.noLowStatement frame adj rules first three small fourContact low flank noFour doublets
    noFive smallerDoublet peak

/-- Lemma 10.2 and the final argument: the standing hypothesis never holds. -/
theorem end_ : EndStatement :=
  End.endStatement frame adj rules three fourContact flank noFour shortFirst doublets noFive
    smallerDoublet peak noLow

/-! ### The theorem -/

/-- Some trial succeeds, for every permutation of odd degree at least three. -/
theorem noAllFail : NoAllFailStatement :=
  Cover.noAllFailStatement end_

/-- **Lemma 2.1.** A successful trial gives the cover with the two distinguished matchings. -/
theorem trialCover : TrialCoverStatement :=
  Cover.trialCoverStatement

/-- **Theorem 1.2 for the model**, rims of odd length: a cover with two matchings of
the stated spoke form. -/
theorem modelOdd : ModelOddStatement :=
  Cover.modelOddStatement end_

/-- Rims of even length: the model has a Berge–Fulkerson cover. -/
theorem modelEven : ModelEvenStatement :=
  Cover.modelEvenStatement

/-- **Theorem 1.1.** A loopless cubic graph with a 2-factor of two induced circuits has a
Berge–Fulkerson cover. -/
theorem display : DisplayStatement.{u, v} :=
  Cover.displayStatement end_

end BergeFulkersonPermutation
end GraphPuzzles
