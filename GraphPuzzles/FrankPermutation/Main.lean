module

public import GraphPuzzles.FrankPermutation.FOrientMain
public import GraphPuzzles.FrankPermutation.FCutsMain
public import GraphPuzzles.FrankPermutation.FFlowMain
public import GraphPuzzles.FrankPermutation.FColourDirection
public import GraphPuzzles.FrankPermutation.FColourMain
public import GraphPuzzles.FrankPermutation.FMarksMain
public import GraphPuzzles.FrankPermutation.FMoveMain
public import GraphPuzzles.FrankPermutation.FStepAMain
public import GraphPuzzles.FrankPermutation.FStepBMain
public import GraphPuzzles.FrankPermutation.FTurnMain
public import GraphPuzzles.FrankPermutation.FAddMain
public import GraphPuzzles.FrankPermutation.FShiftMain
public import GraphPuzzles.FrankPermutation.FEndMain
public import GraphPuzzles.FrankPermutation.FBridgeMain
public import GraphPuzzles.FrankPermutation.FAssembleMain
public import GraphPuzzles.FrankPermutation.JLocalMain
public import GraphPuzzles.FrankPermutation.JBlockMain
public import GraphPuzzles.FrankPermutation.JPairMain
public import GraphPuzzles.FrankPermutation.JExtendMain
public import GraphPuzzles.FrankPermutation.JThetaMain
public import GraphPuzzles.FrankPermutation.JApartMain
public import GraphPuzzles.FrankPermutation.JCommonMain
public import GraphPuzzles.FrankPermutation.JEndMain
public import GraphPuzzles.FrankPermutation.SecondMain
public import GraphPuzzles.FrankPermutation.EasyPetersen
public import GraphPuzzles.FrankPermutation.EasyMain
public import GraphPuzzles.FrankPermutation.RuleMain
public import GraphPuzzles.FrankPermutation.ThreeCyc
public import GraphPuzzles.FrankPermutation.ThreeMain
public import GraphPuzzles.FrankPermutation.GridMain
public import GraphPuzzles.FrankPermutation.TurnMain
public import GraphPuzzles.FrankPermutation.WindowMain
public import GraphPuzzles.FrankPermutation.InjectMain
public import GraphPuzzles.FrankPermutation.BalanceMain
public import GraphPuzzles.FrankPermutation.GlobalMain
public import GraphPuzzles.FrankPermutation.ListsMain
public import GraphPuzzles.FrankPermutation.PathInitMain
public import GraphPuzzles.FrankPermutation.PathStopMain
public import GraphPuzzles.FrankPermutation.ChargeMain
public import GraphPuzzles.FrankPermutation.SignsFixMain
public import GraphPuzzles.FrankPermutation.SignsLoopMain
public import GraphPuzzles.FrankPermutation.LocalMain
public import GraphPuzzles.FrankPermutation.UniformMain
public import GraphPuzzles.FrankPermutation.MatchingAssembleMain
public import GraphPuzzles.FrankPermutation.OddnessMain

@[expose] public section

/-!
# Frank number and bipartizing matchings of cycle permutation graphs: assembly

Every statement of `Statements.lean`, `ModelStatements.lean` and the statement files of the two
parts is proved here without hypotheses. Each theorem applies the theorem of its part (the modules
`<Part>Main.lean`) to the statements proved before it, in the order of the paper
*Graph Puzzles IV.9*. The results in the form of the paper are in `Claims.lean`.
-/

namespace GraphPuzzles
namespace FrankPermutation

universe u v u' v'

/-! ### Section 2: orientations, cuts, weights and colourings -/

/-- The first remark of Section 2: strong orientations and deletable edges in terms of exits. -/
theorem strongExit : StrongExitStatement.{u, v} :=
  FOrient.strongExitStatement

/-- Lemma 2.1. -/
theorem deletable : DeletableStatement.{u, v} :=
  FOrient.deletableStatement

/-- Lemma 2.2. -/
theorem cyclicExit : CyclicExitStatement.{u, v} :=
  FOrient.cyclicExitStatement

/-- Lemma 2.3: in a strong orientation of a cubic graph some edge is not deletable. -/
theorem lower : LowerStatement.{u, v} :=
  FOrient.lowerStatement

/-- Lemma 2.4. -/
theorem forestCut : ForestCutStatement.{u, v} :=
  FCuts.forestCutStatement

/-- Lemma 2.5. -/
theorem modelCuts : ModelCutsStatement :=
  FCuts.modelCutsStatement

/-- The identities for weights and divergences before Lemma 2.6. -/
theorem outWeight : OutWeightStatement.{u, v} :=
  FFlow.outWeightStatement

/-- Lemma 2.6, (i) and (iii). -/
theorem flow : FlowStatement.{u, v} :=
  FFlow.flowStatement strongExit

/-- Lemma 2.7. -/
theorem weights : WeightsStatement :=
  FFlow.weightsStatement

/-- The local test for an arc of weight one, from the proof of Lemma 3.2. -/
theorem unitLocal : UnitLocalStatement.{u, v} :=
  FFlow.unitLocalStatement

/-- Every edge set has a direction with divergence at most one in absolute value at every vertex. -/
theorem direction : DirectionStatement.{u, v} :=
  FColour.directionStatement

/-- Lemma 2.8. -/
theorem colour : ColourStatement.{u, v} :=
  FColour.colourStatement outWeight flow weights

/-- Lemma 2.9. -/
theorem snarkModel : SnarkModelStatement :=
  FColour.snarkModelStatement

/-! ### The transfer between a graph with a display and the model -/

/-- Frank pairs and Frank covers are carried by an isomorphism. -/
theorem pairIso : PairIsoStatement.{u, v, u', v'} :=
  FBridge.pairIsoStatement

/-- Colourability is carried by an isomorphism. -/
theorem colourIso : ColourIsoStatement.{u, v, u', v'} :=
  FBridge.colourIsoStatement

/-- Matchings, bipartitions and odd components correspond under an isomorphism. -/
theorem matchingIso : MatchingIsoStatement.{u, v, u', v'} :=
  FBridge.matchingIsoStatement

/-- Admissible signed pairs are carried by an isomorphism. -/
theorem signedIso : SignedIsoStatement.{u, v, u', v'} :=
  FBridge.signedIsoStatement

/-- A simple cubic graph with a display is a model with rims of length at least three. -/
theorem displayModel : DisplayModelStatement.{u, v} :=
  FBridge.displayModelStatement

/-! ### Section 3: the root spoke and two marks -/

/-- The elementary facts on `P, Q, S, J, K` at the beginning of Section 3. -/
theorem rootSets : RootSetsStatement :=
  FMove.rootSetsStatement

/-- Lemma 3.1. -/
theorem odd : OddStatement :=
  FMove.oddStatement

/-- Lemma 3.2 in the case `ya, bz ∈ Q`. -/
theorem twoMarksQ : TwoMarksQStatement :=
  FMarks.twoMarksQStatement strongExit cyclicExit modelCuts outWeight flow direction
    rootSets odd

/-- Lemma 3.2. -/
theorem twoMarks : TwoMarksStatement :=
  FMove.twoMarksStatement twoMarksQ

/-- Lemma 3.3. -/
theorem block : BlockStatement :=
  FMove.blockStatement twoMarksQ colour direction modelCuts

/-- Lemma 3.4 in the form used in Sections 4 and 5. -/
theorem parity : ParityStatement :=
  FMove.parityStatement twoMarksQ colour modelCuts

/-- Lemma 3.4. -/
theorem hamiltonParity : HamiltonParityStatement :=
  FMove.hamiltonParityStatement twoMarksQ colour modelCuts

/-! ### Section 4: orders, turns and two successive steps -/

/-- Reversing or exchanging the rims changes neither the graph nor the standing assumption. -/
theorem turnGraph : TurnGraphStatement :=
  FTurn.turnGraphStatement pairIso

/-- The table (6) of the turns. -/
theorem turnTable : TurnTableStatement :=
  FTurn.turnTableStatement

/-- The range (5) of the displacements. -/
theorem range : RangeStatement :=
  FTurn.rangeStatement

/-- Lemma 4.1. -/
theorem one : OneStatement :=
  FAdd.oneStatement parity

/-- Lemma 4.2. -/
theorem even : EvenStatement :=
  FTurn.evenStatement pairIso one

/-- The assignments and the unit arcs in the proof of Lemma 4.3. -/
theorem stepUnit : StepUnitStatement :=
  FStepA.stepUnitStatement strongExit cyclicExit modelCuts outWeight flow unitLocal

/-- Lemma 4.3. -/
theorem twoStep : TwoStepStatement :=
  FStepB.twoStepStatement stepUnit strongExit cyclicExit modelCuts outWeight

/-! ### Section 5: added spokes, and Theorem 1.2 -/

/-- Lemma 5.1. -/
theorem pivot : PivotStatement :=
  FAdd.pivotStatement parity range

/-- Lemma 5.2. -/
theorem shift : ShiftStatement :=
  FShift.shiftStatement parity range

/-- Lemma 5.3. -/
theorem last : LastStatement :=
  FShift.lastStatement range

/-- Proposition 5.4. -/
theorem standingPair : StandingPairStatement :=
  FEnd.standingPairStatement block twoStep turnGraph turnTable even pivot shift last

/-- Theorem 1.2 for the model. -/
theorem modelFrank : ModelFrankStatement :=
  FEnd.modelFrankStatement block twoStep turnGraph turnTable even pivot shift last snarkModel
    colour modelCuts

/-- **Theorem 1.2.** -/
theorem frank : FrankStatement.{u, v} :=
  FAssemble.frankStatement modelFrank lower pairIso displayModel

/-! ### Section 7: reductions for Theorem 1.4 -/

/-- Lemma 7.1. -/
theorem second : SecondStatement.{u, v} :=
  Second.secondStatement

/-- Lemma 7.3. -/
theorem elementary : ElementaryStatement :=
  Easy.elementaryStatement

/-- **Theorem 1.4**, the exception. -/
theorem petersenMatching : PetersenMatchingStatement :=
  Easy.petersenMatchingStatement

/-- Lemma 7.4. -/
theorem rule : RuleStatement :=
  Rule.ruleStatement

/-- The successor permutations of the rims are single cycles. -/
theorem cyc : CycStatement :=
  Three.cycStatement

/-- Lemma 7.5. -/
theorem three : ThreeStatement :=
  Three.threeStatement rule

/-- Lemma 7.6. -/
theorem normal : NormalStatement :=
  Three.normalStatement

/-! ### Sections 8 and 9: grids, and a usable step -/

/-- Lemma 8.2. -/
theorem grid : GridStatement :=
  Grid.gridStatement

/-- Section 8.1, quarter-turns: the numerical part. -/
theorem turnValid : TurnValidStatement :=
  Turn.turnValidStatement

/-- Section 8.1: a quarter-turn of a grid is a grid. -/
theorem turnGrid : TurnGridStatement :=
  Turn.turnGridStatement

/-- The marks of the path are marks of the grid. -/
theorem marks : MarksStatement :=
  Turn.marksStatement

/-- Section 9.2: the involutions of the windows. -/
theorem window : WindowStatement :=
  Window.windowStatement

/-- Lemma 9.2. -/
theorem injection : InjectionStatement :=
  Inject.injectionStatement window turnValid

/-- Lemma 9.3. -/
theorem balance : BalanceStatement :=
  Balance.balanceStatement window turnValid

/-- Proposition 9.1. -/
theorem global : GlobalStatement :=
  Global.globalStatement injection balance turnValid marks

/-! ### Sections 10 and 11: the path of a usable step and its signs -/

/-- Lemma 8.3 for the marks of the path. -/
theorem lists : ListsStatement :=
  Lists.listsStatement marks

/-- Section 10.2, the initial path. -/
theorem pathInitial : PathInitialStatement :=
  PathInit.pathInitialStatement marks

/-- Section 10.3, a horizontal stop. -/
theorem pathHorizontal : PathHorizontalStatement :=
  PathStop.pathHorizontalStatement marks pathInitial

/-- Section 10.4, a vertical stop. -/
theorem pathVertical : PathVerticalStatement :=
  PathStop.pathVerticalStatement marks pathInitial

/-- Lemma 11.1. -/
theorem charge : ChargeStatement :=
  Charge.chargeStatement

/-- Section 11.5, the conclusion. -/
theorem loop : LoopStatement :=
  Charge.loopStatement

/-- Section 11.2: case (iii) with `Φ(N) = N`. -/
theorem signsFixed : SignsFixedStatement :=
  SignsFix.signsFixedStatement

/-- Sections 11.3 and 11.4 in case (ii). -/
theorem signsTwo : SignsTwoStatement :=
  SignsFix.signsTwoStatement charge

/-- Sections 11.3 to 11.5 in case (i). -/
theorem signsOne : SignsOneStatement :=
  SignsLoop.signsOneStatement charge loop

/-- Sections 11.3 to 11.5 in the trimmed case. -/
theorem signsTrimmed : SignsTrimmedStatement :=
  SignsLoop.signsTrimmedStatement charge loop

/-- Proposition 10.1. -/
theorem «local» : LocalStatement :=
  Local.localStatement rule lists pathInitial pathHorizontal pathVertical signsOne signsTwo
    signsFixed signsTrimmed

/-! ### Section 12: Theorem 1.4 and Corollary 1.5 -/

/-- Lemma 12.1. -/
theorem uniform : UniformStatement :=
  Uniform.uniformStatement rule

/-- Theorem 1.4 for the model. -/
theorem modelMatching : ModelMatchingStatement :=
  MatchingAssemble.modelMatchingStatement second elementary cyc three normal grid turnGrid
    global «local» uniform

/-- Corollary 1.5 for the model. -/
theorem modelOddness : ModelOddnessStatement :=
  Oddness.modelOddnessStatement modelMatching

/-- **Theorem 1.4**, existence. -/
theorem matching : MatchingStatement.{u, v} :=
  FAssemble.matchingStatement modelMatching matchingIso displayModel

/-- **Corollary 1.5.** -/
theorem oddness : OddnessStatement.{u, v} :=
  FAssemble.oddnessStatement modelOddness matchingIso colourIso displayModel

/-! ### Section 13: Theorem 1.7 and Corollary 1.8 -/

/-- The construction of a signed pair at the beginning of Section 13.1. -/
theorem signedPair : SignedPairStatement.{u, v} :=
  JLocal.signedPairStatement direction

/-- Lemma 13.1. -/
theorem jointLocal : JointLocalStatement.{u, v} :=
  JLocal.jointLocalStatement strongExit outWeight

/-- Lemma 13.2. -/
theorem jointCuts : JointCutsStatement.{u, v} :=
  JLocal.jointCutsStatement outWeight

/-- Lemma 13.3. -/
theorem intervals : IntervalsStatement :=
  JBlock.intervalsStatement modelCuts

/-- A common interval can be brought to the end of both rims by rotating them. -/
theorem blockNormal : BlockNormalStatement :=
  JBlock.blockNormalStatement

/-- Lemma 13.4. -/
theorem noSplit : NoSplitStatement :=
  JBlock.noSplitStatement

/-- Lemma 13.5. -/
theorem reducedSnark : ReducedSnarkStatement :=
  JBlock.reducedSnarkStatement

/-- Every signed pair of the reduced graph extends: the construction in the proof of Lemma 13.6. -/
theorem extendPair : ExtendPairStatement :=
  JPair.extendPairStatement direction

/-- Lemma 13.6. -/
theorem extend : ExtendStatement :=
  JExtend.extendStatement extendPair noSplit intervals jointLocal jointCuts outWeight

/-- Lemma 13.7. -/
theorem twoCuts : TwoCutsStatement :=
  JTheta.twoCutsStatement intervals

/-- Lemma 13.8. -/
theorem threePaths : ThreePathsStatement :=
  JTheta.threePathsStatement intervals signedPair jointCuts twoCuts

/-- Lemma 13.9, four distinct end labels. -/
theorem petersenApart : PetersenApartStatement :=
  JApart.petersenApartStatement

/-- Lemma 13.9, a common end label. -/
theorem petersenCommon : PetersenCommonStatement :=
  JCommon.petersenCommonStatement

/-- Theorem 1.7 for the model. -/
theorem modelJoint : ModelJointStatement :=
  JEnd.modelJointStatement modelMatching snarkModel intervals blockNormal reducedSnark signedPair
    jointCuts extend threePaths petersenApart petersenCommon colourIso signedIso

/-- **Theorem 1.7.** -/
theorem joint : JointStatement.{u, v} :=
  FAssemble.jointStatement modelJoint colourIso signedIso displayModel

/-- **Corollary 1.8.** -/
theorem jointCorollary : JointCorollaryStatement.{u, v} :=
  FAssemble.jointCorollaryStatement jointLocal

end FrankPermutation
end GraphPuzzles
