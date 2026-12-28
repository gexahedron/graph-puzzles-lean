module

public import GraphPuzzles.FrankNonStrong.StatementsMain
public import GraphPuzzles.FrankNonStrong.PreMain
public import GraphPuzzles.FrankNonStrong.AdjMain
public import GraphPuzzles.FrankNonStrong.OcMain
public import GraphPuzzles.FrankNonStrong.FourMain
public import GraphPuzzles.FrankNonStrong.RimMain
public import GraphPuzzles.FrankNonStrong.FiniteMain
public import GraphPuzzles.FrankNonStrong.RepairMain
public import GraphPuzzles.FrankNonStrong.CutsMain
public import GraphPuzzles.FrankPermutation.Main

@[expose] public section

/-!
# Frank number of non-strong snarks: the proof assembled

Every statement of the statement files is derived here, in the order of the paper's dependencies:
each one is the theorem of its section file applied to statements derived earlier in this file.
Two inputs remain, and a statement carries one of them as a hypothesis exactly when its derivation
uses it:

* `census : GMRCensus`, the census of Goedgebeur, Máčajová and Renders (every snark of girth at
  least five on at most 36 vertices other than the Petersen graph has Frank number two);
* `interval : IntervalSpec.check = true`, the closed computation of Lemma 5.12.

Sections 2, 3, 4, 6 and 7 use neither. In Section 5 the census enters through the bound (2) on the
order, and the computation through Lemma 5.12.

At the end the statements are combined into Theorem 1.2 (`main`), Corollary 1.3 (`corollary`) and
the equivalence with Jaeger's definition of a strong snark (`jaeger`).
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-! ### Level 1: Section 2 (lane `pre`) -/

/-- **Lemma 2.4(ii)** (`pre:cuts`). -/
theorem cutsStatement : CutsStatement.{u, v} := Pre.cutsStatement

/-- **Lemma 2.5** (`pre:strong`). -/
theorem strongStatement : StrongStatement.{u, v} := Pre.strongStatement

/-- **Lemma 2.6** (`pre:weight`). -/
theorem weightStatement : WeightStatement.{u, v} := Pre.weightStatement

/-- **Lemma 2.7** (`pre:unit`). -/
theorem unitStatement : UnitStatement.{u, v} := Pre.unitStatement

/-- **Lemma 2.8** (`pre:zero`). -/
theorem zeroStatement : ZeroStatement.{u, v} := Pre.zeroStatement

/-- **Elementary facts on snarks**, used without proof in the paper. -/
theorem snarkBasicStatement : SnarkBasicStatement.{u, v} := Pre.snarkBasicStatement

/-- **Readings of a circuit**: marks, reading directions and ranks (Sections 4 and 5). -/
theorem readingStatement : ReadingStatement.{u, v} := Pre.readingStatement

/-- **Text before Lemma 2.10.** Colourings of `G - W` with and without terminals. -/
theorem colourRestrictStatement : ColourRestrictStatement.{u, v} := Pre.colourRestrictStatement

/-- **Lemma 2.10** (`pre:parity`). -/
theorem parityStatement : ParityStatement.{u, v} := Pre.parityStatement

/-- **Text after Lemma 2.10.** Paths and circuits of two colours, and switches. -/
theorem kempeStatement : KempeStatement.{u, v} := Pre.kempeStatement

/-- **Directions of paths and circuits of two colours** (text after Lemma 2.10). -/
theorem kempeDirectStatement : KempeDirectStatement.{u, v} := Pre.kempeDirectStatement

/-- **Lemma 2.11** (`pre:critical`). -/
theorem criticalEdgeStatement : CriticalEdgeStatement.{u, v} := Pre.criticalEdgeStatement

/-- **Transfer of the census** (text before (2)) to arbitrary finite types. -/
theorem censusTransferStatement : CensusTransferStatement.{u, v} := Pre.censusTransferStatement

/-- **(2)** (`nh:order`). -/
theorem orderStatement (census : GMRCensus) : OrderStatement.{u, v} := Pre.orderStatement census

/-! ### Level 2: Section 3 and Section 7 (lane `adj`) -/

/-- **Lemma 3.1** (`adj:criterion`). -/
theorem criterionStatement : CriterionStatement.{u, v} :=
  Adj.criterionStatement cutsStatement strongStatement weightStatement kempeStatement
    kempeDirectStatement criticalEdgeStatement

/-- **Lemma 3.2** (`adj:restriction`). -/
theorem restrictionStatement : RestrictionStatement.{u, v} :=
  Adj.restrictionStatement snarkBasicStatement colourRestrictStatement parityStatement
    criticalEdgeStatement

/-- **Lemma 3.3** (`adj:count`). -/
theorem crossingCountStatement : CrossingCountStatement.{u, v} :=
  Adj.crossingCountStatement snarkBasicStatement colourRestrictStatement parityStatement
    kempeStatement criticalEdgeStatement

/-- **Lemma 3.4** (`adj:odd`). -/
theorem oddDistanceStatement : OddDistanceStatement.{u, v} :=
  Adj.oddDistanceStatement snarkBasicStatement colourRestrictStatement parityStatement
    kempeStatement kempeDirectStatement criticalEdgeStatement

/-- **Theorem 3.5** (`thm:adjacent`). -/
theorem adjacentStatement : AdjacentStatement.{u, v} :=
  Adj.adjacentStatement cutsStatement strongStatement weightStatement snarkBasicStatement
    colourRestrictStatement parityStatement kempeStatement kempeDirectStatement
    criticalEdgeStatement

/-- **Lemma 7.1** (`main:twofactor`). -/
theorem twoFactorStatement : TwoFactorStatement.{u, v} :=
  Adj.twoFactorStatement snarkBasicStatement readingStatement colourRestrictStatement
    parityStatement kempeStatement criticalEdgeStatement

/-- **Nedela and Škoviera, Proposition 4.2**, for snarks (Section 1). -/
theorem suppressStatement : SuppressStatement.{u, v} :=
  Adj.suppressStatement snarkBasicStatement criticalEdgeStatement

/-- **Proof of Corollary 1.3**: a snark in one of the classes has a critical edge. -/
theorem classesStatement : ClassesStatement.{u, v} :=
  Adj.classesStatement snarkBasicStatement readingStatement colourRestrictStatement

/-! ### Level 2: Section 4 (lane `oc`) -/

/-- **Lemma 4.2** (`oc:claim`). -/
theorem directionPairStatement : DirectionPairStatement.{u, v} :=
  Oc.directionPairStatement cutsStatement strongStatement unitStatement criticalEdgeStatement

/-- **Lemma 4.3** (`oc:three`). -/
theorem threeNeighboursStatement : ThreeNeighboursStatement.{u, v} :=
  Oc.threeNeighboursStatement cutsStatement strongStatement unitStatement snarkBasicStatement
    criticalEdgeStatement

/-- **Proof of Lemma 4.4, "The assignments"**, with the divergences (1) (`oc:div`). -/
theorem contactAssignStatement : ContactAssignStatement.{u, v} :=
  Oc.contactAssignStatement strongStatement readingStatement

/-- **Lemma 4.4, contact test** (`oc:contact`). -/
theorem contactStatement : ContactStatement.{u, v} :=
  Oc.contactStatement strongStatement unitStatement readingStatement

/-- **Lemma 4.5** (`oc:gaps`). -/
theorem gapsStatement : GapsStatement.{u, v} :=
  Oc.gapsStatement strongStatement unitStatement snarkBasicStatement readingStatement

/-- **Lemma 4.6** (`oc:neighbour`). -/
theorem neighbourStatement : NeighbourStatement.{u, v} :=
  Oc.neighbourStatement strongStatement unitStatement snarkBasicStatement readingStatement

/-- **Lemma 4.7** (`oc:move`). -/
theorem moveStatement : MoveStatement.{u, v} :=
  Oc.moveStatement strongStatement unitStatement snarkBasicStatement readingStatement

/-- **Lemma 4.8, gap rule** (`oc:gaprule`). -/
theorem gapRuleStatement : GapRuleStatement.{u, v} :=
  Oc.gapRuleStatement strongStatement unitStatement snarkBasicStatement readingStatement

/-- **Lemma 4.5 for a rim**. -/
theorem rimGapsStatement : RimGapsStatement.{u, v} :=
  Oc.rimGapsStatement strongStatement unitStatement snarkBasicStatement readingStatement

/-- **Lemma 4.8 for a rim** (Section 5, "Rims and transitions"). -/
theorem rimGapRuleStatement : RimGapRuleStatement.{u, v} :=
  Oc.rimGapRuleStatement strongStatement unitStatement snarkBasicStatement readingStatement

/-- **Theorem 4.1** (`thm:onecrit`). -/
theorem oneCritStatement : OneCritStatement.{u, v} :=
  Oc.oneCritStatement cutsStatement strongStatement unitStatement snarkBasicStatement
    readingStatement criticalEdgeStatement

/-! ### Level 2: Section 6 (lane `fourcut`) -/

/-- **Lemma 6.2** (`fc:lem:shore`). -/
theorem fourShoreStatement : FourShoreStatement.{u, v} :=
  Four.fourShoreStatement cutsStatement snarkBasicStatement

/-- **Lemma 6.3** (`fc:lem:patterns`). -/
theorem patternsStatement : PatternsStatement.{u, v} :=
  Four.patternsStatement colourRestrictStatement parityStatement kempeStatement

/-- **Lemma 6.4** (`fc:lem:separate`). -/
theorem separateStatement : SeparateStatement.{u, v} :=
  Four.separateStatement cutsStatement snarkBasicStatement colourRestrictStatement parityStatement
    fourShoreStatement patternsStatement

/-- **Lemma 6.5** (`fc:lem:sign`). -/
theorem signStatement : SignStatement.{u, v} :=
  Four.signStatement kempeStatement kempeDirectStatement fourShoreStatement patternsStatement

/-- **"Joining the shores"**, with "Two assignments on each shore". -/
theorem joinStatement : JoinStatement.{u, v} :=
  Four.joinStatement kempeStatement kempeDirectStatement fourShoreStatement patternsStatement

/-- **Lemma 6.6** (`fc:lem:favourable`). -/
theorem favourableStatement : FavourableStatement.{u, v} :=
  Four.favourableStatement cutsStatement strongStatement weightStatement snarkBasicStatement
    kempeStatement kempeDirectStatement patternsStatement separateStatement joinStatement

/-- **Theorem 6.1** (`thm:fourcut`). -/
theorem fourCutStatement : FourCutStatement.{u, v} :=
  Four.fourCutStatement cutsStatement strongStatement weightStatement snarkBasicStatement
    kempeStatement kempeDirectStatement patternsStatement separateStatement signStatement
    joinStatement favourableStatement

/-! ### Level 3: Lemmas 5.2–5.10 and 5.15 (lane `rim`) -/

/-- **Proof of Lemma 5.2**. -/
theorem hamPathFactorStatement : HamPathFactorStatement.{u, v} :=
  Rim.hamPathFactorStatement snarkBasicStatement

/-- **Lemma 5.2** (`nh:hampath`). -/
theorem hamPathStatement : HamPathStatement.{u, v} :=
  Rim.hamPathStatement snarkBasicStatement strongStatement unitStatement zeroStatement

/-- **Lemma 5.3** (`nh:transition`). -/
theorem transitionStatement : TransitionStatement.{u, v} :=
  Rim.transitionStatement snarkBasicStatement readingStatement rimGapsStatement rimGapRuleStatement

/-- **Lemma 5.4** (`nh:everyrim`). -/
theorem everyRimStatement : EveryRimStatement.{u, v} :=
  Rim.everyRimStatement snarkBasicStatement readingStatement rimGapsStatement rimGapRuleStatement

/-- **Lemma 5.5** (`nh:ports`). -/
theorem portsStatement : PortsStatement.{u, v} := Rim.portsStatement snarkBasicStatement

/-- **Lemma 5.6** (`nh:compress`). -/
theorem compressStatement : CompressStatement.{u, v} :=
  Rim.compressStatement snarkBasicStatement readingStatement rimGapsStatement rimGapRuleStatement

/-- **Lemma 5.7** (`nh:interval`). -/
theorem intervalStatement : IntervalStatement.{u, v} :=
  Rim.intervalStatement snarkBasicStatement readingStatement rimGapsStatement rimGapRuleStatement

/-- **Lemma 5.8** (`nh:passage`). -/
theorem passageStatement : PassageStatement.{u, v} :=
  Rim.passageStatement snarkBasicStatement readingStatement rimGapsStatement rimGapRuleStatement

/-- **Lemma 5.9** (`nh:reach`). -/
theorem reachStatement (census : GMRCensus) : ReachStatement.{u, v} :=
  Rim.reachStatement snarkBasicStatement readingStatement rimGapsStatement rimGapRuleStatement
    (orderStatement census)

/-- **Lemma 5.10** (`nh:girth`). -/
theorem girthSixStatement (census : GMRCensus) : GirthSixStatement.{u, v} :=
  Rim.girthSixStatement snarkBasicStatement readingStatement rimGapsStatement rimGapRuleStatement
    (orderStatement census)

/-- **Lemma 5.15** (`nh:endtypes`). -/
theorem endTypesStatement : EndTypesStatement.{u, v} :=
  Rim.endTypesStatement snarkBasicStatement readingStatement strongStatement unitStatement
    zeroStatement rimGapsStatement

/-! ### Level 3: Lemmas 5.11 and 5.12 (lane `finite`) -/

/-- **Lemma 5.11** (`nh:count`). -/
theorem blockOrderStatement : BlockOrderStatement := Finite.blockOrderStatement

/-- **Lemma 5.12, finite interval lemma** (`nh:finite`), from the closed computation. -/
theorem finiteStatement (interval : IntervalSpec.check = true) : FiniteStatement :=
  Finite.finiteStatement interval

/-! ### Level 4: Lemmas 5.13 and 5.14 (lane `finite`) -/

/-- **Lemma 5.13** (`nh:states`). -/
theorem statesStatement : StatesStatement.{u, v} :=
  Finite.statesStatement readingStatement parityStatement kempeStatement everyRimStatement
    portsStatement

/-- **Lemma 5.14** (`nh:twentyfive`). -/
theorem twentyFiveStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    TwentyFiveStatement.{u, v} :=
  Finite.twentyFiveStatement snarkBasicStatement readingStatement portsStatement intervalStatement
    (reachStatement census) (girthSixStatement census) (finiteStatement interval) statesStatement

/-! ### Level 4: Lemmas 5.16–5.19 (lane `repair`) -/

/-- **Lemma 5.16, second repair** (`nh:repair`). -/
theorem repairStatement : RepairStatement.{u, v} :=
  Repair.repairStatement strongStatement weightStatement unitStatement zeroStatement
    snarkBasicStatement readingStatement contactAssignStatement rimGapsStatement rimGapRuleStatement
    endTypesStatement

/-- **Lemma 5.17** (`nh:hexomit`). -/
theorem hexOmitStatement : HexOmitStatement.{u, v} :=
  Repair.hexOmitStatement snarkBasicStatement readingStatement rimGapsStatement transitionStatement
    endTypesStatement

/-- **Lemma 5.18** (`nh:hexshore`). -/
theorem hexShoreStatement : HexShoreStatement.{u, v} :=
  Repair.hexShoreStatement snarkBasicStatement readingStatement rimGapsStatement transitionStatement
    hexOmitStatement

/-- **Lemma 5.19** (`nh:bip`). -/
theorem bipStatement : BipStatement.{u, v} :=
  Repair.bipStatement snarkBasicStatement readingStatement rimGapsStatement endTypesStatement
    repairStatement hexShoreStatement

/-! ### Level 5: Lemmas 5.20–5.22 (lane `cuts`) -/

/-- **Lemma 5.20** (`nh:indep`). -/
theorem indepStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    IndepStatement.{u, v} :=
  Cuts.indepStatement snarkBasicStatement (twentyFiveStatement census interval)

/-- **Lemma 5.21** (`nh:split`). -/
theorem splitStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    SplitStatement.{u, v} :=
  Cuts.splitStatement snarkBasicStatement portsStatement (twentyFiveStatement census interval)
    (girthSixStatement census)

/-- **Lemma 5.22** (`nh:choice`). -/
theorem choiceStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    ChoiceStatement.{u, v} :=
  Cuts.choiceStatement snarkBasicStatement readingStatement portsStatement (twentyFiveStatement
    census interval) (girthSixStatement census) passageStatement repairStatement hexShoreStatement
    (splitStatement census interval)

/-! ### Level 6: Lemma 5.23 (lane `repair`) -/

/-- **Lemma 5.23** (`nh:Abip`). -/
theorem aBipStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    ABipStatement.{u, v} :=
  Repair.aBipStatement snarkBasicStatement readingStatement portsStatement intervalStatement
    (indepStatement census interval) (choiceStatement census interval)

/-! ### Level 7: Lemmas 5.24–5.29 (lane `cuts`) -/

/-- **Lemma 5.24** (`nh:nofive`). -/
theorem noFiveStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    NoFiveStatement.{u, v} :=
  Cuts.noFiveStatement readingStatement everyRimStatement rimGapsStatement (aBipStatement census
    interval) (twentyFiveStatement census interval)

/-- **Lemma 5.25** (`nh:sixports`). -/
theorem sixPortsStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    SixPortsStatement.{u, v} :=
  Cuts.sixPortsStatement snarkBasicStatement (girthSixStatement census) (noFiveStatement census
    interval)

/-- **Lemma 5.26** (`nh:bipshore`). -/
theorem bipShoreStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    BipShoreStatement.{u, v} :=
  Cuts.bipShoreStatement snarkBasicStatement readingStatement everyRimStatement rimGapsStatement
    (noFiveStatement census interval) (girthSixStatement census)

/-- **Lemma 5.27** (`nh:eight`). -/
theorem eightStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    EightStatement.{u, v} :=
  Cuts.eightStatement snarkBasicStatement (bipShoreStatement census interval) (sixPortsStatement
    census interval) (girthSixStatement census) (noFiveStatement census interval)

/-- **Lemma 5.28** (`nh:center`). -/
theorem centerStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    CenterStatement.{u, v} :=
  Cuts.centerStatement snarkBasicStatement (orderStatement census) (sixPortsStatement census
    interval) (bipShoreStatement census interval) (eightStatement census interval)
    (girthSixStatement census) (noFiveStatement census interval)

/-- **Lemma 5.29** (`nh:nolarge`). -/
theorem noLargeStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    NoLargeStatement.{u, v} :=
  Cuts.noLargeStatement (orderStatement census) everyRimStatement bipStatement (bipShoreStatement
    census interval) (centerStatement census interval) (girthSixStatement census) (noFiveStatement
    census interval)

/-! ### Level 8: Theorem 5.1 (lane `rim`) -/

/-- **Theorem 5.1** (`thm:nearham`). -/
theorem nearHamStatement (census : GMRCensus) (interval : IntervalSpec.check = true) :
    NearHamStatement.{u, v} :=
  Rim.nearHamStatement snarkBasicStatement readingStatement rimGapsStatement rimGapRuleStatement
    (orderStatement census) bipStatement (noFiveStatement census interval) (noLargeStatement census
    interval)

/-! ### The proof of Theorem 1.2 -/

section Glue

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- A cubic graph with a Frank pair has Frank number two: in a strong orientation of a cubic graph
some edge is not deletable. -/
theorem frankNumber_of_pair (hc : ∀ x, G.degree x = 3) (hV : Nonempty V) (h : HasPair G) :
    FrankNumberEq G 2 := by
  obtain ⟨o₁, o₂, h₁, h₂, h₃⟩ := h
  refine ⟨⟨![o₁, o₂], fun i ↦ ?_, fun e ↦ ?_⟩, fun k hk hcov ↦ ?_⟩
  · fin_cases i
    · exact h₁
    · exact h₂
  · rcases h₃ e with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · obtain ⟨o, hs, hd⟩ := hcov
    obtain ⟨e₀, -⟩ := lower G hc hV o₁ h₁
    obtain ⟨i₀, -⟩ := hd e₀
    obtain ⟨e, he⟩ := lower G hc hV (o i₀) (hs i₀)
    obtain ⟨i, hi⟩ := hd e
    have hii : i = i₀ := by
      apply Fin.ext
      have := i.2
      have := i₀.2
      omega
    exact he (hii ▸ hi)

omit [DecidableEq E] in
/-- "Since `G` is connected and has a critical edge, every edge of `G` is critical" (proof of
Theorem 1.2). -/
theorem critical_of_adjacent (hG : G.IsConnected)
    (hadj : ∀ (e f : E) (i j : Fin 2), G.endAt e i = G.endAt f j → IsCriticalEdge G e →
      IsCriticalEdge G f) (hns : IsNonStrong G) : IsCritical G := by
  classical
  obtain ⟨e₀, he₀⟩ := hns
  let c : V → Bool := fun x ↦ decide (∃ e i, G.endAt e i = x ∧ IsCriticalEdge G e)
  have hc : ∀ f, c (G.endAt f 0) = true ↔ IsCriticalEdge G f := by
    intro f
    simp only [c, decide_eq_true_eq]
    exact ⟨fun ⟨e, i, h, he⟩ ↦ hadj e f i 0 h he, fun h ↦ ⟨f, 0, rfl, h⟩⟩
  have hc' : ∀ f, c (G.endAt f 1) = true ↔ IsCriticalEdge G f := by
    intro f
    simp only [c, decide_eq_true_eq]
    exact ⟨fun ⟨e, i, h, he⟩ ↦ hadj e f i 1 h he, fun h ↦ ⟨f, 1, rfl, h⟩⟩
  have hall := hG c fun f ↦ Bool.eq_iff_iff.2 ((hc f).trans (hc' f).symm)
  intro f
  rw [← hc f, hall (G.endAt f 0) (G.endAt e₀ 0), hc e₀]
  exact he₀

end Glue

/-- **Theorem 1.2**, from Theorems 3.5, 4.1, 5.1 and 6.1. Suppose that `G` has no Frank pair. By
Theorem 3.5 an edge adjacent to a critical edge is critical, so every edge is critical. By
Theorem 6.1 there is no cyclic 4-edge-cut. By Theorem 4.1 there is a circuit through all vertices
but one, and Theorem 5.1 gives a Frank pair. -/
theorem main (census : GMRCensus) (interval : IntervalSpec.check = true) :
    MainStatement.{u, v} := by
  intro V E _ _ _ _ G hG hns hP
  obtain ⟨-, hV, -⟩ := (snarkBasicStatement V E G).2 hG
  refine frankNumber_of_pair hG.cubic hV ?_
  by_contra hno
  have hcr : IsCritical G := critical_of_adjacent hG.connected
    (fun e f i j hij he ↦ by_contra fun hf ↦ hno (adjacentStatement V E G hG e f i j hij he hf))
    hns
  have h5 : NoCyclicCutBelow G 5 := by
    intro X hX
    have h4 := hG.cyclic X hX
    have hne : cutCard G X ≠ 4 := fun h ↦ hno (fourCutStatement V E G hG hcr X hX h)
    omega
  exact hno (nearHamStatement census interval V E G hG h5
    (oneCritStatement V E G hG h5 hns hno) hP)

/-- **Corollary 1.3**, from Theorem 1.2: a snark in one of the five classes is non-strong. -/
theorem corollary (census : GMRCensus) (interval : IntervalSpec.check = true) :
    CorollaryStatement.{u, v} := by
  intro V E _ _ _ _ G hG hP
  have key := fun h ↦ main census interval V E G hG (classesStatement V E G hG h) hP
  refine ⟨?_, ?_, fun h ↦ key (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  · rintro (h | h)
    · exact key (Or.inl h)
    · exact key (Or.inr (Or.inl h))
  · rintro (h | h)
    · exact key (Or.inr (Or.inr (Or.inl h)))
    · exact key (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- The two definitions of a strong snark agree, from Proposition 4.2 of Nedela and Škoviera. -/
theorem jaeger : JaegerStatement.{u, v} := by
  intro V E _ _ _ _ G hG
  constructor
  · rintro ⟨e, he⟩ hs
    obtain ⟨⟨nb, hnb⟩, h⟩ := suppressStatement V E G hG e
    exact hs e nb hnb ((h nb hnb).1 he)
  · intro hs
    by_contra hns
    exact hs fun e nb hnb hcol ↦ hns ⟨e, ((suppressStatement V E G hG e).2 nb hnb).2 hcol⟩

end FrankNonStrong
end GraphPuzzles
