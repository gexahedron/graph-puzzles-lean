module

public import GraphPuzzles.SignedPermutationSnarks.AllS9
public import GraphPuzzles.SignedPermutationSnarks.S10LsaMain
public import GraphPuzzles.SignedPermutationSnarks.S10LsbMain
public import GraphPuzzles.SignedPermutationSnarks.S10LscMain
public import GraphPuzzles.SignedPermutationSnarks.S10OpnMain
public import GraphPuzzles.SignedPermutationSnarks.S10ShfMain
public import GraphPuzzles.SignedPermutationSnarks.S10AgeMain
public import GraphPuzzles.SignedPermutationSnarks.S10BgeMain
public import GraphPuzzles.SignedPermutationSnarks.S10RnkMain
public import GraphPuzzles.SignedPermutationSnarks.S10ParMain
public import GraphPuzzles.SignedPermutationSnarks.S10WstMain
public import GraphPuzzles.SignedPermutationSnarks.S10TrnMain
public import GraphPuzzles.SignedPermutationSnarks.S10BitMain
public import GraphPuzzles.SignedPermutationSnarks.S10ThrMain
public import GraphPuzzles.SignedPermutationSnarks.S10CntMain
public import GraphPuzzles.SignedPermutationSnarks.S10SetMain
public import GraphPuzzles.SignedPermutationSnarks.S10CflMain
public import GraphPuzzles.SignedPermutationSnarks.S10CzzMain
public import GraphPuzzles.SignedPermutationSnarks.S10CtaMain
public import GraphPuzzles.SignedPermutationSnarks.S10CtbMain
public import GraphPuzzles.SignedPermutationSnarks.S10CtcMain
public import GraphPuzzles.SignedPermutationSnarks.S10CjaMain
public import GraphPuzzles.SignedPermutationSnarks.S10CjbMain
public import GraphPuzzles.SignedPermutationSnarks.S10CjcMain
public import GraphPuzzles.SignedPermutationSnarks.S10FinMain

@[expose] public section

/-!
# Signed permutation snarks: Section 10 (three breaks; shores of failed tests), without hypotheses

The statements of Section 10 are deduced from one another and from Section 9. The first part
ends with Proposition 10.3, the second with Lemmas 10.5 and 10.6.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace All

theorem s10Rev : S10RevStatement := S10Lsa.s10RevStatement

theorem s10Cross : S10CrossStatement := S10Lsa.s10CrossStatement

theorem s10TwoArcs : S10TwoArcsStatement := S10Lsb.s10TwoArcsStatement s10Cross s10Rev

theorem s10EraseArc : S10EraseArcStatement := S10Lsb.s10EraseArcStatement s10Cross s10Rev

theorem s10ArcPos : S10ArcPosStatement := S10Lsc.s10ArcPosStatement

theorem s10First : S10FirstStatement := S10Lsc.s10FirstStatement

theorem s10Open : S10OpenStatement :=
  S10Opn.s10OpenStatement s9Failed s9Runs s9TestGood s9NoInterval

/-- Lemma 10.1. -/
theorem s10Shift : S10ShiftStatement := S10Shf.s10ShiftStatement s9Arc s9Runs s9Rank

theorem s10AGeo : S10AGeoStatement := S10Age.s10AGeoStatement s10Rev s10TwoArcs

theorem s10BGeo : S10BGeoStatement := S10Bge.s10BGeoStatement s9Arc s10TwoArcs

/-- Lemma 10.2. -/
theorem s10Arcs : S10ArcsStatement := S10Rnk.s10ArcsStatement s9Rank

theorem s10ArcsR : S10ArcsRStatement := S10Rnk.s10ArcsRStatement s9Rank s10AGeo

theorem s10Parity : S10ParityStatement := S10Par.s10ParityStatement s9Arc s10Arcs

theorem s10ThreeW : S10ThreeWStatement :=
  S10Wst.s10ThreeWStatement s10Shift s10AGeo s10BGeo s10Arcs s10Parity s10Rev

theorem s10Trans : S10TransStatement :=
  S10Trn.s10TransStatement s9ThreeA s9BreakBit s10Cross s10Rev

theorem s10BitRun : S10BitRunStatement := S10Bit.s10BitRunStatement s9BreakBit

/-- Proposition 10.3 (exactly three breaks). -/
theorem three : ThreeStatement :=
  S10Thr.threeStatement s9ThreeBits s9TestGood s9TestFlow s10Open s10Shift s10ArcsR s10BGeo
    s10ThreeW s10Trans s10BitRun s10ArcPos

theorem s10Bd : S10BdStatement := S10Cnt.s10BdStatement s10Cross

theorem s10BreakBound : S10BreakBoundStatement :=
  S10Cnt.s10BreakBoundStatement s9BreakBit s10Cross

theorem s10Tight : S10TightStatement := S10Set.s10TightStatement s10Bd s10Cross s10Rev

theorem s10Case1 : S10Case1Statement :=
  S10Cfl.s10Case1Statement s9Arc s9TestGood s10Bd s10Cross s10Rev s10TwoArcs

theorem s10Case2 : S10Case2Statement :=
  S10Czz.s10Case2Statement s10Shift s10AGeo s10BGeo s10Bd s10Cross s10Rev

theorem s10Case3 : S10Case3Statement :=
  S10Cta.s10Case3Statement s10Shift s10AGeo s10BGeo s10ArcsR s10Bd s10Cross s10Rev

theorem s10Case3II : S10Case3IIStatement :=
  S10Ctb.s10Case3IIStatement s10Shift s10BGeo s10Parity s10BreakBound s10Cross

theorem s10Case3III : S10Case3IIIStatement :=
  S10Ctc.s10Case3IIIStatement s10Shift s10AGeo s10BGeo s10Arcs s10ArcsR s10First s10Rev

theorem s10Case4J : S10Case4JStatement :=
  S10Cja.s10Case4JStatement s10AGeo s10BGeo s10Arcs s10EraseArc

theorem s10Case4 : S10Case4Statement :=
  S10Cjb.s10Case4Statement s10Case4J s10Shift s10AGeo s10BGeo s10Arcs s10ArcsR s10TwoArcs
    s10First s10Bd s10BreakBound s10Cross s10Rev

theorem s10Case4C : S10Case4CStatement :=
  S10Cjc.s10Case4CStatement s10Case4J s10Shift s10AGeo s10BGeo s10ArcsR s10TwoArcs s10First
    s10Bd s10BreakBound s10Cross s10Rev

/-- Lemma 10.5. -/
theorem s10Sets : S10SetsStatement := S10Fin.s10SetsStatement s9NoInterval s10Tight

/-- Lemma 10.6. -/
theorem s10Shore : S10ShoreStatement :=
  S10Fin.s10ShoreStatement s9NoInterval s9TestGood s10Open s10Case1 s10Case2 s10Case3 s10Case3II
    s10Case3III s10Case4 s10Case4C

end All
end SignedPermutationSnarks
end GraphPuzzles
