module

public import GraphPuzzles.FrankNonStrong.RimNear

@[expose] public section

/-!
# The contract theorems of Section 5, first part

Lemmas 5.2–5.10 and 5.15 and Theorem 5.1 of *Graph Puzzles IV.10*. The proofs are in the other
`Rim` files.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-- **Proof of Lemma 5.2**. -/
theorem hamPathFactorStatement (hB : SnarkBasicStatement.{u, v}) :
    HamPathFactorStatement.{u, v} :=
  hamPathFactor_core hB

/-- **Lemma 5.2** (`nh:hampath`). -/
theorem hamPathStatement (hB : SnarkBasicStatement.{u, v}) (hSt : StrongStatement.{u, v})
    (hUn : UnitStatement.{u, v}) (hZ : ZeroStatement.{u, v}) : HamPathStatement.{u, v} :=
  hamPath_core hB hSt hUn hZ

/-- **Lemma 5.3** (`nh:transition`). -/
theorem transitionStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    TransitionStatement.{u, v} :=
  transition_main hB hR hGap hRule

/-- **Lemma 5.4** (`nh:everyrim`). -/
theorem everyRimStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    EveryRimStatement.{u, v} :=
  everyRim_core hB hR hGap hRule

/-- **Lemma 5.5** (`nh:ports`). -/
theorem portsStatement (hB : SnarkBasicStatement.{u, v}) : PortsStatement.{u, v} :=
  ports_core hB

/-- **Lemma 5.6** (`nh:compress`). -/
theorem compressStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    CompressStatement.{u, v} :=
  compress_core hB hR hGap hRule

/-- **Lemma 5.7** (`nh:interval`). -/
theorem intervalStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    IntervalStatement.{u, v} :=
  interval_core hB hR hGap hRule

/-- **Lemma 5.8** (`nh:passage`). -/
theorem passageStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    PassageStatement.{u, v} :=
  passage_core hB hR hGap hRule

/-- **Lemma 5.9** (`nh:reach`). -/
theorem reachStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hOrd : OrderStatement.{u, v}) : ReachStatement.{u, v} :=
  reach_core hB hR hGap hRule hOrd

/-- **Lemma 5.10** (`nh:girth`). -/
theorem girthSixStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hOrd : OrderStatement.{u, v}) : GirthSixStatement.{u, v} :=
  girthSix_core hB hR hGap hRule hOrd

/-- **Lemma 5.15** (`nh:endtypes`). -/
theorem endTypesStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hSt : StrongStatement.{u, v}) (hUn : UnitStatement.{u, v}) (hZ : ZeroStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) : EndTypesStatement.{u, v} :=
  endTypes_core hB hR hSt hUn hZ hGap

/-- **Theorem 5.1** (`thm:nearham`). -/
theorem nearHamStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hOrd : OrderStatement.{u, v}) (hBip : BipStatement.{u, v}) (hFive : NoFiveStatement.{u, v})
    (hLarge : NoLargeStatement.{u, v}) : NearHamStatement.{u, v} :=
  nearHam_core hB hR hGap hRule hOrd hBip hFive hLarge

end Rim
end FrankNonStrong
end GraphPuzzles
