module

public import GraphPuzzles.FrankNonStrong.RepairCut
public import GraphPuzzles.FrankNonStrong.RepairHexShore
public import GraphPuzzles.FrankNonStrong.RepairBipMain
public import GraphPuzzles.FrankNonStrong.RepairABip

@[expose] public section

/-!
# The second repair: the contract theorems of the lane

Lemmas 5.16–5.19 and 5.23 of *Graph Puzzles IV.10*, each from the statements it uses.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

universe u v

/-- **Lemma 5.16, second repair** (`nh:repair`). -/
theorem repairStatement (hStr : StrongStatement.{u, v}) (hW : WeightStatement.{u, v})
    (hU : UnitStatement.{u, v}) (hZ : ZeroStatement.{u, v}) (hB : SnarkBasicStatement.{u, v})
    (hR : ReadingStatement.{u, v}) (hCon : ContactAssignStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hEnd : EndTypesStatement.{u, v}) : RepairStatement.{u, v} :=
  repair hStr hW hU hZ hB hR hCon hGaps hRule hEnd

/-- **Lemma 5.17** (`nh:hexomit`). -/
theorem hexOmitStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hTr : TransitionStatement.{u, v})
    (hEnd : EndTypesStatement.{u, v}) : HexOmitStatement.{u, v} :=
  hexOmit hB hR hGaps hTr hEnd

/-- **Lemma 5.18** (`nh:hexshore`). It uses Lemma 5.17. -/
theorem hexShoreStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hTr : TransitionStatement.{u, v})
    (hHex : HexOmitStatement.{u, v}) : HexShoreStatement.{u, v} :=
  hexShore hB hR hGaps hTr hHex

/-- **Lemma 5.19** (`nh:bip`). It uses Lemmas 5.16 and 5.18. -/
theorem bipStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hEnd : EndTypesStatement.{u, v})
    (hRep : RepairStatement.{u, v}) (hHex : HexShoreStatement.{u, v}) : BipStatement.{u, v} :=
  bip hB hR hGaps hEnd hRep hHex

/-- **Lemma 5.23** (`nh:Abip`). -/
theorem aBipStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hPorts : PortsStatement.{u, v}) (hInt : IntervalStatement.{u, v})
    (hInd : IndepStatement.{u, v}) (hCh : ChoiceStatement.{u, v}) : ABipStatement.{u, v} :=
  aBip hB hR hPorts hInt hInd hCh

end Repair
end FrankNonStrong
end GraphPuzzles
