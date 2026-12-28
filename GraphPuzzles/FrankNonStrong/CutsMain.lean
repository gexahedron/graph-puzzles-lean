module

public import GraphPuzzles.FrankNonStrong.CutsChoice
public import GraphPuzzles.FrankNonStrong.CutsCenter

@[expose] public section

/-!
# Lane `cuts`: the contract theorems

Lemmas 5.20–5.22 and 5.24–5.29 of *Graph Puzzles IV.10*, each from the statements that its proof
uses. The proofs are in `CutsFive.lean`, `CutsChoice.lean`, `CutsSix.lean` and `CutsCenter.lean`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

universe u v

/-- **Lemma 5.20** (`nh:indep`). No two ports of `A` are adjacent, and no two ports of `B`. -/
theorem indepStatement (hB : SnarkBasicStatement.{u, v}) (h25 : TwentyFiveStatement.{u, v}) :
    IndepStatement.{u, v} := indepProof hB h25

/-- **Lemma 5.21** (`nh:split`). Cyclic 5-edge cuts and 6-edge cuts that split `A` or `B`. -/
theorem splitStatement (hB : SnarkBasicStatement.{u, v}) (hPo : PortsStatement.{u, v})
    (h25 : TwentyFiveStatement.{u, v}) (h6 : GirthSixStatement.{u, v}) :
    SplitStatement.{u, v} := splitProof hB hPo h25 h6

/-- **Lemma 5.22** (`nh:choice`). The choice of the rim. -/
theorem choiceStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hPo : PortsStatement.{u, v}) (h25 : TwentyFiveStatement.{u, v})
    (h6 : GirthSixStatement.{u, v}) (hPa : PassageStatement.{u, v})
    (hRe : RepairStatement.{u, v}) (hHe : HexShoreStatement.{u, v})
    (hSp : SplitStatement.{u, v}) : ChoiceStatement.{u, v} :=
  choiceProof hB hR hPo h25 h6 hPa hRe hHe hSp

/-- **Lemma 5.24** (`nh:nofive`). A counterexample has no cyclic 5-edge cut. -/
theorem noFiveStatement (hR : ReadingStatement.{u, v}) (hE : EveryRimStatement.{u, v})
    (hRG : RimGapsStatement.{u, v}) (hAb : ABipStatement.{u, v})
    (h25 : TwentyFiveStatement.{u, v}) : NoFiveStatement.{u, v} := noFiveProof hR hE hRG hAb h25

/-- **Lemma 5.25** (`nh:sixports`). A shore of a cyclic 6-edge cut has even order and six different
ports. -/
theorem sixPortsStatement (hB : SnarkBasicStatement.{u, v}) (h6 : GirthSixStatement.{u, v})
    (h5 : NoFiveStatement.{u, v}) : SixPortsStatement.{u, v} := sixPortsProof hB h6 h5

/-- **Lemma 5.26** (`nh:bipshore`). Bipartite shores of cyclic 6-edge cuts. -/
theorem bipShoreStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hE : EveryRimStatement.{u, v}) (hRG : RimGapsStatement.{u, v})
    (h5 : NoFiveStatement.{u, v}) (h6 : GirthSixStatement.{u, v}) :
    BipShoreStatement.{u, v} := bipShoreProof hB hR hE hRG h5 h6

/-- **Lemma 5.27** (`nh:eight`). No shore of a cyclic 6-edge cut has eight vertices. -/
theorem eightStatement (hB : SnarkBasicStatement.{u, v}) (hBS : BipShoreStatement.{u, v})
    (h6P : SixPortsStatement.{u, v}) (h6 : GirthSixStatement.{u, v})
    (h5 : NoFiveStatement.{u, v}) : EightStatement.{u, v} := eightProof hB hBS h6P h6 h5

/-- **Lemma 5.28** (`nh:center`). A vertex of a smallest shore that no large cut meets. -/
theorem centerStatement (hB : SnarkBasicStatement.{u, v}) (hO : OrderStatement.{u, v})
    (h6P : SixPortsStatement.{u, v}) (hBS : BipShoreStatement.{u, v})
    (h8 : EightStatement.{u, v}) (h6 : GirthSixStatement.{u, v}) (h5 : NoFiveStatement.{u, v}) :
    CenterStatement.{u, v} := centerProof hB hO h6P hBS h8 h6 h5

/-- **Lemma 5.29** (`nh:nolarge`). A counterexample has no large cut. -/
theorem noLargeStatement (hO : OrderStatement.{u, v}) (hE : EveryRimStatement.{u, v})
    (hBp : BipStatement.{u, v}) (hBS : BipShoreStatement.{u, v}) (hCe : CenterStatement.{u, v})
    (h6 : GirthSixStatement.{u, v}) (h5 : NoFiveStatement.{u, v}) : NoLargeStatement.{u, v} :=
  noLargeProof hO hE hBp hBS hCe h6 h5

end Cuts
end FrankNonStrong
end GraphPuzzles
