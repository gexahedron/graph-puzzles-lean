module

public import GraphPuzzles.FrankNonStrong.OcCover

@[expose] public section

/-! # Section 4: one critical edge in a cyclically 5-edge-connected snark

The contract theorems of the lane `oc`. Each takes only statements of Section 2 as hypotheses. -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

universe u v

/-- **Lemma 4.2** (`oc:claim`). A `(p, r)`-direction with `η(p) = -1` and `ε(r) = 1` gives a Frank
pair. -/
theorem directionPairStatement (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hunit : UnitStatement.{u, v}) (hcrit : CriticalEdgeStatement.{u, v}) :
    DirectionPairStatement.{u, v} :=
  directionPair hcuts hstrong hunit hcrit

/-- **Lemma 4.3** (`oc:three`). A critical edge `uv` gives a 2-factor of `G - u` whose only odd
circuit contains the neighbours of `u`. -/
theorem threeNeighboursStatement (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hunit : UnitStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hcrit : CriticalEdgeStatement.{u, v}) : ThreeNeighboursStatement.{u, v} :=
  threeNeighbours hbasic hcrit (directionPairStatement hcuts hstrong hunit hcrit)

/-- **Proof of Lemma 4.4, "The assignments"**, with the divergences (1) (`oc:div`). -/
theorem contactAssignStatement (hstrong : StrongStatement.{u, v})
    (hread : ReadingStatement.{u, v}) : ContactAssignStatement.{u, v} :=
  contactAssign hstrong hread

/-- **Lemma 4.4, contact test** (`oc:contact`). -/
theorem contactStatement (hstrong : StrongStatement.{u, v}) (hunit : UnitStatement.{u, v})
    (hread : ReadingStatement.{u, v}) : ContactStatement.{u, v} :=
  contact hstrong hunit hread

/-- **Lemma 4.5** (`oc:gaps`). The gaps have odd length at least three. -/
theorem gapsStatement (hstrong : StrongStatement.{u, v}) (hunit : UnitStatement.{u, v})
    (hbasic : SnarkBasicStatement.{u, v}) (hread : ReadingStatement.{u, v}) :
    GapsStatement.{u, v} :=
  gaps hbasic hread (contactStatement hstrong hunit hread)

/-- **Lemma 4.6** (`oc:neighbour`). -/
theorem neighbourStatement (hstrong : StrongStatement.{u, v}) (hunit : UnitStatement.{u, v})
    (hbasic : SnarkBasicStatement.{u, v}) (hread : ReadingStatement.{u, v}) :
    NeighbourStatement.{u, v} :=
  neighbour hread (contactStatement hstrong hunit hread)
    (gapsStatement hstrong hunit hbasic hread)

/-- **Lemma 4.7** (`oc:move`). -/
theorem moveStatement (hstrong : StrongStatement.{u, v}) (hunit : UnitStatement.{u, v})
    (hbasic : SnarkBasicStatement.{u, v}) (hread : ReadingStatement.{u, v}) :
    MoveStatement.{u, v} :=
  move hread (gapsStatement hstrong hunit hbasic hread)
    (neighbourStatement hstrong hunit hbasic hread)

/-- **Lemma 4.8, gap rule** (`oc:gaprule`). -/
theorem gapRuleStatement (hstrong : StrongStatement.{u, v}) (hunit : UnitStatement.{u, v})
    (hbasic : SnarkBasicStatement.{u, v}) (hread : ReadingStatement.{u, v}) :
    GapRuleStatement.{u, v} :=
  gapRule hread (gapsStatement hstrong hunit hbasic hread)
    (neighbourStatement hstrong hunit hbasic hread) (moveStatement hstrong hunit hbasic hread)

/-- **Lemma 4.5 for a rim**. -/
theorem rimGapsStatement (hstrong : StrongStatement.{u, v}) (hunit : UnitStatement.{u, v})
    (hbasic : SnarkBasicStatement.{u, v}) (hread : ReadingStatement.{u, v}) :
    RimGapsStatement.{u, v} :=
  rimGaps hbasic (gapsStatement hstrong hunit hbasic hread)

/-- **Lemma 4.8 for a rim** (Section 5, "Rims and transitions"). -/
theorem rimGapRuleStatement (hstrong : StrongStatement.{u, v}) (hunit : UnitStatement.{u, v})
    (hbasic : SnarkBasicStatement.{u, v}) (hread : ReadingStatement.{u, v}) :
    RimGapRuleStatement.{u, v} :=
  rimGapRule hbasic (gapRuleStatement hstrong hunit hbasic hread)

/-- **Theorem 4.1** (`thm:onecrit`). A cyclically 5-edge-connected snark with a critical edge and
without a Frank pair has a circuit through all vertices but one. -/
theorem oneCritStatement (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hunit : UnitStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hread : ReadingStatement.{u, v}) (hcrit : CriticalEdgeStatement.{u, v}) :
    OneCritStatement.{u, v} :=
  oneCrit hbasic hread (threeNeighboursStatement hcuts hstrong hunit hbasic hcrit)
    (gapRuleStatement hstrong hunit hbasic hread)

end Oc
end FrankNonStrong
end GraphPuzzles
