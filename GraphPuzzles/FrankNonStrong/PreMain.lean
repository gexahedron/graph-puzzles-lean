module

public import GraphPuzzles.FrankNonStrong.PreCuts
public import GraphPuzzles.FrankNonStrong.PreBasic
public import GraphPuzzles.FrankNonStrong.PreReading
public import GraphPuzzles.FrankNonStrong.PreColour
public import GraphPuzzles.FrankNonStrong.PreKempe
public import GraphPuzzles.FrankNonStrong.PreDirect
public import GraphPuzzles.FrankNonStrong.PreCritical
public import GraphPuzzles.FrankNonStrong.PreCensus

@[expose] public section

/-!
# Section 2: the contract theorems of the lane `pre`

Every statement of `StatementsPre.lean` is proved here without hypotheses, except `orderStatement`,
which takes the census `GMRCensus`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

universe u v

/-- **Lemma 2.4(ii)** (`pre:cuts`). Small edge cuts of a snark. -/
theorem cutsStatement : CutsStatement.{u, v} := cuts

/-- **Lemma 2.5** (`pre:strong`). Strong orientations from assignments. -/
theorem strongStatement : StrongStatement.{u, v} := strong

/-- **Lemma 2.6** (`pre:weight`). The weight of a cut with a sole exit. -/
theorem weightStatement : WeightStatement.{u, v} := weight

/-- **Lemma 2.7** (`pre:unit`). Deletability from bounds for the divergence. -/
theorem unitStatement : UnitStatement.{u, v} := unit

/-- **Lemma 2.8** (`pre:zero`). The local test for unit arcs. -/
theorem zeroStatement : ZeroStatement.{u, v} := zero

/-- **Elementary facts on snarks**, used without proof in the paper. -/
theorem snarkBasicStatement : SnarkBasicStatement.{u, v} := snarkBasic

/-- **Readings of a circuit**: marks, reading directions and ranks (Sections 4 and 5). -/
theorem readingStatement : ReadingStatement.{u, v} := reading

/-- **Text before Lemma 2.10.** Colourings of `G - W` with and without terminals. -/
theorem colourRestrictStatement : ColourRestrictStatement.{u, v} := colourRestrict

/-- **Lemma 2.10** (`pre:parity`). The parity of the terminals of one colour. -/
theorem parityStatement : ParityStatement.{u, v} := parity

/-- **Text after Lemma 2.10.** Paths and circuits of two colours, and switches. -/
theorem kempeStatement : KempeStatement.{u, v} := kempe

/-- **Directions of paths and circuits of two colours** (text after Lemma 2.10). -/
theorem kempeDirectStatement : KempeDirectStatement.{u, v} := kempeDirect

/-- **Lemma 2.11** (`pre:critical`). Colourings around a critical edge. -/
theorem criticalEdgeStatement : CriticalEdgeStatement.{u, v} := criticalEdge

/-- **Transfer of the census** (text before (2)) to arbitrary finite types. -/
theorem censusTransferStatement : CensusTransferStatement.{u, v} := censusTransfer

/-- **(2)** (`nh:order`). A counterexample to Theorem 5.1 has at least 38 vertices. -/
theorem orderStatement (census : GMRCensus) : OrderStatement.{u, v} := order census

end Pre
end FrankNonStrong
end GraphPuzzles
