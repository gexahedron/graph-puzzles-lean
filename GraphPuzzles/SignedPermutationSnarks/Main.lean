module

public import GraphPuzzles.SignedPermutationSnarks.AllS6
public import GraphPuzzles.SignedPermutationSnarks.AllS8
public import GraphPuzzles.SignedPermutationSnarks.AllS10
public import GraphPuzzles.SignedPermutationSnarks.AllS11
public import GraphPuzzles.SignedPermutationSnarks.S11NeeMain
public import GraphPuzzles.SignedPermutationSnarks.PNMain
public import GraphPuzzles.SignedPermutationSnarks.AsmMain

@[expose] public section

/-!
# Signed permutation snarks: the theorems

The statements of `Statements.lean` and `StatementsInduction.lean` that carry the results of
*Graph Puzzles V.8*, with no hypotheses left. `AllS2to5.lean` and `AllS6.lean` … `AllS11.lean`
deduce the statements of the individual sections from one another; this file puts the sections
together: Proposition 2.6 by induction on the length (Sections 7–11), and then Theorems 1.2 and
1.4 and Corollary 1.3 from the three propositions of Section 2.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Sections 7–11 -/

/-- **Lemma 7.2.** -/
theorem baseStatement : BaseStatement := All.base

/-- **Lemma 7.6.** -/
theorem reduceStatement : ReduceStatement := All.reduce

/-- **Proposition 8.1.** -/
theorem blocksStatement : BlocksStatement := All.blocks

/-- **Proposition 10.3.** -/
theorem threeStatement : ThreeStatement := All.three

/-- The standing facts of Section 11, from Lemmas 10.5 and 10.6. -/
theorem s11BaseStatement : S11BaseStatement :=
  All.s11BaseOfNeed (S11Nee.s11NeedBoundaryStatement All.s10Sets)
    (S11Nee.s11NeedTightStatement All.s10Sets) (S11Nee.s11NeedBitsStatement All.s10Sets)
    (S11Nee.s11NeedShoreRStatement All.s10Shore) (S11Nee.s11NeedShoreEStatement All.s10Shore)

/-- **Proposition 11.1.** -/
theorem fiveStatement : FiveStatement := All.fiveOfBase s11BaseStatement

/-! ## Section 2: the three propositions and the lifting lemma -/

/-- **Proposition 2.4** (both rims negative). -/
theorem nnStatement : NNStatement := All.nn

/-- **Proposition 2.5** (both rims positive). -/
theorem ppStatement : PPStatement := All.pp

/-- **Proposition 2.6** (`C_A` positive, `C_B` negative). -/
theorem pnStatement : PNStatement :=
  PN.pnStatement baseStatement reduceStatement blocksStatement threeStatement fiveStatement
    Sym.breaksSymStatement

/-- **Lemma 2.7.** -/
theorem liftStatement : LiftStatement := All.lift

/-! ## Section 1: the theorems -/

/-- **Theorem 1.2.** -/
theorem mainStatement : MainStatement :=
  Asm.mainStatement Rims.rimsStatement CutF.cutFormStatement All.modelAdmissible
    Tr.isoFlowStatement Tr.intFlowStatement Tr.isoInvStatement Cur.currentsStatement
    Col.modelColourStatement Col.structBStatement Pet.modelPetersenStatement ppStatement
    pnStatement nnStatement liftStatement Sym.closedSymStatement Sym.breaksSymStatement

/-- **Theorem 1.4.** -/
theorem c5Statement : C5Statement :=
  Asm.c5Statement Rims.rimsStatement CutF.cutFormStatement All.modelAdmissible
    Tr.isoFlowStatement Tr.intFlowStatement Tr.isoInvStatement Cur.currentsStatement
    Cyc.modelCyc5Statement Pet.modelPetersenStatement ppStatement pnStatement nnStatement
    liftStatement Sym.closedSymStatement Sym.breaksSymStatement

/-- **Corollary 1.3.** Its hypothesis, inside `GapStatement`, is `KMPetersenStatement`. -/
theorem gapStatement : GapStatement := Asm.gapStatement mainStatement Tr.isoFlowStatement

end SignedPermutationSnarks
end GraphPuzzles
