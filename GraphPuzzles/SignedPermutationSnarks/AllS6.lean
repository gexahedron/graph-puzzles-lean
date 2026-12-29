module

public import GraphPuzzles.SignedPermutationSnarks.AllS2to5
public import GraphPuzzles.SignedPermutationSnarks.S6RotMain
public import GraphPuzzles.SignedPermutationSnarks.S6IntMain
public import GraphPuzzles.SignedPermutationSnarks.S6LiftMain
public import GraphPuzzles.SignedPermutationSnarks.S6ColMain
public import GraphPuzzles.SignedPermutationSnarks.S6BasMain
public import GraphPuzzles.SignedPermutationSnarks.S6TstMain
public import GraphPuzzles.SignedPermutationSnarks.S6HalAMain
public import GraphPuzzles.SignedPermutationSnarks.S6HalBMain
public import GraphPuzzles.SignedPermutationSnarks.S6PorMain
public import GraphPuzzles.SignedPermutationSnarks.S6FstMain
public import GraphPuzzles.SignedPermutationSnarks.S6SndMain
public import GraphPuzzles.SignedPermutationSnarks.S6OdaMain
public import GraphPuzzles.SignedPermutationSnarks.S6OdbMain
public import GraphPuzzles.SignedPermutationSnarks.S6TabMain
public import GraphPuzzles.SignedPermutationSnarks.S6OmtMain
public import GraphPuzzles.SignedPermutationSnarks.S6NNaMain
public import GraphPuzzles.SignedPermutationSnarks.S6NNbMain
public import GraphPuzzles.SignedPermutationSnarks.S6CCMain
public import GraphPuzzles.SignedPermutationSnarks.S6NCMain
public import GraphPuzzles.SignedPermutationSnarks.S6SglMain
public import GraphPuzzles.SignedPermutationSnarks.S6NstMain
public import GraphPuzzles.SignedPermutationSnarks.S6ThnMain
public import GraphPuzzles.SignedPermutationSnarks.S6RtAMain
public import GraphPuzzles.SignedPermutationSnarks.S6RtBMain
public import GraphPuzzles.SignedPermutationSnarks.S6RtCMain
public import GraphPuzzles.SignedPermutationSnarks.S6RedMain
public import GraphPuzzles.SignedPermutationSnarks.S6CorMain
public import GraphPuzzles.SignedPermutationSnarks.S6ExpMain
public import GraphPuzzles.SignedPermutationSnarks.S6FinMain

@[expose] public section

/-!
# Signed permutation snarks: Proposition 2.5 (two positive rims), without hypotheses

The statements of Section 6 are deduced from one another in the order of the paper; the last one
is Proposition 2.5, `PPStatement`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace All

theorem s6Rot : S6RotStatement := S6Rot.s6RotStatement Sym.closedSymStatement

theorem s6CexSym : S6CexSymStatement := S6Rot.s6CexSymStatement Sym.closedSymStatement

theorem s6Colour : S6ColourStatement := S6Col.s6ColourStatement Col.structBStatement

theorem s6Replace : S6ReplaceStatement := S6Bas.s6ReplaceStatement s6Colour Glue.glueStatement

theorem s6Basic : S6BasicStatement :=
  S6Bas.s6BasicStatement s6Rot s6CexSym s6Colour Col.structBStatement Glue.glueStatement
    easyA easyB

theorem s6Normal : S6NormalStatement := S6Tst.s6NormalStatement Sym.symmetryStatement

theorem s6Hall : S6HallStatement := S6HalB.s6HallStatement S6HalA.s6HallSetStatement

theorem s6FirstTest : S6FirstTestStatement :=
  S6Fst.s6FirstTestStatement S6Tst.s6TestStatement s6Hall S6Por.s6PortionStatement

theorem s6SecondTest : S6SecondTestStatement :=
  S6Snd.s6SecondTestStatement S6Tst.s6TestStatement s6Hall S6Por.s6PortionStatement

theorem s6OddFirst : S6OddFirstStatement := S6Oda.s6OddFirstStatement s6FirstTest

theorem s6OddSecond : S6OddSecondStatement := S6Oda.s6OddSecondStatement s6SecondTest

theorem s6Odd : S6OddStatement :=
  S6Odb.s6OddStatement s6Rot s6CexSym S6Int.s6IntervalStatement s6Replace s6Basic s6Normal
    s6OddFirst s6OddSecond Sym.symmetryStatement

theorem s6Omit : S6OmitStatement :=
  S6Omt.s6OmitStatement S6Tab.s6TableStatement S6Tst.s6TestStatement s6Hall
    S6Por.s6PortionStatement

theorem s6Claim : S6ClaimStatement := S6NNa.s6ClaimStatement s6Omit

theorem s6NNa : S6NNaStatement := S6NNa.s6NNaStatement s6Omit

theorem s6NNb : S6NNbStatement := S6NNb.s6NNbStatement s6Omit s6Claim

theorem s6CC : S6CCStatement := S6CC.s6CCStatement s6Omit Sym.symmetryStatement

theorem s6NC : S6NCStatement := S6NC.s6NCStatement s6Omit Sym.symmetryStatement

theorem s6Singleton : S6SingletonStatement :=
  S6Sgl.s6SingletonStatement s6Normal s6NNa s6NNb s6CC s6NC Sym.symmetryStatement

theorem s6Nest : S6NestStatement :=
  S6Nst.s6NestStatement S6Int.s6OverlapStatement s6Basic s6Odd

theorem s6Thin : S6ThinStatement :=
  S6Thn.s6ThinStatement S6Int.s6IntervalStatement s6Basic s6Nest s6Singleton easyA
    Glue.glueStatement

theorem s6RootMatch : S6RootMatchStatement := S6RtA.s6RootMatchStatement Enc.encodeStatement

theorem s6RootObs : S6RootObsStatement := S6RtB.s6RootObsStatement S6Int.s6OverlapStatement

theorem s6Root : S6RootStatement :=
  S6RtC.s6RootStatement s6Rot S6Int.s6IntervalStatement s6RootMatch s6RootObs
    Four.fourBStatement Enc.blockSumStatement

theorem s6NoCI : S6NoCIStatement :=
  S6RtC.s6NoCIStatement s6Rot S6Int.s6IntervalStatement s6RootMatch s6RootObs
    Four.fourBStatement Enc.blockSumStatement

theorem s6Reduced : S6ReducedStatement :=
  S6Red.s6ReducedStatement S6Lift.s6LiftCIStatement s6Basic s6Nest

theorem s6Core : S6CoreStatement :=
  S6Cor.s6CoreStatement S6Int.s6IntervalStatement S6Lift.s6LiftCIStatement s6Nest s6Reduced
    s6Root

theorem s6Expand : S6ExpandStatement := S6Exp.s6ExpandStatement s6Rot Glue.glueStatement

/-- Proposition 2.5 (two positive rims). -/
theorem pp : PPStatement :=
  S6Fin.ppStatement s6CexSym s6Thin s6Core s6Expand s6NoCI Sym.closedSymStatement

end All
end SignedPermutationSnarks
end GraphPuzzles
