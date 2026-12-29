module

public import GraphPuzzles.SignedPermutationSnarks.WtMain
public import GraphPuzzles.SignedPermutationSnarks.MfmcMain
public import GraphPuzzles.SignedPermutationSnarks.CutMain
public import GraphPuzzles.SignedPermutationSnarks.GlueMain
public import GraphPuzzles.SignedPermutationSnarks.EasyMain
public import GraphPuzzles.SignedPermutationSnarks.OddTMain
public import GraphPuzzles.SignedPermutationSnarks.SymMain
public import GraphPuzzles.SignedPermutationSnarks.LiftMain
public import GraphPuzzles.SignedPermutationSnarks.NNMain
public import GraphPuzzles.SignedPermutationSnarks.EncMain
public import GraphPuzzles.SignedPermutationSnarks.FourMain
public import GraphPuzzles.SignedPermutationSnarks.CompMain
public import GraphPuzzles.SignedPermutationSnarks.NetMain
public import GraphPuzzles.SignedPermutationSnarks.SplitMain
public import GraphPuzzles.SignedPermutationSnarks.TrMain
public import GraphPuzzles.SignedPermutationSnarks.RimsMain
public import GraphPuzzles.SignedPermutationSnarks.CutFMain
public import GraphPuzzles.SignedPermutationSnarks.CurMain
public import GraphPuzzles.SignedPermutationSnarks.ColMain
public import GraphPuzzles.SignedPermutationSnarks.CycMain
public import GraphPuzzles.SignedPermutationSnarks.PetMain

@[expose] public section

/-!
# Signed permutation snarks: the statements of Sections 2–5 and of the transfer, without hypotheses

Each part of the proof takes the statements it uses as explicit hypotheses.  Here these
hypotheses are discharged, so that every statement of `Statements.lean` and every transfer
statement of `StatementsInduction.lean` used later is available as a theorem.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace All

theorem net : NetStatement := Net.netStatement Mfmc.maxFlowMinCutStatement

theorem easyA : EasyAStatement :=
  Easy.easyAStatement Enc.encodeStatement Enc.blockSumStatement Four.fourAStatement
    Four.fourBStatement Enc.altStatement Enc.posStatement

theorem easyB : EasyBStatement :=
  Easy.easyBStatement Enc.encodeStatement Enc.blockSumStatement Four.fourAStatement
    Four.fourBStatement Enc.altStatement Enc.posStatement

theorem easyC : EasyCStatement :=
  Easy.easyCStatement Enc.encodeStatement Enc.blockSumStatement Four.fourAStatement

theorem oddThrough : OddThroughStatement :=
  OddT.oddThroughStatement net easyA Sym.symmetryStatement

theorem lift : LiftStatement := Lift.liftStatement Wt.weightedStatement Cut.modelCutStatement

theorem nn : NNStatement := NN.nnStatement Wt.weightedStatement Cut.modelCutStatement

theorem split : SplitStatement := Split.splitStatement net

theorem compress : CompressStatement :=
  Comp.compressStatement Four.fourAStatement Four.fourBStatement Enc.altStatement
    Enc.posStatement

theorem modelAdmissible : ModelAdmissibleStatement :=
  CutF.modelAdmissibleStatement Tr.isoFlowStatement Tr.oneNegativeStatement

end All
end SignedPermutationSnarks
end GraphPuzzles
