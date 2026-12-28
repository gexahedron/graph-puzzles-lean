module

public import GraphPuzzles.SignedFlowSix.PieceMain
public import GraphPuzzles.SignedFlowSix.StructMain
public import GraphPuzzles.SignedFlowSix.RingNumMain
public import GraphPuzzles.SignedFlowSix.CircMain
public import GraphPuzzles.SignedFlowSix.RoundMain
public import GraphPuzzles.SignedFlowSix.ExtMain
public import GraphPuzzles.SignedFlowSix.WordMain
public import GraphPuzzles.SignedFlowSix.CountMain
public import GraphPuzzles.SignedFlowSix.GirthMain
public import GraphPuzzles.SignedFlowSix.ReplStructMain
public import GraphPuzzles.SignedFlowSix.ReplFlowMain
public import GraphPuzzles.SignedFlowSix.Assembly

@[expose] public section

/-!
# Signed cubic graphs with flow number 6: the statements proved

Every proposition of `Statements.lean` except the two conjectures and `BouchetBound`, with its
proof assembled from the files of this directory. No statement has a hypothesis; the 6-flow
theorem `BouchetBound` occurs only inside `SupremumStatement`.
-/

namespace GraphPuzzles
namespace SignedFlowSix

theorem belowFourStatement : BelowFourStatement := Round.belowFour

theorem ringFlowStatement : RingFlowStatement := Piece.ringFlow

theorem digonStatement : DigonStatement := Piece.digon

theorem frameStatement : FrameStatement := Piece.frame

theorem symmetryStatement : SymmetryStatement := Piece.symmetry

theorem integerObstructionStatement : IntegerObstructionStatement := Piece.integerObstruction

theorem integerFlowStatement : IntegerFlowStatement := Piece.integerFlow

theorem ringStructureStatement : RingStructureStatement := Struct.ringStructure

theorem ringFlowNumberStatement : RingFlowNumberStatement :=
  RingNum.ringFlowNumber ringFlowStatement integerObstructionStatement integerFlowStatement

theorem separationStatement : SeparationStatement :=
  Circ.separation digonStatement frameStatement

theorem rowsStatement : RowsStatement := Circ.rows digonStatement frameStatement

theorem gapFamilyStatement : GapFamilyStatement :=
  Circ.gapFamily ringFlowStatement digonStatement frameStatement symmetryStatement
    ringStructureStatement ringFlowNumberStatement

theorem balancedCutStatement : BalancedCutStatement := Ext.balancedCut

theorem extensionStatement : ExtensionStatement := Ext.extension

theorem generatedStatement : GeneratedStatement := Ext.generated

theorem irreducibleRingsStatement : IrreducibleRingsStatement := Ext.irreducibleRings

theorem gapLowerStatement : GapLowerStatement := Round.gapLower gapFamilyStatement

theorem supremumStatement : SupremumStatement := Round.supremum gapFamilyStatement

theorem conjecturesStatement : ConjecturesStatement :=
  Round.conjectures gapFamilyStatement irreducibleRingsStatement

theorem wordRecoveryStatement : WordRecoveryStatement := Word.wordRecovery

theorem countStatement : CountStatement :=
  Count.count wordRecoveryStatement ringStructureStatement ringFlowNumberStatement
    irreducibleRingsStatement

theorem basisStatement : BasisStatement :=
  Count.basis wordRecoveryStatement ringStructureStatement ringFlowNumberStatement
    balancedCutStatement generatedStatement

theorem highGirthStatement : HighGirthStatement := Girth.highGirth

theorem replStructStatement : ReplStructStatement := ReplStruct.replStruct

theorem replFlowStatement : ReplFlowStatement := ReplFlow.replFlow

theorem replacementStatement : ReplacementStatement :=
  Assembly.replacement replStructStatement replFlowStatement

theorem girthFamilyStatement : GirthFamilyStatement :=
  Assembly.girthFamily highGirthStatement gapFamilyStatement replacementStatement

end SignedFlowSix
end GraphPuzzles
