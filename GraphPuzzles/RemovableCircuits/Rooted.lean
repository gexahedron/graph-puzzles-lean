module

public import GraphPuzzles.RemovableCircuits.NormalMain
public import GraphPuzzles.RemovableCircuits.MinimalMain
public import GraphPuzzles.RemovableCircuits.GeometryMain
public import GraphPuzzles.RemovableCircuits.TreeMain
public import GraphPuzzles.RemovableCircuits.CompressMain
public import GraphPuzzles.RemovableCircuits.LiftMain
public import GraphPuzzles.RemovableCircuits.ChordMain

@[expose] public section

/-!
# The rooted reduction theorem

Assembly of the parts of the proof of the rooted reduction theorem and of its corollary for a
Hamilton circuit of light edges.
-/

namespace GraphPuzzles
namespace RemovableCircuits

/-- A minimum counterexample in normal form satisfies the constraints. -/
theorem minimalStatement : MinimalStatement :=
  Minimal.minimalStatement Normal.toMarkedPairValidStatement Lift.reductionStatement
    Lift.reductionExistsStatement Normal.symStatement Normal.isoTransferStatement
    Normal.swapStatement Tree.treeStatement Compress.compressQuadStatement
    Compress.compressRectStatement

/-- **Rooted reduction.** A valid marked pair without a success is reducible. -/
theorem rootedStatement : RootedStatement :=
  Normal.rootedStatement minimalStatement Geometry.geometryStatement

/-- **Light Hamilton circuit.** Without a success avoiding the root, the chords form a tree and
the diagram reduces to one chord by contractions of triangles. -/
theorem chordStatement : ChordStatement :=
  Chord.chordStatement rootedStatement

end RemovableCircuits
end GraphPuzzles
