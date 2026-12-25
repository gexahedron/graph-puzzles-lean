module

public import GraphPuzzles.Circuits.OrdinaryCircuit

@[expose] public section

/-!
# Comparator solution wrapper for Sabidussi compatibility

This repeats the trusted challenge statement and delegates its proof to the theorem on ordinary circuit
decompositions.
-/

theorem sabidussi_compatibility_ordinary
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : GraphPuzzles.LoopMultigraph V E} (T : G.EulerTour)
    (hmin : ∀ v : V, 4 ≤ G.degree v) :
    ∃ S : G.OrdinaryCircuitDecomposition, S.Compatible T := by
  exact GraphPuzzles.LoopMultigraph.loop_sabidussi_compatibility_ordinary T hmin
