module

public import GraphPuzzles.EvenCycles.Main

/-! The three results for cubic line graphs, proved in the signed marked graph development. -/

@[expose] public section

namespace GraphPuzzles.EvenCycles.GP34

open GraphPuzzles LoopMultigraph EvenCycles
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem theorem_1_1 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    StronglyEvenCycleDecomposable (lineGraph G) :=
  thm_main G hcub hloop hcon hbr

theorem corollary_1_2 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    HasEvenCycleDecomposition (lineGraph G) :=
  cor_markstrom G hcub hloop hcon hbr

theorem theorem_2_2_line_graph (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    HasECDForEveryEvenSigning (lineGraph G) :=
  lineGraph_hasSignedECD G hcub hloop hcon hbr

end GraphPuzzles.EvenCycles.GP34
