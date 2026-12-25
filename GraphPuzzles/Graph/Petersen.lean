module

public import GraphPuzzles.Graph.Model
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace GraphPuzzles.LoopMultigraph

/-- The Petersen graph: the outer circuit `0 … 4`, the spokes `i — 5 + i`, and the inner pentagram
`5 + i — 5 + (i + 2 mod 5)`. -/
def petersen : LoopMultigraph (Fin 10) (Fin 15) :=
  ⟨![![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 0],
     ![0, 5], ![1, 6], ![2, 7], ![3, 8], ![4, 9],
     ![5, 7], ![6, 8], ![7, 9], ![8, 5], ![9, 6]]⟩

end GraphPuzzles.LoopMultigraph
