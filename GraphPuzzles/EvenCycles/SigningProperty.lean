module

public import GraphPuzzles.EvenCycles.LineGraph

@[expose] public section

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph
open scoped BigOperators

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]

/-- Every signing with even total parity admits a decomposition into
cycles of even parity. -/
def HasECDForEveryEvenSigning (H : LoopMultigraph W X) : Prop :=
  ∀ σ : X → F₂, (∑ x, σ x) = 0 → HasSignedECD H σ

end GraphPuzzles.EvenCycles
