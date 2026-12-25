module

public import GraphPuzzles.Graph.Model
public import GraphPuzzles.Graph.Bridgeless
public import GraphPuzzles.Graph.Connectivity
public import GraphPuzzles.Core.Color
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Line graphs, subdivisions and even-cycle decompositions of labelled multigraphs

The statement layer of the paper's main results, in the project's model
`GraphPuzzles.LoopMultigraph` of a finite multigraph with labelled edges.

* `lineGraph G`: the line graph `L(G)` (paper, §2): its vertices are the edges of `G`, and
  for each vertex `v` and each pair of distinct edges at `v` it has one edge joining them.
  An edge of `L(G)` is the unordered pair `{h, h'}` of distinct half-edges of `G` at a common
  vertex; so two edges of a loopless `G` with `m` common ends are joined by `m` edges.
* `subdivide H ℓ`: the subdivision of `H` in which the edge `x` is replaced by a path of
  length `ℓ x`, with `ℓ x - 1` new internal vertices.
* A *cycle* is a connected `2`-regular subgraph (paper, §2): an
  `LoopMultigraph.OrdinaryCircuit`. An *even-cycle decomposition* is a partition of the edges
  into cycles of even length (`HasEvenCycleDecomposition`), and for a signing `σ` into cycles
  of `σ`-parity `0` (`HasSignedECD`).
* `StronglyEvenCycleDecomposable H`: every subdivision of `H` with an even number of edges
  has an even-cycle decomposition (Markström; Huynh–King–Oum–Verdian-Rizi).
-/

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edges of the line graph `L(G)`: unordered pairs of distinct half-edges of `G` at a
common vertex. -/
def LEdge (G : LoopMultigraph V E) : Type _ :=
  {q : Sym2 (HalfEdge E) // ¬ q.IsDiag ∧ ∀ h ∈ q, ∀ h' ∈ q, G.vertex h = G.vertex h'}

noncomputable instance (G : LoopMultigraph V E) : Fintype (LEdge G) := by
  unfold LEdge; classical exact Subtype.fintype _

noncomputable instance (G : LoopMultigraph V E) : DecidableEq (LEdge G) :=
  Classical.decEq _

/-- **The line graph** `L(G)` of a multigraph `G`: the vertex set is `E(G)`, and the edge
`{h, h'}` (two distinct half-edges at a common vertex) joins the edges of `h` and `h'`. -/
noncomputable def lineGraph (G : LoopMultigraph V E) : LoopMultigraph E (LEdge G) where
  endAt q i := (if i = 0 then (Quot.out q.1).1 else (Quot.out q.1).2).1

end

section

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]

/-- The internal vertices of the subdivision: `ℓ x - 1` new vertices on the edge `x`. -/
abbrev SubVert (W : Type*) {X : Type*} (ℓ : X → ℕ) : Type _ := W ⊕ (Σ x : X, Fin (ℓ x - 1))

/-- The vertex number `k`, `0 ≤ k ≤ ℓ x`, of the path that replaces the edge `x`: the end
`endAt x 0` for `k = 0`, the end `endAt x 1` for `k = ℓ x`, a new vertex otherwise. -/
def subVert (H : LoopMultigraph W X) (ℓ : X → ℕ) (x : X) (k : ℕ) : SubVert W ℓ :=
  if h0 : k = 0 then Sum.inl (H.endAt x 0)
  else if h : k < ℓ x then Sum.inr ⟨x, ⟨k - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) h⟩⟩
  else Sum.inl (H.endAt x 1)

/-- **The subdivision** of `H` in which the edge `x` becomes a path of length `ℓ x`; its edge
`⟨x, j⟩` joins the vertices number `j` and `j + 1` of that path. -/
def subdivide (H : LoopMultigraph W X) (ℓ : X → ℕ) :
    LoopMultigraph (SubVert W ℓ) (Σ x : X, Fin (ℓ x)) where
  endAt e i := if i = 0 then subVert H ℓ e.1 e.2 else subVert H ℓ e.1 (e.2 + 1)

/-- An **even-cycle decomposition** of a signed multigraph `(H, σ)`: a partition of the edges
into cycles (connected `2`-regular subgraphs) of parity `0`. -/
def HasSignedECD (H : LoopMultigraph W X) (σ : X → F₂) : Prop :=
  ∃ D : H.OrdinaryCircuitDecomposition, ∀ C ∈ D.circuits, ∑ x ∈ C.edges, σ x = 0

/-- An **even-cycle decomposition** of a multigraph: a partition of the edges into cycles of
even length. -/
def HasEvenCycleDecomposition (H : LoopMultigraph W X) : Prop :=
  ∃ D : H.OrdinaryCircuitDecomposition, ∀ C ∈ D.circuits, Even C.edges.card

/-- `H` is **strongly even-cycle decomposable**: every subdivision of `H` with an even number
of edges has an even-cycle decomposition. -/
def StronglyEvenCycleDecomposable (H : LoopMultigraph W X) : Prop :=
  ∀ ℓ : X → ℕ, (∀ x, 1 ≤ ℓ x) → Even (∑ x, ℓ x) → HasEvenCycleDecomposition (subdivide H ℓ)

end

end GraphPuzzles.EvenCycles
