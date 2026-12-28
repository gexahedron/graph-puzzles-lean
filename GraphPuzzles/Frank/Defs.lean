module

public import GraphPuzzles.Graph.Model
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Strong orientations, deletable arcs and the Frank number

Definitions shared by the formalizations of *Graph Puzzles IV.9* (cycle permutation graphs) and
*Graph Puzzles IV.10* (non-strong snarks), in the endpoint-multigraph model of this project.

* `Orientation E`: for every edge the numbered end at which it starts.
* `IsStrong G o`: the orientation `o` of `G` is strongly connected.
* `IsDeletable G o e`: the orientation stays strongly connected when the arc of `e` is deleted.
* `HasFrankCover G k`: there are `k` strong orientations such that every edge is deletable in
  at least one of them; `FrankNumberEq G k` says that `k` is the least such number.
* `outWeight G w S`: the weight leaving `S` under a signed edge assignment `w`, and
  `CutCondition G w`: at least two units of weight leave every nonempty proper vertex set.
* `IsColourable`, `IsMatching`, `IsBipartition`, `IsTwoBisection`,
  `IsOrientableTwoBisection`: the notions of the statements of the two papers and of
  *Graph Puzzles IV.11* (orientable 2-bisections).
-/

namespace GraphPuzzles
namespace Frank

open LoopMultigraph

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- An orientation of the edges: `o e` is the numbered end of `e` at which the arc of `e`
starts. -/
abbrev Orientation (E : Type v) := E → Fin 2

/-- The tail of the arc of `e`. -/
def tail (G : LoopMultigraph V E) (o : Orientation E) (e : E) : V := G.endAt e (o e)

/-- The head of the arc of `e`. -/
def head (G : LoopMultigraph V E) (o : Orientation E) (e : E) : V := G.endAt e (Fin.rev (o e))

/-- There is a directed walk from the first vertex to the second all of whose arcs belong to
edges outside `X`. -/
def Reaches (G : LoopMultigraph V E) (o : Orientation E) (X : Set E) : V → V → Prop :=
  Relation.ReflTransGen fun a b ↦ ∃ e, e ∉ X ∧ tail G o e = a ∧ head G o e = b

/-- The orientation is strongly connected. -/
def IsStrong (G : LoopMultigraph V E) (o : Orientation E) : Prop :=
  ∀ a b, Reaches G o ∅ a b

/-- The edge `e` is deletable in the orientation `o`: without the arc of `e` the orientation is
still strongly connected. -/
def IsDeletable (G : LoopMultigraph V E) (o : Orientation E) (e : E) : Prop :=
  ∀ a b, Reaches G o {e} a b

/-- A Frank pair: two strong orientations such that every edge is deletable in at least one. -/
def IsFrankPair (G : LoopMultigraph V E) (o₁ o₂ : Orientation E) : Prop :=
  IsStrong G o₁ ∧ IsStrong G o₂ ∧ ∀ e, IsDeletable G o₁ e ∨ IsDeletable G o₂ e

/-- There are `k` strong orientations such that every edge is deletable in at least one. -/
def HasFrankCover (G : LoopMultigraph V E) (k : ℕ) : Prop :=
  ∃ o : Fin k → Orientation E, (∀ i, IsStrong G (o i)) ∧ ∀ e, ∃ i, IsDeletable G (o i) e

/-- The Frank number of `G` equals `k`. -/
def FrankNumberEq (G : LoopMultigraph V E) (k : ℕ) : Prop :=
  HasFrankCover G k ∧ ∀ j, j < k → ¬ HasFrankCover G j

variable [DecidableEq V]

/-- The weight leaving the vertex set `S` under the signed assignment `w`. The reference
direction of an edge is from its end `0` to its end `1`; a positive value follows it, a negative
value reverses it, and the absolute value is the weight. -/
def outWeight (G : LoopMultigraph V E) (w : E → ℤ) (S : Finset V) : ℤ :=
  ∑ e, ((if G.endAt e 0 ∈ S ∧ G.endAt e 1 ∉ S then max (w e) 0 else 0) +
    (if G.endAt e 1 ∈ S ∧ G.endAt e 0 ∉ S then max (-w e) 0 else 0))

/-- At least two units of weight leave every nonempty proper vertex set. Applied to a set and
to its complement this bounds the weight in both directions across every edge cut. -/
def CutCondition (G : LoopMultigraph V E) (w : E → ℤ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ outWeight G w S

/-- The orientation given by the signs of a signed assignment: an edge with a negative value
starts at its end `1`. -/
def orientationOf (w : E → ℤ) : Orientation E := fun e ↦ if w e < 0 then 1 else 0

/-- The divergence of a signed assignment at a vertex: the weight leaving minus the weight
entering. -/
def divergence (G : LoopMultigraph V E) (w : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if G.endAt e 0 = v then w e else 0) - (if G.endAt e 1 = v then w e else 0))

/-- The number of arcs that start at `v`. -/
def outDegree (G : LoopMultigraph V E) (o : Orientation E) (v : V) : ℕ :=
  (Finset.univ.filter fun e ↦ tail G o e = v).card

/-- A proper colouring of the edges by three colours. -/
def IsEdgeColouring (G : LoopMultigraph V E) (c : E → Fin 3) : Prop :=
  ∀ e e' : E, e ≠ e' → ∀ i j : Fin 2, G.endAt e i = G.endAt e' j → c e ≠ c e'

/-- The graph has a proper colouring of its edges by three colours. -/
def IsColourable (G : LoopMultigraph V E) : Prop := ∃ c : E → Fin 3, IsEdgeColouring G c

/-- A matching: every vertex is an end of at most one edge of `M`. -/
def IsMatching (G : LoopMultigraph V E) (M : Finset E) : Prop := ∀ v, G.degreeIn M v ≤ 1

/-- The vertices missed by the edge set `M`. -/
def missed (G : LoopMultigraph V E) (M : Finset E) : Finset V :=
  Finset.univ.filter fun v ↦ G.degreeIn M v = 0

/-- The colouring `c` of the vertices is a bipartition of the graph without the edges of `M`. -/
def IsBipartition (G : LoopMultigraph V E) (M : Finset E) (c : V → Bool) : Prop :=
  ∀ e, e ∉ M → c (G.endAt e 0) ≠ c (G.endAt e 1)

/-- The number of edge ends at `v` whose edge leads to a vertex of the colour of `v`. -/
def sameColourDegree (G : LoopMultigraph V E) (c : V → Bool) (v : V) : ℕ :=
  ∑ e, ((if G.endAt e 0 = v ∧ c (G.endAt e 1) = c v then 1 else 0) +
    (if G.endAt e 1 = v ∧ c (G.endAt e 0) = c v then 1 else 0))

/-- A 2-bisection: the two colour classes have the same size, and every vertex has at most one
neighbour of its own colour, so that the components induced by a class have at most two
vertices. -/
def IsTwoBisection (G : LoopMultigraph V E) (c : V → Bool) : Prop :=
  (Finset.univ.filter fun v ↦ c v = true).card = (Finset.univ.filter fun v ↦ c v = false).card ∧
    ∀ v, sameColourDegree G c v ≤ 1

/-- An orientable 2-bisection: a 2-bisection with an orientation of outdegree one at the
vertices of the class `true` and outdegree two at the vertices of the class `false`. -/
def IsOrientableTwoBisection (G : LoopMultigraph V E) (c : V → Bool) : Prop :=
  IsTwoBisection G c ∧ ∃ o : Orientation E, ∀ v, outDegree G o v = if c v then 1 else 2

end Frank
end GraphPuzzles
