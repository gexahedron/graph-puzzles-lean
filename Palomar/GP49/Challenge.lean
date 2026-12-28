module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Relation

/-!
# Graph Puzzles IV.9 — Frank number and bipartizing matchings of cycle permutation graphs

A display partitions the vertices of a finite simple cubic graph into two
induced circuits. We exclude the Petersen graph up to an isomorphism that
allows the ends of each edge to be interchanged.

For such graphs we compare Theorem 1.2 on pairs of strong orientations and
Theorem 1.4 on a matching missing exactly two vertices. The latter includes
the obstruction for the Petersen graph. For graphs without a proper
three-edge-colouring we also compare Corollary 1.5 on oddness, Theorem 1.7
on signed edge weights and Corollary 1.8 on an orientable 2-bisection.

The comparison concerns existence and structural results. The running times
of the algorithms in the paper lie outside its scope.
-/

@[expose] public section

namespace GraphPuzzles

/-- A finite multigraph with two numbered ends per edge. The ends may coincide. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge together with one of its two numbered ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2

/-- The vertex of a half-edge. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2

/-- Half-edges incident with a vertex. A loop contributes both of its numbered ends. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) :=
  {h : HalfEdge E // G.vertex h = v}

/-- A vertex has finitely many incident half-edges. -/
instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counted in half-edge incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ :=
  Fintype.card (G.halfEdgesAt v)

universe u_5 u_6

variable {V : Type u_5} {E : Type u_6} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

/-- The degree in an edge set counts the ends at `v`, including both ends of a loop. -/
def degreeIn (F : Finset E) (v : V) : ℕ :=
  ((F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h ↦ G.endAt h.1 h.2 = v).card

/-- Two labelled edges meet if some numbered end of one has the same vertex as an end
of the other. -/
def EdgeAdjacent (e f : E) : Prop :=
  ∃ i j : Fin 2, G.endAt e i = G.endAt f j

/-- Edge-chain connectivity of a nonempty edge-supported subgraph. -/
def EdgeConnected (F : Finset E) : Prop :=
  ∃ root ∈ F, ∀ e ∈ F,
    Relation.ReflTransGen
      (fun x y : E ↦ x ∈ F ∧ y ∈ F ∧ G.EdgeAdjacent x y) root e

/-- The vertices incident with at least one edge of `F`. -/
def edgeSupport (F : Finset E) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ F, ∃ i : Fin 2, G.endAt e i = v

/-- An ordinary circuit is a nonempty connected edge set of degree two on its support. -/
structure OrdinaryCircuit where
  edges : Finset E
  nonempty : edges.Nonempty
  connected : G.EdgeConnected edges
  twoRegular : ∀ v : V, v ∈ G.edgeSupport edges → G.degreeIn edges v = 2

end LoopMultigraph

namespace LoopMultigraph

variable {V₁ E₁ V₂ E₂ : Type*}
  [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
  [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]

/-- Graph isomorphism by relabelling vertices and edges, allowing each edge to reverse. -/
structure EndpointIso (G₁ : LoopMultigraph V₁ E₁) (G₂ : LoopMultigraph V₂ E₂) where
  vertexEquiv : V₁ ≃ V₂
  edgeEquiv : E₁ ≃ E₂
  endEquiv : ∀ _e : E₁, Fin 2 ≃ Fin 2
  map_endAt : ∀ (e : E₁) (i : Fin 2),
    vertexEquiv (G₁.endAt e i) = G₂.endAt (edgeEquiv e) (endEquiv e i)

/-- The Petersen graph with an outer pentagon, five spokes and an inner pentagram. -/
def petersen : LoopMultigraph (Fin 10) (Fin 15) :=
  ⟨![![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 0],
     ![0, 5], ![1, 6], ![2, 7], ![3, 8], ![4, 9],
     ![5, 7], ![6, 8], ![7, 9], ![8, 5], ![9, 6]]⟩

section
universe u_1 u_2
variable {V : Type u_1} {E : Type u_2} [Fintype V] [Fintype E] [DecidableEq V]

/-- A perfect matching has exactly one incidence at every vertex. -/
def IsPerfectMatching (H : LoopMultigraph V E) (M : Finset E) : Prop :=
  ∀ v, H.degreeIn M v = 1

end

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (H : LoopMultigraph V E)

-- Each original module gives its own name to the proof that 2 is nonzero.
-- Local instances preserve those names in this single comparison module.
section
set_option linter.auxLemma false
theorem Joins._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] Joins._proof_1

/-- `e` joins `a` and `b`, in either orientation. -/
def Joins (e : E) (a b : V) : Prop :=
  (H.endAt e 0 = a ∧ H.endAt e 1 = b) ∨ (H.endAt e 0 = b ∧ H.endAt e 1 = a)

end

/-- A simple graph has no loops or parallel edges. -/
structure IsSimple : Prop where
  loopless : ∀ e, H.endAt e 0 ≠ H.endAt e 1
  no_parallel : ∀ e f, H.Joins f (H.endAt e 0) (H.endAt e 1) → e = f

end LoopMultigraph

namespace RemovableCircuits

open LoopMultigraph

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The two induced circuits of a display partition the vertices. -/
structure Display (G : LoopMultigraph V E) where
  A : G.OrdinaryCircuit
  B : G.OrdinaryCircuit
  disjoint : ∀ v, v ∈ G.edgeSupport A.edges → v ∉ G.edgeSupport B.edges
  cover : ∀ v, v ∈ G.edgeSupport A.edges ∨ v ∈ G.edgeSupport B.edges
  inducedA : ∀ e, (∀ i, G.endAt e i ∈ G.edgeSupport A.edges) → e ∈ A.edges
  inducedB : ∀ e, (∀ i, G.endAt e i ∈ G.edgeSupport B.edges) → e ∈ B.edges

end Defs
end RemovableCircuits

namespace FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

set_option linter.auxLemma false
theorem FAdj._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] FAdj._proof_1

/-- Adjacency in the spanning subgraph with edge set `F`. -/
def FAdj (G : LoopMultigraph V E) (F : Finset E) (a b : V) : Prop :=
  ∃ e ∈ F, (G.endAt e 0 = a ∧ G.endAt e 1 = b) ∨ (G.endAt e 0 = b ∧ G.endAt e 1 = a)

/-- Connected by a walk of edges of `F`. -/
def FConn (G : LoopMultigraph V E) (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (FAdj G F)

open Classical in
/-- The component of `v` in the spanning subgraph with edge set `F`. -/
noncomputable def comp (G : LoopMultigraph V E) (F : Finset E) (v : V) : Finset V :=
  Finset.univ.filter fun w ↦ FConn G F v w

open Classical in
/-- The components of the spanning subgraph with edge set `F`. -/
noncomputable def comps (G : LoopMultigraph V E) (F : Finset E) : Finset (Finset V) :=
  Finset.univ.image (comp G F)

/-- The components of odd order. -/
noncomputable def oddComponents (G : LoopMultigraph V E) (F : Finset E) : Finset (Finset V) :=
  (comps G F).filter fun K ↦ Odd K.card

end FiveFlowOddness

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

set_option linter.auxLemma false
theorem outWeight._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] outWeight._proof_1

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

end Frank

namespace FrankPermutation

open LoopMultigraph Frank

universe u v

set_option linter.auxLemma false
theorem IsSignedPair._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsSignedPair._proof_1

/-- The signed pair of Theorem 1.7 for the matchings `M` and `L`, the bipartition `c` of `G - M`
(with `true` for black and `false` for white) and a cyclic direction of each circuit of `G - L`.
The assignment `F` is `0` on `L`, `1` or `-1` on the other edges, and at every vertex one edge
outside `L` enters and one leaves. The assignment `U` is `0` on `M`, directs each edge of `L`
from its black end to its white end and each other edge of `G - M` from its white end to its
black end. A positive value directs an edge from its end `0` to its end `1`. -/
def IsSignedPair {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (M L : Finset E) (c : V → Bool) (F U : E → ℤ) :
    Prop :=
  IsMatching G M ∧ 2 * M.card + 2 = Fintype.card V ∧ IsBipartition G M c ∧ Disjoint M L ∧
    G.IsPerfectMatching L ∧
    (∀ e, e ∈ L → F e = 0) ∧ (∀ e, e ∉ L → F e = 1 ∨ F e = -1) ∧ (∀ v, divergence G F v = 0) ∧
    (∀ e, e ∈ M → U e = 0) ∧ (∀ e, e ∈ L → U e = if c (G.endAt e 0) then 1 else -1) ∧
    ∀ e, e ∉ M → e ∉ L → U e = if c (G.endAt e 0) then -1 else 1

end FrankPermutation
end GraphPuzzles

namespace GraphPuzzles.FrankPermutation.GP49

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.2.** A cycle permutation graph other than the Petersen graph has Frank number two:
two strong orientations such that every edge is deletable in at least one of them, and no single
strong orientation in which every edge is deletable. -/
theorem theorem_1_2 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hP : ¬ Nonempty (EndpointIso G petersen)) : FrankNumberEq G 2 := by sorry

/-- **Theorem 1.4, existence.** A cycle permutation graph on `2n` vertices other than the Petersen
graph has a matching `M` of size `n - 1` such that `G - M` is bipartite, with bipartition `c`, and
has a perfect matching `L`. -/
theorem theorem_1_4 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    ∃ (M L : Finset E) (c : V → Bool), IsMatching G M ∧ 2 * M.card + 2 = Fintype.card V ∧
      IsBipartition G M c ∧ Disjoint M L ∧ G.IsPerfectMatching L := by sorry

/-- **Theorem 1.4, the exception.** The Petersen graph has no matching `M` of size four such that
`G - M` is bipartite. -/
theorem theorem_1_4_petersen (M : Finset (Fin 15)) (hM : IsMatching petersen M)
    (h4 : M.card = 4) : ¬ ∃ c : Fin 10 → Bool, IsBipartition petersen M c := by sorry

/-- **Corollary 1.5.** A permutation snark other than the Petersen graph has oddness two: some
2-factor has two odd circuits and every 2-factor has at least two. A matching `M` as in
Theorem 1.4 misses exactly two vertices, and for every perfect matching `L` of `G - M` the 2-factor
`G - L` has exactly two odd circuits, each containing exactly one vertex missed by `M`. -/
theorem corollary_1_5 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    (∃ L : Finset E, G.IsPerfectMatching L ∧ (oddComponents G Lᶜ).card = 2) ∧
    (∀ L : Finset E, G.IsPerfectMatching L → 2 ≤ (oddComponents G Lᶜ).card) ∧
    ∀ (M L : Finset E) (c : V → Bool), IsMatching G M → 2 * M.card + 2 = Fintype.card V →
      IsBipartition G M c → Disjoint M L → G.IsPerfectMatching L →
      (missed G M).card = 2 ∧ (oddComponents G Lᶜ).card = 2 ∧
        ∀ K ∈ oddComponents G Lᶜ, (K ∩ missed G M).card = 1 := by sorry

/-- **Theorem 1.7.** A permutation snark other than the Petersen graph has a signed pair `F`, `U`
such that each of `F + 2U` and `2F - U` has weight at least two in each direction across every
cut. -/
theorem theorem_1_7 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    ∃ (M L : Finset E) (c : V → Bool) (F U : E → ℤ), IsSignedPair G M L c F U ∧
      CutCondition G (fun e ↦ F e + 2 * U e) ∧ CutCondition G (fun e ↦ 2 * F e - U e) := by sorry

/-- **Corollary 1.8.** For a signed pair as in Theorem 1.7 the orientations of `F + 2U` and of
`2F - U` form a Frank pair. In the second one every black vertex has outdegree one and every white
vertex has outdegree two, and the two colour classes form a 2-bisection. -/
theorem corollary_1_8 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen))
    (M L : Finset E) (c : V → Bool) (F U : E → ℤ) (hFU : IsSignedPair G M L c F U)
    (h₁ : CutCondition G (fun e ↦ F e + 2 * U e)) (h₂ : CutCondition G (fun e ↦ 2 * F e - U e)) :
    IsFrankPair G (orientationOf fun e ↦ F e + 2 * U e) (orientationOf fun e ↦ 2 * F e - U e) ∧
      (∀ v, outDegree G (orientationOf fun e ↦ 2 * F e - U e) v = if c v then 1 else 2) ∧
      IsTwoBisection G c := by sorry

end GraphPuzzles.FrankPermutation.GP49
