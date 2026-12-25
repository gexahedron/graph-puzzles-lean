module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Relation

/-!
# Graph Puzzles IV.2 — Four perfect matchings for snarks with a two-circuit 2-factor

We compare Theorem 1.1 and Corollary 1.2 in the version of the paper bundled with
the formalization and in Hexagon 2612.00832v1. The hypotheses here are those for
proper snarks, including girth at least five. This comparison makes no claim
for graphs of smaller girth or for three-edge-colourable graphs.

The two chosen circuits are vertex-disjoint and span the graph. Their complement
in a cubic graph is the prescribed perfect matching. The result puts it first in
a four-matching cover. Chords of either circuit are allowed. The permutation
corollary specifies the case of two induced circuits. Isomorphism to the Petersen
graph is excluded independently of any labelling or orientation.

For finite simple cubic graphs, the absence of a proper three-edge-colouring gives
chromatic index four by Vizing's theorem. We use the former condition directly.
-/

@[expose] public section

namespace GraphPuzzles

/-- Arithmetic modulo two. -/
abbrev F₂ := ZMod 2

/-- The three nonzero pairs are the three available edge colours. -/
abbrev Color := F₂ × F₂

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

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A proper three-edge-colouring after deleting vertices in `S` assigns nonzero colours to
all surviving edges, with distinct colours at each remaining vertex. Here `S` is empty. -/
def ProperOff (H : LoopMultigraph V E) (S : Finset V) (g : E → Color) : Prop :=
  (∀ e, (∀ i, H.endAt e i ∉ S) → g e ≠ 0) ∧
  ∀ v, v ∉ S → ∀ h₁ h₂ : H.halfEdgesAt v,
    (∀ i, H.endAt h₁.1.1 i ∉ S) → (∀ i, H.endAt h₂.1.1 i ∉ S) →
      g h₁.1.1 = g h₂.1.1 → h₁ = h₂

/-- A perfect matching has exactly one incidence at every vertex. -/
def IsPerfectMatching (H : LoopMultigraph V E) (M : Finset E) : Prop :=
  ∀ v, H.degreeIn M v = 1

end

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

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The graph is isomorphic to the Petersen graph. -/
def IsPetersen (H : LoopMultigraph V E) : Prop := Nonempty (EndpointIso H petersen)

-- The original modules generate separate proofs for numerals in Fin 2.
-- Limit each instance to its own declaration to preserve those proof names.
section
theorem IsBridgeless._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsBridgeless._proof_1

/-- The ends of every edge receive the same colour under every two-colouring
constant along the other edges. Loops satisfy this condition automatically. -/
def IsBridgeless (H : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (H.endAt f 0) = c (H.endAt f 1)) →
    c (H.endAt e 0) = c (H.endAt e 1)

end

section
variable (K : LoopMultigraph V E)

theorem dangling._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] dangling._proof_1

/-- The cut of `X` consists of edges with exactly one end in `X`. -/
def dangling (X : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ ¬ (K.endAt e 0 ∈ X ↔ K.endAt e 1 ∈ X)

end

variable (H : LoopMultigraph V E)

section
theorem IsConnected._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsConnected._proof_1

/-- In a connected graph every vertex two-colouring constant along edges is constant. -/
def IsConnected : Prop :=
  ∀ c : V → Bool, (∀ e, c (H.endAt e 0) = c (H.endAt e 1)) → ∀ u w, c u = c w

end

section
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

/-- The edges with both ends in `X`. -/
def edgesIn (X : Finset V) : Finset E := Finset.univ.filter fun e ↦ ∀ k, H.endAt e k ∈ X

/-- A vertex set spans a circuit. -/
def HasCircuitIn (X : Finset V) : Prop := ∃ C : H.OrdinaryCircuit, C.edges ⊆ H.edgesIn X

/-- Each cut separating two subgraphs containing circuits has size at least four. -/
def IsCyclicallyFourEdgeConnected : Prop :=
  ∀ X : Finset V, H.HasCircuitIn X → H.HasCircuitIn (Finset.univ \ X) → 4 ≤ (H.dangling X).card

/-- A proper snark satisfies the graph conditions in the paper and admits no proper
three-edge-colouring. Girth is the minimum circuit length. -/
structure IsProperSnark : Prop where
  connected : H.IsConnected
  bridgeless : H.IsBridgeless
  simple : H.IsSimple
  cubic : ∀ v, H.degree v = 3
  girth : ∀ C : H.OrdinaryCircuit, 5 ≤ C.edges.card
  cyclic : H.IsCyclicallyFourEdgeConnected
  notColourable : ¬ ∃ g : E → Color, H.ProperOff ∅ g

end LoopMultigraph

namespace Claims

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- A family of `k` perfect matchings covering all edges, with repetitions allowed. -/
def HasPerfectMatchingCover (H : LoopMultigraph V E) (k : ℕ) : Prop :=
  ∃ M : Fin k → Finset E, (∀ i, H.IsPerfectMatching (M i)) ∧ ∀ e, ∃ i, e ∈ M i

/-- The least size of a perfect-matching cover is `k`. -/
def PerfectMatchingIndexEq (H : LoopMultigraph V E) (k : ℕ) : Prop :=
  HasPerfectMatchingCover H k ∧ ∀ j < k, ¬ HasPerfectMatchingCover H j

end Claims
end GraphPuzzles

namespace GraphPuzzles.Claims.GP42

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] {H : LoopMultigraph V E}

/-- A spanning two-circuit factor consists of two circuits whose vertex sets partition
the vertices. -/
structure Factor (H : LoopMultigraph V E) where
  A : H.OrdinaryCircuit
  B : H.OrdinaryCircuit
  disjoint : ∀ v, v ∈ H.edgeSupport A.edges → v ∉ H.edgeSupport B.edges
  cover : ∀ v, v ∈ H.edgeSupport A.edges ∨ v ∈ H.edgeSupport B.edges

/-- The complementary edge set of a factor. -/
def Factor.compl (F : Factor H) : Finset E := Finset.univ \ (F.A.edges ∪ F.B.edges)

/-- Both circuits are induced when each contains every edge between its vertices. -/
def Factor.IsInduced (F : Factor H) : Prop :=
  (∀ e, (∀ i, H.endAt e i ∈ H.edgeSupport F.A.edges) → e ∈ F.A.edges) ∧
  (∀ e, (∀ i, H.endAt e i ∈ H.edgeSupport F.B.edges) → e ∈ F.B.edges)

/-- **Theorem 1.1.** The complementary matching of any chosen two-circuit factor can be
extended by three further perfect matchings to cover every edge. -/
theorem two_circuit_four_matchings_prescribed (F : Factor H)
    (hs : H.IsProperSnark) (hnotP : ¬ H.IsPetersen) :
    ∃ M : Fin 4 → Finset E, M 0 = F.compl ∧
      (∀ i, H.IsPerfectMatching (M i)) ∧ ∀ e, ∃ i, e ∈ M i := by sorry

/-- **Theorem 1.1.** Four is the least possible size of a cover by perfect matchings. -/
theorem two_circuit_perfect_matching_index_four (F : Factor H)
    (hs : H.IsProperSnark) (hnotP : ¬ H.IsPetersen) :
    PerfectMatchingIndexEq H 4 := by sorry

/-- **Corollary 1.2.** Both conclusions apply to permutation snarks and each choice
of a factor of two induced circuits. -/
theorem permutation_four_matchings (F : Factor H) (hF : F.IsInduced)
    (hs : H.IsProperSnark) (hnotP : ¬ H.IsPetersen) :
    PerfectMatchingIndexEq H 4 ∧
      ∃ M : Fin 4 → Finset E, M 0 = F.compl ∧
        (∀ i, H.IsPerfectMatching (M i)) ∧ ∀ e, ∃ i, e ∈ M i := by sorry

end GraphPuzzles.Claims.GP42
