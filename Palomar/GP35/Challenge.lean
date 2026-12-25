module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation

/-!
# Graph Puzzles III.5 — Compatible circuit decompositions from six spanning trees

We state Theorem 1.1 and Corollaries 1.2 and 1.3. In a finite Eulerian multigraph
with six edge-disjoint spanning trees, prescribed pairs of incident edges can be
separated by partitioning the edges into four even classes, allowing empty classes.
The pairs at each vertex must be disjoint. The result gives compatible circuit
decompositions, with consequences for graphs of high edge connectivity.

Parallel edges are distinct labels. A loop has two incidences and forms a circuit
by itself. The tree hypothesis allows a single vertex with six empty trees. The
cut condition also permits the empty graph, whose decomposition is empty. The
comparison excludes the conjecture on compatible circuit decompositions under
6-edge-connectivity alone.
The examples and intermediate algebraic arguments are outside this comparison.
-/

@[expose] public section

namespace GraphPuzzles

open scoped BigOperators

/-- Arithmetic modulo two for counting incidences. -/
abbrev F₂ := ZMod 2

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

/-- A partition of all labelled edges into ordinary connected 2-regular circuits. -/
structure OrdinaryCircuitDecomposition where
  circuits : List G.OrdinaryCircuit
  coveredOnce : ∀ e : E, (circuits.filter fun C ↦ e ∈ C.edges).length = 1

universe u_3 u_4

variable {V : Type u_3} {E : Type u_4} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

-- Each source module generates a separate instance for numerals in Fin 2.
-- Name the two proofs to keep the declarations identical in this single file.
theorem EulerTour.halfEdgeToPositionSide._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) :=
  @Nat.instNeZeroSucc 1
attribute [local instance] EulerTour.halfEdgeToPositionSide._proof_1

/-- The incidence indicator of an edge at a vertex, with both edge ends counted. -/
def edgeIncidence (v : V) (e : E) : F₂ :=
  (if G.endAt e 0 = v then 1 else 0) +
    (if G.endAt e 1 = v then 1 else 0)

/-- An edge set is even when its incidences sum to zero modulo two at each vertex. -/
def IsEvenEdgeSet (F : Finset E) : Prop :=
  ∀ v : V, ∑ e ∈ F, G.edgeIncidence v e = 0

end LoopMultigraph

namespace CompatibleDecompositions

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem Loopless._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] Loopless._proof_1

/-- The multigraph has no loops. -/
def Loopless (G : LoopMultigraph V E) : Prop :=
  ∀ e, G.endAt e 0 ≠ G.endAt e 1

/-- Every vertex has even degree (incidences counted with multiplicity). -/
def Eulerian (G : LoopMultigraph V E) : Prop :=
  ∀ v, Even (G.degree v)

/-- The edge `e` is incident with the vertex `v`. -/
def Incident (G : LoopMultigraph V E) (v : V) (e : E) : Prop :=
  ∃ i : Fin 2, G.endAt e i = v

/-- In a loopless graph the transitions prescribed at each vertex form a family of
pairwise disjoint pairs of incident edges. -/
structure TransitionSystem (G : LoopMultigraph V E) where
  /-- The transitions prescribed at a vertex. -/
  trans : V → Finset (Finset E)
  card_eq_two : ∀ v, ∀ t ∈ trans v, t.card = 2
  incident : ∀ v, ∀ t ∈ trans v, ∀ e ∈ t, Incident G v e
  disjoint : ∀ v, ∀ t ∈ trans v, ∀ t' ∈ trans v, t ≠ t' → Disjoint t t'

/-- A colouring of the edges with four colours whose colour classes are even subgraphs and in
which the two edges of every transition receive different colours.  Its colour classes form a
partition of `E(G)` into at most four even subgraphs compatible with `T`. -/
def IsCompatibleEvenColouring (G : LoopMultigraph V E) (T : TransitionSystem G)
    (c : E → Fin 4) : Prop :=
  (∀ k : Fin 4, G.IsEvenEdgeSet (Finset.univ.filter fun e ↦ c e = k)) ∧
    ∀ v, ∀ t ∈ T.trans v, ∀ e ∈ t, ∀ f ∈ t, e ≠ f → c e ≠ c f

/-- The edges of `S` join `u` and `w` by a walk. -/
def JoinedBy (G : LoopMultigraph V E) (S : Finset E) : V → V → Prop :=
  Relation.ReflTransGen fun x y ↦
    ∃ e ∈ S, (G.endAt e 0 = x ∧ G.endAt e 1 = y) ∨ (G.endAt e 1 = x ∧ G.endAt e 0 = y)

/-- A spanning tree is a connected spanning edge set with `|V| - 1` edges. -/
def IsSpanningTree (G : LoopMultigraph V E) (S : Finset E) : Prop :=
  (∀ u w, JoinedBy G S u w) ∧ S.card + 1 = Fintype.card V

/-- The multigraph has `k` pairwise edge-disjoint spanning trees. -/
def HasDisjointSpanningTrees (G : LoopMultigraph V E) (k : ℕ) : Prop :=
  ∃ T : Fin k → Finset E, (∀ t, IsSpanningTree G (T t)) ∧
    ∀ s t, s ≠ t → Disjoint (T s) (T t)

/-- The edge cut of a vertex set. -/
def edgeCut (G : LoopMultigraph V E) (X : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ (G.endAt e 0 ∈ X) ≠ (G.endAt e 1 ∈ X)

/-- Every nonempty proper vertex subset is left by at least `k` edges. -/
def IsKEdgeConnected (G : LoopMultigraph V E) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → k ≤ (edgeCut G X).card

variable {G : LoopMultigraph V E}

/-- Incidence can be decided by checking the two ends of the edge. -/
instance decidableIncident (G : LoopMultigraph V E) (v : V) : DecidablePred (Incident G v) :=
  fun e ↦ inferInstanceAs (Decidable (∃ i : Fin 2, G.endAt e i = v))

/-- A circuit decomposition is compatible with `T` if none of its circuits contains both edges
of a transition of `T`. -/
def CompatibleWith (S : G.OrdinaryCircuitDecomposition) (T : TransitionSystem G) : Prop :=
  ∀ C ∈ S.circuits, ∀ v, ∀ t ∈ T.trans v, ¬ t ⊆ C.edges

/-- With loops we pair incidences at a vertex. Each incidence occurs in at most one pair,
and the two incidences of a pair belong to distinct edges. -/
structure LoopTransitionSystem (G : LoopMultigraph V E) where
  /-- The transitions prescribed at a vertex, as sets of incidences. -/
  trans : V → Finset (Finset (E × Fin 2))
  card_eq_two : ∀ v, ∀ t ∈ trans v, t.card = 2
  at_vertex : ∀ v, ∀ t ∈ trans v, ∀ x ∈ t, G.endAt x.1 x.2 = v
  distinct : ∀ v, ∀ t ∈ trans v, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x.1 ≠ y.1
  disjoint : ∀ v, ∀ t ∈ trans v, ∀ t' ∈ trans v, t ≠ t' → Disjoint t t'

/-- A partition into at most four even subgraphs compatible with a loop transition system. -/
def IsLoopCompatibleEvenColouring (G : LoopMultigraph V E) (T : LoopTransitionSystem G)
    (c : E → Fin 4) : Prop :=
  (∀ k : Fin 4, G.IsEvenEdgeSet (Finset.univ.filter fun e ↦ c e = k)) ∧
    ∀ v, ∀ t ∈ T.trans v, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c x.1 ≠ c y.1

/-- A circuit decomposition is compatible with `T` if no circuit contains the edges of both
incidences of a transition. -/
def LoopCompatibleWith (S : G.OrdinaryCircuitDecomposition) (T : LoopTransitionSystem G) :
    Prop :=
  ∀ C ∈ S.circuits, ∀ v, ∀ t ∈ T.trans v, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
    ¬ (x.1 ∈ C.edges ∧ y.1 ∈ C.edges)

end CompatibleDecompositions
end GraphPuzzles

namespace GraphPuzzles.CompatibleDecompositions.GP35

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A transition of a decomposition at `v` is the pair of edges of one circuit at `v`. -/
def IsTransitionAt (S : G.OrdinaryCircuitDecomposition) (v : V) (t : Finset E) : Prop :=
  (∃ C ∈ S.circuits, C.edges.filter (Incident G v) = t) ∧ t.card = 2

/-- Every partial system has a compatible circuit decomposition. A decomposition exists,
and every decomposition has a partner sharing no transition. For each edge, the circuit
through it in the first decomposition is absent from the second. This distinguishes the
decompositions whenever there is an edge, independently of the ordering of their lists. -/
def CircuitConclusion (G : LoopMultigraph V E) : Prop :=
  (∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) ∧
  Nonempty G.OrdinaryCircuitDecomposition ∧
  ∀ S : G.OrdinaryCircuitDecomposition, ∃ S' : G.OrdinaryCircuitDecomposition,
    (∀ v t, IsTransitionAt S v t → ¬ IsTransitionAt S' v t) ∧
    ∀ e : E, ∃ C ∈ S.circuits, e ∈ C.edges ∧ ∀ C' ∈ S'.circuits, C'.edges ≠ C.edges

/-- **Theorem 1.1.** The four even colour classes separate every prescribed pair. -/
theorem theorem_1_1 (hloop : Loopless G) (hEul : Eulerian G)
    (hT6 : HasDisjointSpanningTrees G 6) (T : TransitionSystem G) :
    ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c := by sorry

/-- **Corollary 1.2.** Six edge-disjoint spanning trees suffice for compatible circuit
decompositions and for a mutually compatible pair. -/
theorem corollary_1_2 (hloop : Loopless G) (hEul : Eulerian G)
    (hT6 : HasDisjointSpanningTrees G 6) : CircuitConclusion G := by sorry

/-- **Corollary 1.2.** The same conclusions hold under 11-edge-connectivity. -/
theorem corollary_1_2_edgeConnected (hloop : Loopless G) (hEul : Eulerian G)
    (h11 : IsKEdgeConnected G 11) : CircuitConclusion G := by sorry

/-- **Corollary 1.2.** The thresholds 11 and 12 agree for Eulerian graphs. -/
theorem corollary_1_2_eleven_iff_twelve (hEul : Eulerian G) :
    IsKEdgeConnected G 11 ↔ IsKEdgeConnected G 12 := by sorry

/-- **Corollary 1.3.** With loops, six edge-disjoint spanning trees give both a
compatible partition into at most four even parts and a compatible circuit decomposition. -/
theorem corollary_1_3 (hEul : Eulerian G) (hT6 : HasDisjointSpanningTrees G 6)
    (T : LoopTransitionSystem G) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T := by sorry

/-- **Corollary 1.3.** The same conclusions hold under 12-edge-connectivity. -/
theorem corollary_1_3_edgeConnected (hEul : Eulerian G) (h12 : IsKEdgeConnected G 12)
    (T : LoopTransitionSystem G) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T := by sorry

end GraphPuzzles.CompatibleDecompositions.GP35
