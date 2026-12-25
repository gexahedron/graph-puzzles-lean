module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Relation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card

/-!
# Graph Puzzles III.4. Strong even-cycle decompositions of cubic line graphs

For a finite connected bridgeless loopless cubic multigraph, every subdivision of its line
graph with an even number of edges has an edge partition into even cycles. Taking every
path length equal to one gives Markström's conjecture, since the line graph has twice as
many edges as the original graph. The signed version answers the question of Máčajová and
Mazák for connected graphs. Any assignment of bits to the line graph's edges that sums
to zero modulo two admits a cycle partition with sum zero on each cycle.

We compare Theorem 1.1, Corollary 1.2 and the unmarked case of Theorem 2.2. The marked
generalization and the algorithms of Theorem 1.3 are outside this comparison.
Parallel edges are distinct. Two parallel edges of the original graph give two edges in
its line graph, one at each shared vertex. A cycle can therefore have length two.
Connectivity by cuts includes the empty graph, whose decomposition is empty.
-/

@[expose] public section

namespace GraphPuzzles

/-- A finite multigraph with two numbered ends on each labelled edge. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge together with one of its two numbered ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2

/-- The vertex at the given end of a labelled edge. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2

/-- Half-edges incident with a vertex. A loop contributes both of its numbered ends. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) :=
  {h : HalfEdge E // G.vertex h = v}

instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counted in half-edge incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ :=
  Fintype.card (G.halfEdgesAt v)

universe u_5 u_6

variable {V : Type u_5} {E : Type u_6} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

/-- The ordinary natural-number degree of `v` in an edge set. Edge ends are counted, so this
definition also has the standard behavior for multigraphs. -/
def degreeIn (F : Finset E) (v : V) : ℕ :=
  ((F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h ↦ G.endAt h.1 h.2 = v).card

/-- Two labelled edges meet if some numbered end of one has the same vertex as some numbered
end of the other. -/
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

/-- An ordinary circuit is a nonempty connected edge set with degree two at each of its
incident vertices. -/
structure OrdinaryCircuit where
  edges : Finset E
  nonempty : edges.Nonempty
  connected : G.EdgeConnected edges
  twoRegular : ∀ v : V, v ∈ G.edgeSupport edges → G.degreeIn edges v = 2

/-- A partition of all labelled edges into ordinary connected 2-regular circuits. -/
structure OrdinaryCircuitDecomposition where
  circuits : List G.OrdinaryCircuit
  coveredOnce : ∀ e : E, (circuits.filter fun C ↦ e ∈ C.edges).length = 1

end LoopMultigraph

/-- The two elements encode edge signs. Addition computes parity. -/
abbrev F₂ := ZMod 2

end GraphPuzzles

namespace GraphPuzzles
namespace LoopMultigraph

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LoopMultigraph V E)

/-- In a connected graph every two-colouring constant along the edges is constant. -/
def IsConnected : Prop :=
  ∀ c : V → Bool, (∀ e, c (H.endAt e 0) = c (H.endAt e 1)) → ∀ u w, c u = c w

end LoopMultigraph
end GraphPuzzles

namespace GraphPuzzles.LoopMultigraph

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

-- The imported modules synthesize separate proofs of NeZero (1 + 1) for
-- the numerals in Fin 2. Name each proof here so Lean does not share it
-- across definitions when checking this single file.
theorem IsBridgeless._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsBridgeless._proof_1

/-- The ends of every edge receive the same colour under every two-colouring
constant along the other edges. Loops satisfy this condition automatically. -/
def IsBridgeless (H : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (H.endAt f 0) = c (H.endAt f 1)) →
    c (H.endAt e 0) = c (H.endAt e 1)

end GraphPuzzles.LoopMultigraph

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

theorem lineGraph._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] lineGraph._proof_1

section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edges of the line graph `L(G)` are unordered pairs of distinct half-edges of `G`
at a common vertex. -/
def LEdge (G : LoopMultigraph V E) : Type _ :=
  {q : Sym2 (HalfEdge E) // ¬ q.IsDiag ∧ ∀ h ∈ q, ∀ h' ∈ q, G.vertex h = G.vertex h'}

noncomputable instance (G : LoopMultigraph V E) : Fintype (LEdge G) := by
  unfold LEdge; classical exact Subtype.fintype _

noncomputable instance (G : LoopMultigraph V E) : DecidableEq (LEdge G) :=
  Classical.decEq _

/-- The line graph `L(G)` has vertex set `E(G)`. The edge `{h, h'}` joins the edges of `h` and `h'`.
Choosing a representative of the unordered pair only fixes the numbering of its ends. -/
noncomputable def lineGraph (G : LoopMultigraph V E) : LoopMultigraph E (LEdge G) where
  endAt q i := (if i = 0 then (Quot.out q.1).1 else (Quot.out q.1).2).1

end

section

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]

/-- Vertices of the subdivision, with all original vertices and `ℓ x - 1` new ones per edge. -/
abbrev SubVert (W : Type*) {X : Type*} (ℓ : X → ℕ) : Type _ := W ⊕ (Σ x : X, Fin (ℓ x - 1))

/-- On the path replacing edge `x`, positions `0` and `ℓ x` give its two original ends. Each
intermediate position gives a distinct new vertex. -/
def subVert (H : LoopMultigraph W X) (ℓ : X → ℕ) (x : X) (k : ℕ) : SubVert W ℓ :=
  if h0 : k = 0 then Sum.inl (H.endAt x 0)
  else if h : k < ℓ x then Sum.inr ⟨x, ⟨k - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) h⟩⟩
  else Sum.inl (H.endAt x 1)

/-- In this subdivision of `H`, edge `x` becomes a path of length `ℓ x`. Its edge `⟨x, j⟩`
joins vertices `j` and `j + 1` on that path. -/
def subdivide (H : LoopMultigraph W X) (ℓ : X → ℕ) :
    LoopMultigraph (SubVert W ℓ) (Σ x : X, Fin (ℓ x)) where
  endAt e i := if i = 0 then subVert H ℓ e.1 e.2 else subVert H ℓ e.1 (e.2 + 1)

/-- A signed even-cycle decomposition of `(H, σ)` partitions its edges
into cycles (connected `2`-regular subgraphs) of parity `0`. -/
def HasSignedECD (H : LoopMultigraph W X) (σ : X → F₂) : Prop :=
  ∃ D : H.OrdinaryCircuitDecomposition, ∀ C ∈ D.circuits, ∑ x ∈ C.edges, σ x = 0

/-- Every signing with even total parity admits a decomposition into
cycles of even parity. -/
def HasECDForEveryEvenSigning (H : LoopMultigraph W X) : Prop :=
  ∀ σ : X → F₂, (∑ x, σ x) = 0 → HasSignedECD H σ

/-- An even-cycle decomposition partitions the edges into cycles of even length. -/
def HasEvenCycleDecomposition (H : LoopMultigraph W X) : Prop :=
  ∃ D : H.OrdinaryCircuitDecomposition, ∀ C ∈ D.circuits, Even C.edges.card

/-- `H` is strongly even-cycle decomposable if every subdivision of `H` with an even number
of edges has an even-cycle decomposition. -/
def StronglyEvenCycleDecomposable (H : LoopMultigraph W X) : Prop :=
  ∀ ℓ : X → ℕ, (∀ x, 1 ≤ ℓ x) → Even (∑ x, ℓ x) → HasEvenCycleDecomposition (subdivide H ℓ)

end

end GraphPuzzles.EvenCycles

namespace GraphPuzzles.EvenCycles.GP34

open GraphPuzzles LoopMultigraph EvenCycles
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.1** (`thm:main`). For every finite connected bridgeless loopless cubic
multigraph `G`, the line graph `L(G)` is strongly even-cycle decomposable. -/
theorem theorem_1_1 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    StronglyEvenCycleDecomposable (lineGraph G) := by sorry

/-- **Corollary 1.2** (`cor:markstrom`, Markström's conjecture). For every finite connected
bridgeless loopless cubic multigraph `G`, the line graph `L(G)` admits an even-cycle
decomposition. -/
theorem corollary_1_2 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    HasEvenCycleDecomposition (lineGraph G) := by sorry

/-- **Theorem 2.2 with `M = ∅`** (the question of Máčajová and Mazák). For a finite connected
bridgeless loopless cubic multigraph `G` and every signing `σ` of `L(G)` whose values sum to `0`,
the edges of `L(G)` can be partitioned into cycles on each of which `σ` sums to `0`. -/
theorem theorem_2_2_line_graph (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    HasECDForEveryEvenSigning (lineGraph G) := by sorry

end GraphPuzzles.EvenCycles.GP34
