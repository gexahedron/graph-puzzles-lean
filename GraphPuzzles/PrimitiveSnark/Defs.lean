module

public import GraphPuzzles.FinGraph.FinGraphIso
public import GraphPuzzles.FinGraph.FinGraphColouring
public import GraphPuzzles.Factorization.Bicritical.FactorParity

@[expose] public section

/-!
# Primitive snarks: definitions and statements

Definitions and statements for
*Graph Puzzles IV.5-preview: The Petersen graph is the only 2-connected primitive snark*. The paper follows
Nedela–Škoviera (*Decompositions and reductions of snarks*, JGT 22 (1996), Section 2) and
Karabáš–Máčajová–Nedela (*6-decomposition of snarks*, EJC 34 (2013), Section 2).

## Model

All graphs and multipoles are `FinGraph`s: a finite set of vertex labels `Vs`, a finite set of
edge labels `Es` and a function `ends` giving the two numbered ends of every edge.  An end of an
edge whose label is not in `Vs` is a **free end**.  So an edge with one free end is a dangling
edge, an edge with two free ends is an isolated edge, and loops and parallel edges are allowed.
A **multipole** is a `FinGraph` in which every vertex is incident with exactly three ends
(`FinGraph.IsCubic`), a **`k`-pole** is a multipole with `k` free ends, and a **cubic graph** is
a `0`-pole (`IsCubicGraph`).  A **colouring** is `FinGraph.IsColouring`: every edge, dangling and
isolated edges included, gets one of the three nonzero colours of `Color = 𝔽₂²`, and the three
ends at every vertex get three different colours.  `G.pole X` is the multipole `M_X` of the
paper: vertex set `X`, the edges of `G[X]`, and the edges of `δ(X)` as dangling edges.

## Junctions

For a bijection `σ` between the free ends of `M` and of `N`, `junction M N σ` is the cubic graph
`M * N` of the paper: the disjoint union of `M` and `N` (vertex and edge labels of `M` become
even, those of `N` odd), in which each free end of `M` is identified with the corresponding free
end of `N`.  Its edges are the *threads*: the classes of edges of `M` and `N` under the gluing of
matched free ends.  A thread containing no end at a vertex is a circle without vertices and is
discarded; every other thread has exactly two ends at vertices, which are the ends of the
corresponding edge of the junction.  Each thread is labelled by the smallest tagged label among
its edges.
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph

/-! ## Multipoles -/

/-- The free ends of a multipole: the numbered ends of its edges that are not at a vertex. -/
def freeEnds (M : FinGraph) : Finset (ℕ × Fin 2) :=
  M.halfEdges.filter fun h ↦ M.ends h.1 h.2 ∉ M.Vs

/-- A `k`-pole: every vertex is incident with exactly three ends, and there are `k` free ends. -/
def IsKPole (M : FinGraph) (k : ℕ) : Prop := M.IsCubic ∧ (freeEnds M).card = k

/-- A cubic graph (a `0`-pole); loops and multiple edges are allowed. -/
def IsCubicGraph (G : FinGraph) : Prop := G.IsClosed ∧ G.IsCubic

/-- A snark: a cubic graph that is not colourable.  No connectivity or girth condition. -/
def IsSnark (G : FinGraph) : Prop := IsCubicGraph G ∧ ¬ G.Colourable

/-! ## Junctions -/

/-- Labels of the left part of a disjoint union. -/
def tagL (a : ℕ) : ℕ := 2 * a

/-- Labels of the right part of a disjoint union. -/
def tagR (a : ℕ) : ℕ := 2 * a + 1

section Junction

variable (M N : FinGraph) (σ : freeEnds M ≃ freeEnds N)

/-- The tagged edge labels of the disjoint union of `M` and `N`. -/
def unionEdges : Finset ℕ := M.Es.image tagL ∪ N.Es.image tagR

/-- Two tagged edges meet at a pair of free ends matched by `σ`. -/
def Glued (a b : ℕ) : Prop :=
  ∃ h : freeEnds M, (a = tagL h.1.1 ∧ b = tagR (σ h).1.1) ∨ (b = tagL h.1.1 ∧ a = tagR (σ h).1.1)

open Classical in
/-- The thread of a tagged edge: the tagged edges joined to it by a chain of gluings. -/
noncomputable def thread (a : ℕ) : Finset ℕ :=
  (unionEdges M N).filter fun b ↦ Relation.EqvGen (Glued M N σ) a b

/-- The vertex of the disjoint union at the numbered end `i` of a tagged edge, if that end is at
a vertex. -/
def tagEnd (a : ℕ) (i : Fin 2) : Option ℕ :=
  if a % 2 = 0 then
    (if M.ends (a / 2) i ∈ M.Vs then some (tagL (M.ends (a / 2) i)) else none)
  else
    (if N.ends (a / 2) i ∈ N.Vs then some (tagR (N.ends (a / 2) i)) else none)

/-- The ends at vertices of the edges of a thread, encoded as `2 a + i` for end `i` of the
tagged edge `a`. -/
noncomputable def threadEnds (a : ℕ) : Finset ℕ :=
  ((thread M N σ a ×ˢ (univ : Finset (Fin 2))).filter fun p ↦ (tagEnd M N p.1 p.2).isSome).image
    fun p ↦ 2 * p.1 + p.2

/-- The vertex at an encoded end. -/
def codeVertex (c : ℕ) : ℕ :=
  (tagEnd M N (c / 2) ⟨c % 2, Nat.mod_lt _ two_pos⟩).getD 0

open Classical in
/-- **The junction `M * N` for the bijection `σ` of free ends.**  Vertices: the vertices of `M`
and `N` (tagged).  Edges: one for every thread that has an end at a vertex, labelled by the
smallest tagged edge of the thread; its two ends are the smallest and the largest of the
(encoded) ends of the thread at vertices.  Threads without ends at vertices (circles made of
isolated edges) are discarded. -/
noncomputable def junction : FinGraph where
  Vs := M.Vs.image tagL ∪ N.Vs.image tagR
  Es := (unionEdges M N).filter fun a ↦
    (∀ b ∈ thread M N σ a, a ≤ b) ∧ (threadEnds M N σ a).Nonempty
  ends a i :=
    if h : (threadEnds M N σ a).Nonempty then
      codeVertex M N (if i = 0 then (threadEnds M N σ a).min' h else (threadEnds M N σ a).max' h)
    else 0

end Junction

/-- A multipole all of whose free ends lie on dangling edges whose other end is at a vertex (no
isolated edges), as for `G.pole X`. -/
def IsPoleLike (P : FinGraph) : Prop :=
  ∀ h ∈ freeEnds P, P.ends h.1 (Fin.rev h.2) ∈ P.Vs

/-- **Explicit form of a junction `P * M'` with a pole-like `P`** (an auxiliary construction, not
used in the statements).  Every thread of such a junction is either an edge of `P` with both
ends at vertices or contains exactly one edge of `M'`; the latter is attached, at each of its
free ends `h`, to the end at a vertex of the dangling edge of `P` matched with `h`.  Vertex and
edge labels are tagged as in `junction`. -/
def attachPole (P M' : FinGraph) (σ : freeEnds P ≃ freeEnds M') : FinGraph where
  Vs := P.Vs.image tagL ∪ M'.Vs.image tagR
  Es := (P.Es.filter fun e ↦ ∀ i, P.ends e i ∈ P.Vs).image tagL ∪ M'.Es.image tagR
  ends a i :=
    if a % 2 = 0 then tagL (P.ends (a / 2) i)
    else if M'.ends (a / 2) i ∈ M'.Vs then tagR (M'.ends (a / 2) i)
    else if h : (a / 2, i) ∈ freeEnds M' then
      tagL (P.ends (σ.symm ⟨(a / 2, i), h⟩).1.1 (Fin.rev (σ.symm ⟨(a / 2, i), h⟩).1.2))
    else 0

/-- `G = M * N`: the cubic graph `G` is isomorphic to a junction of `M` and `N`. -/
def IsJunctionOf (G M N : FinGraph) : Prop :=
  ∃ σ : freeEnds M ≃ freeEnds N, Nonempty (Iso G (junction M N σ))

/-! ## Reductions -/

/-- The `k`-pole `N'` of a `k`-reduction: isolated edges, together with one vertex incident
with three dangling edges if `k` is odd and `k > 1`; for `k = 1`, a vertex with a loop and a
dangling edge.  (The label `1` is not a vertex, so ends at `1` are free.) -/
def reductionPole (k : ℕ) : FinGraph :=
  if k = 1 then
    ⟨{0}, {0, 1}, fun e i ↦ if e = 0 then 0 else if i = 0 then 0 else 1⟩
  else if k % 2 = 1 then
    ⟨{0}, range ((k - 3) / 2 + 3), fun e i ↦ if e < 3 then (if i = 0 then 0 else 1) else 1⟩
  else
    ⟨∅, range (k / 2), fun _ _ ↦ 1⟩

/-- `R` is a reduction of `G`: `G = M * N` for two `k`-poles with `M` not colourable, and
`R = M * N'` for the `k`-pole `N'` of `reductionPole k` (and some bijection of free ends).  Such
an `R` is a snark. -/
def IsReduction (G R : FinGraph) : Prop :=
  ∃ (k : ℕ) (M N : FinGraph), IsKPole M k ∧ IsKPole N k ∧ IsJunctionOf G M N ∧
    ¬ M.Colourable ∧ ∃ σ' : freeEnds M ≃ freeEnds (reductionPole k),
      R = junction M (reductionPole k) σ'

/-- A snark is **irreducible** if it has no proper reduction, that is, no reduction with fewer
vertices. -/
def Irreducible (G : FinGraph) : Prop := ∀ R, IsReduction G R → G.Vs.card ≤ R.Vs.card

/-! ## Decompositions -/

/-- A **`k`-decomposition** of `G` (Karabáš–Máčajová–Nedela, Section 2): `G = M * N` for two
colourable `k`-poles `M` and `N`, together with colourable `k`-poles `M'`, `N'` (the
complements) such that the junctions `M * M'` and `N * N'` (the factors) are snarks with at
most `|V(G)|` vertices. -/
structure Decomposition (G : FinGraph) where
  /-- The size of the cut. -/
  k : ℕ
  /-- The two parts. -/
  M : FinGraph
  N : FinGraph
  /-- The complements. -/
  M' : FinGraph
  N' : FinGraph
  σ : freeEnds M ≃ freeEnds N
  σ₁ : freeEnds M ≃ freeEnds M'
  σ₂ : freeEnds N ≃ freeEnds N'
  pole_M : IsKPole M k
  pole_N : IsKPole N k
  pole_M' : IsKPole M' k
  pole_N' : IsKPole N' k
  iso : Nonempty (Iso G (junction M N σ))
  col_M : M.Colourable
  col_N : N.Colourable
  col_M' : M'.Colourable
  col_N' : N'.Colourable
  snark₁ : IsSnark (junction M M' σ₁)
  snark₂ : IsSnark (junction N N' σ₂)
  card₁ : (junction M M' σ₁).Vs.card ≤ G.Vs.card
  card₂ : (junction N N' σ₂).Vs.card ≤ G.Vs.card

namespace Decomposition

variable {G : FinGraph} (D : Decomposition G)

/-- The first factor `M * M'`. -/
noncomputable def factor₁ : FinGraph := junction D.M D.M' D.σ₁

/-- The second factor `N * N'`. -/
noncomputable def factor₂ : FinGraph := junction D.N D.N' D.σ₂

/-- A decomposition is proper if both factors have fewer vertices than `G`. -/
def IsProper : Prop := D.factor₁.Vs.card < G.Vs.card ∧ D.factor₂.Vs.card < G.Vs.card

/-- A decomposition at the edge cut `δ(X)`: the parts are `M_X` and `M_Y` for `Y = V(G) \ X`. -/
def IsAt (X : Finset ℕ) : Prop := D.M = G.pole X ∧ D.N = G.pole (G.Vs \ X)

end Decomposition

/-! ## Connectivity -/

/-- The subgraph induced by `X` is connected: `X` is nonempty and every proper nonempty subset
of `X` is left by an edge with both ends in `X`. -/
def InducedConnected (G : FinGraph) (X : Finset ℕ) : Prop :=
  X.Nonempty ∧ ∀ Y ⊆ X, Y.Nonempty → Y ≠ X →
    ∃ e ∈ G.edgesIn X, ¬ (G.ends e 0 ∈ Y ↔ G.ends e 1 ∈ Y)

/-- A connected graph. -/
def Connected (G : FinGraph) : Prop := InducedConnected G G.Vs

/-- A graph is `2`-connected if it is connected, has more than two vertices and has no cut
vertex. -/
def TwoConnected (G : FinGraph) : Prop :=
  Connected G ∧ 2 < G.Vs.card ∧ ∀ v ∈ G.Vs, InducedConnected G (G.Vs.erase v)

/-- No bridge: no edge cut consists of a single edge. -/
def Bridgeless (G : FinGraph) : Prop := ∀ X ⊆ G.Vs, (G.bd X).card ≠ 1

/-- No loops and no parallel edges. -/
def IsSimple (G : FinGraph) : Prop :=
  (∀ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1) ∧
    ∀ e ∈ G.Es, ∀ f ∈ G.Es, e ≠ f →
      ¬ ((G.ends e 0 = G.ends f 0 ∧ G.ends e 1 = G.ends f 1) ∨
        (G.ends e 0 = G.ends f 1 ∧ G.ends e 1 = G.ends f 0))

/-- `z` is a leaf of `G[X]`: a vertex of `X` with exactly one neighbour in `X` (counting a loop
twice). -/
def IsLeafIn (G : FinGraph) (X : Finset ℕ) (z : ℕ) : Prop :=
  z ∈ X ∧ G.degIn (G.edgesIn X) z = 1

/-! ## Primitive snarks -/

/-- **Definition 2.2.** A decomposition is admissible if both factors are bridgeless or `G` is
not `2`-connected. -/
def Decomposition.IsAdmissible {G : FinGraph} (D : Decomposition G) : Prop :=
  (Bridgeless D.factor₁ ∧ Bridgeless D.factor₂) ∨ ¬ TwoConnected G

/-- **Definition 2.2.** A snark is primitive if it is irreducible and has no admissible proper
decomposition. -/
def Primitive (G : FinGraph) : Prop :=
  Irreducible G ∧ ∀ D : Decomposition G, ¬ (D.IsProper ∧ D.IsAdmissible)

/-- A snark is indecomposable if it has no proper decomposition. -/
def Indecomposable (G : FinGraph) : Prop := ∀ D : Decomposition G, ¬ D.IsProper

/-! ## Named graphs -/

/-- The graph with vertex set `{0, …, n - 1}` and edge `e` joining the two entries of the
`e`-th pair of the list. -/
def ofList (n : ℕ) (L : List (ℕ × ℕ)) : FinGraph where
  Vs := range n
  Es := range L.length
  ends e i := if i = 0 then (L.getD e (0, 0)).1 else (L.getD e (0, 0)).2

/-- The Petersen graph `P`: vertices `u_i = i` and `v_i = 5 + i` (`i < 5`), edges `u_i u_{i+1}`,
`u_i v_i` and `v_i v_{i+2}` (indices modulo `5`). -/
def petersen : FinGraph :=
  ofList 10 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    (5, 7), (6, 8), (7, 9), (8, 5), (9, 6)]

/-- The dumbbell graph `Db`: two vertices joined by an edge, with a loop at each of them. -/
def dumbbell : FinGraph := ofList 2 [(0, 0), (1, 1), (0, 1)]

/-- The graph `Q` of Proposition 1.3 on `a, …, f = 0, …, 5`: triangles `abc` and `def`, the edges
`ab` and `ef` doubled, and the bridge `cd`. -/
def graphQ : FinGraph :=
  ofList 6 [(0, 1), (0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (4, 5), (5, 3), (2, 3)]

/-- **The dot product** `G₁ · G₂` (Isaacs; Section 5 of the paper).  `e₁ = a₁b₁` and `e₂ = a₂b₂`
are edges of `G₁` (with `a_j = G₁.ends e_j 0`, `b_j = G₁.ends e_j 1`), `x` and `y` are adjacent
vertices of `G₂`, `x₁, x₂` are the further neighbours of `x` and `y₁, y₂` those of `y`.  The
product is the disjoint union of `G₁ - {a₁b₁, a₂b₂}` and `G₂ - {x, y}` with the edges `a₁x₁`,
`b₁x₂`, `a₂y₁`, `b₂y₂` added.  Vertex labels: `tagL` on `G₁`, `tagR` on `G₂`; edge labels:
`4e` on `G₁`, `4e + 1` on `G₂`, and `2, 3, 6, 7` for the four new edges. -/
def dotProduct (G₁ G₂ : FinGraph) (e₁ e₂ x y x₁ x₂ y₁ y₂ : ℕ) : FinGraph where
  Vs := G₁.Vs.image tagL ∪ ((G₂.Vs.erase x).erase y).image tagR
  Es := ((G₁.Es.erase e₁).erase e₂).image (fun e ↦ 4 * e) ∪
    (G₂.edgesIn ((G₂.Vs.erase x).erase y)).image (fun e ↦ 4 * e + 1) ∪ {2, 3, 6, 7}
  ends e i :=
    if e = 2 then (if i = 0 then tagL (G₁.ends e₁ 0) else tagR x₁)
    else if e = 3 then (if i = 0 then tagL (G₁.ends e₁ 1) else tagR x₂)
    else if e = 6 then (if i = 0 then tagL (G₁.ends e₂ 0) else tagR y₁)
    else if e = 7 then (if i = 0 then tagL (G₁.ends e₂ 1) else tagR y₂)
    else if e % 4 = 0 then tagL (G₁.ends (e / 4) i)
    else tagR (G₂.ends (e / 4) i)

/-- The first dot product of two copies of `P`: remove `u₀u₁` and `u₂u₃` from the first copy and
the adjacent vertices `u₀, u₁` from the second (further neighbours `u₄, v₀` and `u₂, v₁`). -/
def blanusa₁ : FinGraph := dotProduct petersen petersen 0 2 0 1 4 5 2 6

/-- The second dot product of two copies of `P`: remove `u₀u₁` and `u₃v₃` from the first copy. -/
def blanusa₂ : FinGraph := dotProduct petersen petersen 0 8 0 1 4 5 2 6

/-! ## The census of small snarks (an input) -/

/-- **The census of small snarks**, an input of Theorem 1.1 and Corollary 1.2. It is a finite
fact, checked by computer enumeration, and is not formalized here.
1. Among the connected cubic graphs of girth at least five in which every edge cut with at least
   two vertices on each side has at least four edges, the only snarks with at most `18` vertices
   are the Petersen graph (`10` vertices) and the two Blanuša snarks (`18` vertices)
   (Nedela–Škoviera 1996, p. 276; Brinkmann–Goedgebeur–Hägglund–Markström 2013).
2. The Petersen graph is the smallest bridgeless snark: every bridgeless cubic graph (multiple
   edges allowed) with fewer than ten vertices is colourable. The paper uses this folklore fact
   without a citation. -/
structure SmallSnarkCensus : Prop where
  upTo18 : ∀ G : FinGraph, IsCubicGraph G → Connected G → G.Girth5 →
    (∀ S ⊆ G.Vs, 2 ≤ S.card → 2 ≤ (G.Vs \ S).card → 4 ≤ (G.bd S).card) →
    G.Vs.card ≤ 18 → ¬ G.Colourable →
    Nonempty (Iso G petersen) ∨ Nonempty (Iso G blanusa₁) ∨ Nonempty (Iso G blanusa₂)
  below10 : ∀ G : FinGraph, IsCubicGraph G → Bridgeless G → G.Vs.card < 10 → G.Colourable

/-! ## Statements -/

/-- **Theorem 1.1.** Let `G` be a `2`-connected irreducible snark other than the Petersen graph.
Then `G` has an edge cut whose two sides induce connected subgraphs containing cycles, and a
proper decomposition at this cut in which both factors are simple `2`-connected snarks and both
complements have at most nine vertices. -/
def MainStatement : Prop :=
  ∀ G : FinGraph, IsSnark G → TwoConnected G → Irreducible G → IsEmpty (Iso G petersen) →
    ∃ X ⊆ G.Vs, InducedConnected G X ∧ G.HasCycle X ∧
      InducedConnected G (G.Vs \ X) ∧ G.HasCycle (G.Vs \ X) ∧
      ∃ D : Decomposition G, D.IsAt X ∧ D.IsProper ∧
        IsSimple D.factor₁ ∧ TwoConnected D.factor₁ ∧
        IsSimple D.factor₂ ∧ TwoConnected D.factor₂ ∧
        D.M'.Vs.card ≤ 9 ∧ D.N'.Vs.card ≤ 9

/-- **Corollary 1.2.** The Petersen graph is the only `2`-connected primitive snark, and the
dumbbell graph is the only primitive snark that is not `2`-connected (up to isomorphism). -/
def CorollaryStatement : Prop :=
  (∀ G : FinGraph, IsSnark G → TwoConnected G → (Primitive G ↔ Nonempty (Iso G petersen))) ∧
    (∀ G : FinGraph, IsSnark G → ¬ TwoConnected G → (Primitive G ↔ Nonempty (Iso G dumbbell)))

/-- **Proposition 1.3.** The Petersen graph has a proper `7`-decomposition in which both factors
are isomorphic to `Q`. -/
def BridgesStatement : Prop :=
  ∃ X ⊆ petersen.Vs, (petersen.bd X).card = 7 ∧
    ∃ D : Decomposition petersen, D.IsAt X ∧ D.k = 7 ∧ D.IsProper ∧
      Nonempty (Iso D.factor₁ graphQ) ∧ Nonempty (Iso D.factor₂ graphQ)

/-- No loops. -/
def Loopless (G : FinGraph) : Prop := ∀ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1

/-- **Remark after Proposition 1.3.** The decomposition of Proposition 1.3 has factors without
loops; together with Theorem 1.1 this shows that every `2`-connected irreducible snark has a
proper decomposition whose factors have no loops, and in particular are not isomorphic to `Db`.
So if only decompositions with a factor `Db` are excluded, no `2`-connected snark is
primitive. -/
def NoDumbbellStatement : Prop :=
  ∀ G : FinGraph, IsSnark G → TwoConnected G → Irreducible G →
    ∃ D : Decomposition G, D.IsProper ∧ Loopless D.factor₁ ∧ Loopless D.factor₂ ∧
      IsEmpty (Iso D.factor₁ dumbbell) ∧ IsEmpty (Iso D.factor₂ dumbbell)

end PrimitiveSnark
end GraphPuzzles
