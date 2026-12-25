# Planarity (for Graph Puzzles V.4, golden snark flow polynomials)

Planarity facts used in Section 3 (proof of Theorem `thm:golden`, equality case) and in
Corollary `cor:conjugate-eq` of [Graph Puzzles V.4](https://hexagonmath.org/2612.04783v1). Graphs are
`GraphPuzzles.LoopMultigraph`s (loops and multiple edges allowed). All statements are collected
in `Claims.lean`; `Audit.lean` checks that each depends only on `propext`, `Classical.choice`,
`Quot.sound`.

## Definition

Planarity is combinatorial (Mohar–Thomassen, *Graphs on Surfaces*, §3.2–3.3; Lando–Zvonkin,
*Graphs on Surfaces and Their Applications*, §1.3). The half-edges of `G` are `E × Fin 2`; the
end reversal `α` exchanges `(e, 0)` and `(e, 1)`. A rotation system (`RotationSystem G`) is a
permutation `σ` of the half-edges that keeps the vertex and acts transitively on the half-edges
at each vertex. The faces are the cycles of `σ * α`. `IsPlanar G` says that some rotation system
has Euler characteristic 2 on each component:

`|V| − |E| + #faces = 2 · #components`

(an isolated vertex counts as one face). `isPlanar_iff_map` restates it as the map equation
`#cycles σ + #cycles (σ α) = #cycles α + 2 · #orbits⟨σ, α⟩`; the inequality `≤` (genus ≥ 0)
holds for every rotation system (`euler_inequality`).

| Paper | Declaration |
|---|---|
| P1, P8: subgraphs (in particular components, a copy of `G` in a disjoint union) of planar graphs are planar | `Claims.isPlanar_of_subgraph`, `Claims.isPlanar_deleteEdge`, `Claims.isPlanar_congr` |
| P4: a multigraph is planar iff its closed vertex sets (unions of components) are | `Claims.isPlanar_iff_union_of_components` |
| P3: digon reduction / suppression of a degree-2 vertex (contraction of a non-loop edge) | `Claims.isPlanar_contract` |
| P3: `Θ₃` is planar; adding a parallel edge, a loop, an edge to an isolated vertex, an edge inside a face | `Claims.isPlanar_Theta3`, `Claims.isPlanar_addEdge_parallel`, `…_loop`, `…_isolated`, `…_of_face` |
| P5: 2-sum along non-bridges (3-edge-connectivity step) | `Claims.isPlanar_twoSum` |
| P7: `K3,3` and `K5` are not planar; a graph with a `K3,3` or `K5` minor is not planar | `Claims.not_isPlanar_K33`, `Claims.not_isPlanar_K5`, `Claims.not_isPlanar_of_minor_K33`, `…_K5` |
| minors of planar graphs are planar (Diestel, Prop. 4.4.1) | `Claims.isPlanar_of_minor` |
| P6: Kuratowski's theorem, hard direction, for loopless 3-connected multigraphs (Wagner's minor form, Diestel Lemma 4.4.3) | `Claims.kuratowski`, `Claims.exists_minor_of_not_isPlanar` |
| contractible edges in 3-connected graphs (Diestel, Lemma 3.2.1) | `Claims.exists_contractible_edge` |
| `K4` is planar (base case) | `Claims.isPlanar_K4` |
| P6: a simple 3-edge-connected cubic graph is 3-connected | `Claims.isThreeConnected_of_cubic` |
| P6: the edge choice — a non-planar 3-edge-connected simple cubic `G` is `K3,3` or has an edge `uv` with `G − uv` non-planar | `Claims.cubic_edge_choice`, `Claims.exists_not_isPlanar_deleteEdge` |
| P3, P7: suppressing a degree-2 vertex reflects planarity (`H` planar ⇒ `G − uv` planar) | `Claims.isPlanar_of_isPlanar_suppress` |
| Euler bounds `|E| + 6 ≤ 3|V|`, `|E| + 4 ≤ 2|V|` (simple, resp. bipartite) | `Claims.card_edges_add_six_le`, `Claims.card_edges_add_four_le` |

## Kuratowski (P6)

Route: Thomassen (1980) in the form of Diestel, *Graph Theory*, Lemma 4.4.3: a 3-connected graph
without `K5` and `K3,3` minors is planar. Induction on the number of edges
(`Kuratowski.lean`): a parallel edge is deleted and put back beside its twin; a simple graph on
four vertices is a subgraph of `K4` (`K4.lean`; the four faces of the explicit rotation of `K4`
are a finite check by `decide`); otherwise a contractible edge `e` exists (Diestel Lemma 3.2.1,
`Contractible.lean`), `G/e` is planar by induction (minors of `G/e` are minors of `G`,
`Lift.lean`), and Thomassen's step `isPlanar_of_planar_contract` (`Step.lean`) gives a planar
rotation of `G`. The step follows Diestel's proof: in the planar map of `G/e` delete the merged
vertex `v`; the faces at `v` merge into one face `C` through all neighbours of `v`
(`Link.lean`, using that faces of 2-connected planar maps are simple, `FaceSimple.lean`); the
neighbours of `x` and of `y` on `C` either alternate (a `K3,3` minor), or share three vertices
(a `K5` minor) (`HubCycle.lean`, `Alternation.lean`), or the neighbours of `y` lie in one segment
of `C` between consecutive neighbours of `x`; then the rotation at `v` has exactly two label
changes after flipping parallel edges at the segment ends, and `v` splits back into `x` and `y`
(`isPlanar_of_split`, `Split.lean`).

## The edge choice of the paper (P6)

The paper takes a `K3,3` subdivision `S` in `G` and an edge `uv` outside `S`. Here
(`Sparse.lean`, `Cubic.lean`) a minor model `M` of `K3,3` or `K5` is given a sparse support `D`:
the model edges and a spanning tree of each branch set, so `|D| + |V(K)| ≤ |E(K)| + |V(G)|`. An
edge outside `D` can be deleted keeping the model. If `D = E`, then `2|E| = 3|V|` gives
`|V| ≤ 6` for `K3,3` (so `M` is an isomorphism) and `|V| ≤ 10` for `K5`. In the `K5` case every
branch set has at least two vertices (one vertex cannot carry four model edges), so some branch
set has exactly two vertices `p`, `q`; each carries two of the four model edges, and the split
`{p}`, `{q}` gives a `K3,3` model (Diestel, proof of Lemma 4.4.2). `Cubic3.lean` proves that a
simple 3-edge-connected cubic graph is 3-connected by counting the edges of four cuts.

## Deviations

* Planarity is defined by rotation systems (combinatorial maps) instead of drawings in the plane.
  The equivalence with topological planarity (Heffter–Edmonds–Ringel) is not formalized.
* Kuratowski is stated for minors (`MinorModel`, Wagner's form) and for 3-connected graphs
  (Diestel's Lemma 4.4.3), not for subdivisions of arbitrary graphs. The paper applies it to a
  3-edge-connected simple cubic graph, which is 3-connected. The passage from a `K5`/`K3,3`
  minor to a `K3,3` subdivision in a cubic graph (Diestel, Lemma 4.4.2) is not formalized; the
  paper's choice of an edge `uv` outside a `K3,3` subdivision is replaced by the minor-counting
  argument above, which gives the paper's conclusion for its graphs.
* 3-edge-connectivity is stated in colouring form (`IsThreeEdgeConnected`: deleting any two
  edges leaves every edge-constant two-colouring constant), like the project's `IsConnected`.
* The final finite check that the explicit rotation of `K4` has four faces is a kernel `decide`
  (`K4.lean`).
* The 2-sum is stated for the explicit gluing `twoSum G₁ f₁ G₂ f₂` with `f₁` not a bridge.
* `GoldenIdentity.Claims.golden_identity` proves Tutte's golden identity (P2).
* The four-colour theorem ("snarks are non-planar") is out of scope.
