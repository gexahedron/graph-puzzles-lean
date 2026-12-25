# Integer flows: Hoffman, Tutte, Thomassen, Seymour

General flow results on `GraphPuzzles.LoopMultigraph` (loops and multiple edges allowed),
used by `GraphPuzzles/UniversalFlow`. The divergence `div G f v` (outflow minus inflow) has the
same formula as `CDCLean.FiniteGraph.IsFlow`.

| File | Main declarations |
|---|---|
| `Basic.lean` | `div`, `IsFlow`, `sum_div_eq_cross`, `oddSupport` |
| `Hoffman.lean` | `hoffman`: integral feasible flows under the cut condition (Hoffman 1960) |
| `Tutte.lean` | `tutte_lift`, `tutte_lift_zmod` (Tutte 1954), `exists_circulation`, `exists_parity_flow` |
| `Thomassen.lean` | `exists_sixthRoot_pair`: Thomassen 2014, Prop. 1, in the integer form `(a, b)` |
| `Closure.lean` | `Closable` (2-closure), `exists_pairFlow_of_closable`, `exists_sixFlow_of_pairFlow` |
| `Cuts.lean` | `IsThreeEdgeConnected`, `ConnectedVia`, `exists_value_flow` (Menger, flow form) |
| `SeymourLemma.lean` | `exists_closable_of_threeEdgeConnected` (Seymour's lemma) |
| `Seymour.lean` | `exists_sixFlow_of_isBridgeless`, `seymourSixFlowStatement` |

## Deviations from the sources

* Paths and cycles are never constructed: every path is a `{0, ±1}`-valued function with
  prescribed divergence, obtained from Hoffman's theorem (`exists_value_flow`), and Hoffman's
  theorem itself is proved by induction on `∑ (u - l)` with submodularity of cut capacities.
  Tutte's lifting theorem is derived from Hoffman's theorem.
* Seymour's closure steps add even subgraphs (supports of `ℤ₂`-flows) with at most two new edges
  instead of circuits; their `ℤ₃`-circulations come from Tutte's theorem with `n = 2`.
* Seymour's lemma is proved for 3-edge-connected graphs directly, without the reduction to
  3-connected cubic graphs. The greedy step either closes an edge inside the current part `W`
  through `T`, or attaches a connected even subgraph on a minimal vertex set `X` outside `W` that
  has at most one edge to the rest of `V \ W`; 3-edge-connectivity gives two edges from `X` to
  `W`, and minimality gives two edge-disjoint connections inside `X`.
* The reduction to 3-edge-connected graphs identifies two vertices across an empty cut, or
  contracts one edge of a 2-edge cut, and inducts on the number of vertices.
* Thomassen's Proposition 1 is proved directly in the integer form `(a, b)` used by the paper
  (equation (pairs)), not via complex values.
