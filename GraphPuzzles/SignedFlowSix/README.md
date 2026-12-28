# Signed cubic graphs with flow number 6 and circular flow number close to 4 (Graph Puzzles V.7)

Lean formalization of *Graph Puzzles V.7-preview: Signed cubic graphs with flow number 6 and
circular flow number close to 4*.

```
lake exe cache get
lake --wfail build GraphPuzzles.SignedFlowSix.Audit
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used.

The upper bound in Theorem 1.5 uses the [six-flow theorem](https://arxiv.org/abs/2612.40142)
of Han, Li, Lu and Luo. The declaration `theorem_1_5` takes their statement as an explicit
argument. It says that every flow-admissible signed graph has a nowhere-zero 6-flow.
The counterexamples and the lower bound `theorem_1_5_lower` are independent of this premise.

## The claims (`Claims.lean`, namespace `GraphPuzzles.SignedFlowSix.Claims`)

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.3, Theorem 4.3 | `theorem_1_3` | for `n ≥ 1` the graph `gapGraph n` is cubic, connected and bridgeless, has `6n` vertices, flow number 6 and circular flow number `4 + 2/n`, and a circular `(4 + 2/n)`-flow exists |
| Corollary 1.4 (i) | `corollary_1_4_i`, `conjecture_1_1_false` | for `n ≥ 3` the gap `Φ - Φ_c` of `gapGraph n` exceeds 1; Conjecture 1.1 is false |
| Corollary 1.4 (ii) | `corollary_1_4_ii`, `conjecture_1_2_false` | for `n ≥ 2` the graph `gapGraph n` is flow-admissible, has no nowhere-zero 5-flow and is not switching equivalent to a member of `𝓜`; Conjecture 1.2 is false |
| Theorem 1.5 | `theorem_1_5`, `theorem_1_5_lower` | given the 6-flow theorem, 2 is the least upper bound of `Φ - Φ_c` over flow-admissible signed cubic graphs and over the connected bridgeless ones; values above `2 - ε` occur unconditionally |
| Theorem 1.6 | `theorem_1_6` | for `n ≥ 2` and every `g` a simple connected bridgeless signed cubic graph of girth at least `g` with flow number 6 and circular flow number `4 + 2/n` |
| Theorem 1.7 | `theorem_1_7` | for `m ≥ 1` a set `W` of words with `2(4m+1)·|W| ≥ C(4m+1, 2m)` whose rings are pairwise non-isomorphic, of order `20m + 2`, cubic, connected, bridgeless, irreducible, with flow number 6 |
| Corollary 5.5 | `corollary_5_5` | a class `B` that generates all flow-admissible signed graphs without a nowhere-zero 5-flow (up to switching) contains that many graphs of order `20m + 2`, hence graphs of unbounded order |
| Lemma 2.1 | `lemma_2_1` | a nonempty cubic signed graph with a circular `r`-flow, `r < 4`, has `Φ = Φ_c = 3` |
| Lemma 2.2 | `lemma_2_2` | flows on a ring and flows of its pieces |
| Lemma 3.1, Proposition 3.6 (i) | `lemma_3_1` | rings of pieces are cubic, connected, bridgeless, of order `∑ (6 d_i + 2)` |
| Lemmas 3.2–3.5 | `lemma_3_2`, `lemma_3_3`, `lemma_3_4`, `lemma_3_5_i`, `lemma_3_5_ii` | the digon, the frame equations, the symmetry of `D_d`, integer flows of `D_d` |
| Proposition 3.6 (ii), (iii) | `proposition_3_6` | a ring of an even number of pieces has a nowhere-zero 5-flow; a ring of an odd number has flow number 6 |
| Lemmas 4.1, 4.2 | `lemma_4_1`, `lemma_4_2` | the separation inequality; the two rows of flows |
| Lemmas 5.1–5.3, Theorem 5.4 | `lemma_5_1`, `lemma_5_2`, `lemma_5_3`, `theorem_5_4` | balanced vertex sets of a ring are left by at least four edges; such graphs are irreducible; generated classes; rings are irreducible and, with a frame, not switching equivalent to a member of `𝓜` |
| proof of Theorem 1.7 | `word_recovery` | the underlying graph of `R_w` determines `w` up to rotation and reflection |
| Proposition 6.1 | `proposition_6_1` | the replacement `G^H` |
| (cited from Weiss) | `high_girth` | connected simple bipartite cubic graphs of arbitrarily large girth with a proper 3-edge-colouring |

Section 7 of the paper states two open questions (Question 7.1 on 3-edge-connected graphs,
Question 7.2 on whether `Φ - Φ_c = 2` occurs) and has no counterpart here.

## Model (`Defs.lean`)

* A signed graph is `SG`: finite types `V`, `E`, a `LoopMultigraph V E` (two numbered ends for
  every edge; loops and parallel edges allowed) and `neg : E → Bool`.
* A flow is `φ : E → Fin 2 → ℝ`, the contribution of each edge at each of its two ends, with
  `φ e 1 = -σ(e) · φ e 0` (F1) and zero sum at every vertex (F2): `SG.IsFlow`. This is the
  paper's definition; no orientation is chosen.
* `HasCircularFlow r` (`2 ≤ r`, absolute values in `[1, r - 1]`), `HasNZFlow k` (in addition
  integer values), `FlowAdmissible`. The flow number is stated as
  `IsFlowNumber k := IsLeast {k | HasNZFlow k} k` and the circular flow number as
  `IsCircularFlowNumber r := IsGLB {r | HasCircularFlow r} r`.
* `IsCubic`, `IsConnected`, `IsBridgeless` (both in two-colouring form), `IsSimple`,
  `IsBipartite`, `GirthAtLeast g` (every `OrdinaryCircuit` has at least `g` edges).
* Switching `S.switch X`; `SignIso` (isomorphism of signed graphs), `SwitchIso` (switching
  equivalence), `GraphIso` (isomorphism of underlying graphs).
* Two-terminal graphs `TT`; `digon`, `frame P Q`, `piece d` (`D_d`), `ring k P`,
  `pieceRing d`, `gapGraph n` (`G_n`, the ring of `D_⌊(n-1)/2⌋`, `D_⌊n/2⌋`, `D_0`),
  `wordRing w` (`R_w`), `replace G H o b hb num` (`G^H`).
* `vertexExt`, `edgeExt`, `IsVertexExt`, `IsEdgeExt`, `Generated B`, `Irreducible`; the basic
  graphs `necklace t`, `petersen`, `cube` and the family `InM` (`𝓜`).
* `BalancedOn X`: the subgraph induced on `X` becomes all-positive after a switching.

## Differences from the paper

* Lemma 2.1 follows by rounding, in agreement with the cited results of Schubert and
  Steffen and of Kompišová and Máčajová. In detail, in a circular `r`-flow with `r < 4` on a cubic graph, at every vertex
  exactly one contribution has absolute value at least 2, and rounding (`±2` there, `±1`
  elsewhere) gives a nowhere-zero 3-flow.
* The paper takes bipartite cubic graphs of large girth from Weiss. Here they are constructed:
  the cover of `G` with vertices `V × (E → Bool)`, in which the edge `(e, x)` flips the
  coordinate `e`, doubles the girth; it is iterated from the graph with two vertices and three
  parallel edges, and a connected component is taken (`Girth*.lean`).
* These graphs carry a proper 3-edge-colouring by construction, so König's theorem is not
  needed: `ReplFlowStatement` takes the colouring of `H` as data.
* Corollary 1.4 (ii): the paper excludes `G_n` from `𝓜` by Theorem 4 of Kompišová and
  Máčajová and again by Theorem 5.4; Lean uses Theorem 5.4.
* The extensions (`IsVertexExt`, `IsEdgeExt`) allow arbitrary source graphs and a bridgeless
  all-positive graph H. A star has three incident edges and no incident loop. Both twists
  of an edge-extension are allowed. Also, `InM` contains every signature allowed for the
  basic graphs; a larger family `𝓜` makes "not in `𝓜`" a stronger statement.
* In the proof of Theorem 1.7 the word is recovered by recognising the copies of `D_1` in
  `R_w` directly; the paper uses the auxiliary graph `Γ` on digons and frames.
* In Theorem 1.7 the set `W` is a maximal set of words with `2m` letters `true` whose rings
  are pairwise non-isomorphic; the paper takes one word from every class under rotations and
  reflections. The bound follows in the same way from the recovery of the word.
* The proof of Lemma 3.4 permutes the absolute values. The exported statement records
  preservation of any allowed set of magnitudes, which suffices for the flow bounds.
* Lemma 3.1: the pieces `D_d` are shown to be connected and bridgeless by induction on `d`
  (two-colouring form); the paper argues with paths from the entrance to the exit.
* Lemma 5.2 does not use that `H` is bridgeless: a degree count in the cubic graph `T` shows
  that the deleted vertex of `H` carries no loop.
* Theorem 4.3: the paper orders the three link values; Lean distinguishes the signs of the
  three differences.
* A few finite facts (the Petersen graph and the cube have no parallel edges; the vertex
  codes of `D_0` and `D_1`) are proved by `decide +kernel`, which adds no axiom.

## Files

`Defs.lean`, `Statements.lean`; `Piece*` (Lemmas 2.2, 3.2–3.5), `Struct*` (Lemma 3.1),
`RingNum*` (Proposition 3.6), `Circ*` (Section 4), `Round*` (Lemma 2.1, Corollary 1.4,
Theorem 1.5), `Ext*` (Lemmas 5.1–5.3, Theorem 5.4), `Word*`, `Count*` (Theorem 1.7,
Corollary 5.5), `Girth*`, `ReplStruct*`, `ReplFlow*`, `Assembly.lean` (Section 6); `Main.lean`,
`Claims.lean`, `Audit.lean`.

## Licence

Nikolay Ulyanov makes the GP V.7 files in this directory available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The repository's
[Apache 2.0 licence](../../LICENSE) remains available.
