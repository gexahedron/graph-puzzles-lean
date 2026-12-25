# `GraphPuzzles.FlowPolynomial` — GP V.4, golden inequalities and snark flow polynomials

Formalization of [Graph Puzzles V.4](https://hexagonmath.org/2612.04783v1). Checked statements, with the
paper's numbering in their docstrings, are in `Claims.lean`.  `Audit.lean` checks
(`#guard_msgs` on `#print axioms`) that each of them depends only on `propext`,
`Classical.choice` and `Quot.sound`.  No `sorry`, `axiom`, `native_decide` or `implemented_by`
appears in the directory.

From the project root, `lake build GraphPuzzles.FlowPolynomial.Audit` checks the claims and
axiom guards. The [Palomar challenge](../../Palomar/GP54/Challenge.lean) gives independent
statements of the main results using only Mathlib imports. The [solution](../../Palomar/GP54/Solution.lean)
identifies the unique polynomial satisfying the counting rule with `flowPoly` and applies
the results of `Final` and `Claims`.

## Paper ↔ Lean

| Paper | `Claims.lean` | Proof modules |
| --- | --- | --- |
| §2 `F_G(|A|)` = #nowhere-zero `A`-flows (Tutte 1954) | `flowPoly_eval_card'` | `Flows`, `Poly` |
| (eq:dc), bridge ⇒ `F_G = 0` | `flowPoly_dc`, `flowPoly_bridge` | `Poly` |
| §6 suppression of a vertex of degree 2; (eq:digon) | `flowPoly_suppression`, `flowPoly_digon'` | `PaperRemarks` |
| §1 remark: bridges in the upper golden inequality | `upper_conjecture_bridges` | `PaperRemarks` |
| (eq:ak), AK16 Lemma 3.3(1) | `ak16_lemma_3_3` (sign `(-1)^{b₁+1}`), `ak_sign_lemma_connected` (paper's sign, connected `H₁`) | `Cycles`, `Glue`, `GoldenRatio`, `SignLemma`, `PaperRemarks` |
| §6 remark: connectedness is needed in (eq:ak) | `ak_sign_lemma_needs_connected` | `PaperRemarks` |
| Lemma small | `lemma_small` | `Small` |
| Lemma theta (simple non-Hamiltonian cubic, three-path theta graphs); `Θ = ∑ Θ_{u,v}` | `lemma_theta`, `theta_count_eq_sum` | `Theta`, `PaperTheta` |
| Cycle rank `b₁ = |E| - |V| + c`; Lemma projection (admissible matchings, `2^{b₁}`) | `cycle_rank_eq`, `lemma_projection'` | `Projection`, `PaperProjection` |
| Lemma mod16 for simple snarks, `F_G(8) ≡ 8Θ(G) ≡ 0`; snarks are non-Hamiltonian | `lemma_mod16`, `snark_not_hamiltonian` | `Mod16`, `PaperTheta` |
| Theorem 240 | `Final.theorem_240` (unconditional, with the factor 5 from `GraphPuzzles/AK18/`), `theorem_240_48`, `theorem_240_of_five`, `theorem_240_best` | `F2Linear`, `Projection`, `EdgeSets`, `Theta`, `Mod16`, `Divisibility`, `Best` |
| Corollary 336 | `corollary_336_1680`, `corollary_336`, `corollary_336_subspaces`, `corollary_336_subspaces_ten`, `corollary_336_best` | `Divisibility`, `Subspaces`, `Best`, `Blanusa` |
| (eq:petersen); Petersen and Blanuša values | `petersen_flow_polynomial`, `petersen_values`, `blanusa_values` | `Evaluator`, `Petersen`, `Blanusa` |
| Blanuša flow polynomial (proof of Cor. 336); `deg F_G ≤ b₁` | `blanusa_flow_polynomial`, `flowPoly_natDegree_le_b1` | `BlanusaPoly` |
| Lemma bridges (connectivity of `A(P)`, `B(P)`; bridge in `B(P)` ⇔ bridge in `A(P)`) | `lemma_bridges'` (paper form), `lemma_bridges` (⇐) | `Multipole`, `Fragment`, `PaperMultipole` |
| Lemma d3, (eq:d3-poly), (eq:d3-gap) | `lemma_d3`, `lemma_d3_gap` | `D3`, `Gap` |
| (eq:cut) for `|S| = 2` | `cut_formula_two` | `D3` |
| Lemma recurrence (i) (eq:split) | `lemma_recurrence_split` | `RecurrenceA`, `RecurrenceB`, `Recurrence` |
| Lemma recurrence (ii) (eq:merge), `T ≥ 0` | `lemma_recurrence_merge` | same |
| Proposition fragment-nonneg | `proposition_fragment_nonneg` | `Removal`, `Fragment` |
| Theorem golden, inequality (eq:golden) | `theorem_golden_inequality` | `Golden` |
| Wakelin's theorem (no zeros of `F_G` below `1`) | `wakelin_theorem` | `Wakelin` |
| Lemma sign-and-cut (eq:two-cut), multiplicativity of `Q` | `lemma_sign_and_cut'` (paper form: two components, distinct ends, `G₁`, `G₂` connected), `lemma_sign_and_cut`, `exists_two_cut`, `two_cut_gap_and_planar`, `gap_split` | `Gap`, `TwoCut`, `PaperTwoCut` |
| 3-edge-connected ⇒ simple or `Θ₃` | `simple_or_theta3` | `Equality` |
| Descent (eq:descent) `φ³Δ(H) ≤ Δ(G)` | `descent`, `edgeNbhd_nonempty` | `Descent`, `Suppression` |
| `F_{K₃,₃}`, `Δ(K₃,₃) = 2φ` | `k33_flow_and_gap` | `K33Flow` |
| Theorem golden, equality ⇔ planar | `Final.theorem_golden` (unconditional; from `theorem_golden'` and Tutte's golden identity), `theorem_golden_equality_planar` (⇒) | `Final`, `IsoTools`, `Equality` |
| Galois conjugation in `ℚ(√5)` | `galois_conjugation` | `Conjugate` |
| Corollary conjugate-eq (both forms, incl. `|F_G(φ+2)|`) | `Final.corollary_conjugate_eq` (unconditional), `corollary_conjugate_eq_planar` (⇒) | `Final`, `Equality` |

## Definitions

* Graphs are the project's `LoopMultigraph V E` (loops and parallel edges allowed), cubic means
  `G.degree v = 3` for all `v`; bridgeless and connected are the project's two-colouring
  definitions.
* `flowPoly G : ℤ[X]` is the unique polynomial whose value at `|A|` is the number of nowhere-zero
  `A`-flows for every finite abelian group `A` (existence by deletion–contraction).
* Golden ratio: `phi = (1 + √5)/2`, `aG = 2 - phi`, `bG = 3 - phi`.
* Multipoles: `(G, att : D → V)`; `graphA` = `A(P)`, `graphB` = `B(P)`, both as gluings
  (`Glue.lean`) of `G` with a local piece; `Dval = L - W` with
  `L = (-1)^{|E|+|D|+|V|+1} phi^{|E|+|D|} F_{A(P)}(b)` and `W = (-1)^{|D|+1} F_{B(P)}(a)`.

## Deviations from the paper

* **Finite computations.** The flow polynomials of the Petersen graph and the first Blanuša snark,
  the base cases of the sign lemma (four small edge-list graphs) and the theta graph are computed
  by a deletion–contraction evaluator on edge lists proved correct in Lean (`Evaluator.lean`) and
  run by the kernel (`decide +kernel` on Boolean checkers proved sound).  The non-colourability of
  Petersen and Blanuša is read off `F(4) = 0`.
* **Lemma mod16.** The paper's form (simple snarks, `F_G(8) ≡ 8Θ(G) ≡ 0 (mod 16)`) is
  `lemma_mod16`.  The divisibility `16 ∣ F_G(8)` used for Theorem 240 and Corollary 336 is proved
  for all cubic multigraphs without proper 3-edge-colouring (loops kill all flows, and the
  argument works for loopless multigraphs), so the digon reduction is not needed there.  The
  internal proof sums over all edge sets (`Projection.lean`); the paper's sum over admissible
  matchings with the factor `2^{b₁(G-M)}` is `lemma_projection'`.  `48 ∣ F(0)` uses
  `F = (q-1)(q-2)(q-3)(q-4)Q` and `8 ∣ Q(8) - Q(0)`.
* **Lemma theta** is proved via `F₂`-flows (Theta.lean, for loopless cubic multigraphs with no
  connected spanning `2`-regular subgraph) instead of Thomason's lollipop pairing; the paper's
  form for simple non-Hamiltonian cubic graphs, with theta graphs given by three internally
  disjoint paths, is `lemma_theta` (the equivalence of the two descriptions of spanning theta
  subgraphs is `isSpanningTheta_iff`).  `Θ(G) = ∑_{{u,v}} Θ_{u,v}(G)` is stated in ordered form,
  `2 Θ(G) = ∑_{u ≠ v} Θ_{u,v}(G)`.
* **Hypotheses dropped where unused.** Lemma bridges holds for every connected multipole with a
  dangling edge (cubic or not); (eq:d3-gap) holds for every cubic `3`-pole (connected or not).
* **Suppression and (eq:digon)** are stated using the `Planarity` model of contraction
  (`Planarity.contract G e i he` deletes the end `endAt e (rev i)` of `e` and merges it into the
  other end), which is suppression when that end has degree `2`.
* **Blanuša's flow polynomial** is checked from eleven values (`F(0)`, `F(1..4) = 0`, and seven
  values computed by the verified evaluator) and `deg F_G ≤ b₁(G) = 10`.  `blanusa_identification`
  (`BlanusaAut.lean`) proves that `blanusa` is a simple cubic snark on 18 vertices whose
  automorphism group has exactly `8` elements, the paper's description of it.
* **Sign lemma (eq:ak)** is stated with the sign `(-1)^{b₁(H₁)+1}`, `b₁` the cycle rank; for
  connected `H₁` this is the paper's `(-1)^{|V|-|E|}`, and in this form no connectedness is needed.
  Its proof is AK16's induction on the internal edges of `K`, base case by the pattern of the four
  terminals.
* **No boundary-value counts.** Lemma d3 and (eq:cut) for `|S| = 2` are proved by
  deletion–contraction on the internal edges of one side of the cut, using that DC and loop
  removal on internal edges commute with gluing (`Glue.lean`, for any finite terminal set); the
  base cases are edgeless sides.
* **Exponent of `L`.** The sign exponent `|E|+|D|+|V|+1` replaces the paper's `(h+d)/2-1` (same
  parity for cubic multipoles); with it Lemma recurrence holds without cubicity, and `T` carries
  the sign `(-1)^{|D|+1}`, equal to `(-1)^{b₁(B(Y))+1}` for connected `P` (the paper's
  `(-1)^{h+1}`).
* **Choice of the vertex in Prop fragment-nonneg.** Instead of leaf blocks we take a fragment of
  minimum size (a nonempty vertex set `U ∌ c` that no edge leaves except towards `c`): some vertex
  of `U` carries a dangling edge, since otherwise `c` would be a cut vertex of degree 3 of the
  bridgeless `A(P)` (`no_cut_vertex`), and removing it keeps `P` connected, since otherwise there
  is a smaller fragment.  Removing a vertex is one construction (`Removal.lean`, `VData`) whose
  reattachment is `Y(P₀)`, `P₀'`, or `G` itself.
* **Disconnected `G` in Theorem golden.** The paper divides by `F_G(a)²`, non-zero by Wakelin's
  theorem.  Here the inequality for `G = G₁ ⊔ G₂` is the product of the two inequalities, both
  sides being non-negative, so Wakelin's theorem is not needed for the inequality.

* **Wakelin's theorem** (`(-1)^{b₁} F_G(q) > 0` for `q < 1`, `G` bridgeless) is proved by
  deletion–contraction, edges of a bridgeless graph being contractible without creating bridges.
* **Equality ⇒ planar** is the paper's minimal counterexample, run as a strong induction on
  `|V|` over vertex and edge types of one universe, then transported along `Fin` copies.
  Disconnected `G` splits along a component (`gap_split`); a 2-edge cut gives `G₁`, `G₂` with
  `Δ = 0` (Lemma sign-and-cut) whose 2-sum is `G` (`Planarity.isPlanar_twoSum`); a
  3-edge-connected loopless cubic graph is simple or `Θ₃`; for simple `G` the `Planarity`
  form of Kuratowski's theorem (`Planarity.Claims.cubic_edge_choice`: `G ≅ K₃,₃` or `G - e` is
  non-planar for some edge `e`) replaces the subdivision argument.  `G ≅ K₃,₃` contradicts
  `Δ(K₃,₃) = 2φ`; otherwise the descent gives `Δ(H) = 0` for `H = G - e` with both ends
  suppressed, `H` is planar by minimality, hence so is `G - e`
  (`Planarity.Claims.isPlanar_of_isPlanar_suppress`).
* **No digon step.** The golden identity is used for all planar cubic multigraphs (loops and
  parallel edges allowed), as proved in `GoldenIdentity`, so the reduction `Q(G) = Q(G')` to
  simple graphs is not needed in either direction.
* **Corollary conjugate-eq, `|F_G(φ+2)|` form.** From `|F_G(φ+2)| = φ^m F_G(φ+1)²` the plain
  identity holds for `G ⊔ G` (`2m` edges, flow polynomial `F_G²`), which is then planar, and so
  is its subgraph `G`.

## Dependencies of the main results

* **Factor 5 of Theorem 240** (AK18 = AK19, Theorem 1.2) is proved in `GraphPuzzles/AK18/`
  (`AK18.Claims.five_dvd_flowPoly_zero`, mod-5 state sums over wiring diagrams; see its README);
  `Final.theorem_240` combines it with `theorem_240_of_five`.
* **Planar ⇒ equality** in Theorem golden and Corollary conjugate-eq is Tutte's golden identity
  (AK19, (7.1)), proved in `GoldenIdentity.Claims.golden_identity`.
  `theorem_golden'` and `corollary_conjugate_eq'` take it as the hypothesis
  `GoldenIdentityStatement`; `Final.lean` discharges it, and `Final.theorem_golden`,
  `Final.corollary_conjugate_eq` are the unconditional statements (guarded in `Audit.lean`).
* **Strictness for snarks** requires the four-colour theorem as a hypothesis.
  `Final.theorem_golden_strict_of_tait` derives it from Tait's form `Final.TaitStatement`,
  `Final.tait_of_theorem_golden_strict` gives the converse, and `FourColour/` reduces
  `TaitStatement` to the four-colour theorem for planar maps.
