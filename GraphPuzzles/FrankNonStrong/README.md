# Frank number of non-strong snarks (Graph Puzzles IV.10)

Lean formalization of *Graph Puzzles IV.10-preview: Frank number of non-strong snarks*: every
non-strong snark other than the Petersen graph has Frank number two. A snark is non-strong if it
has a critical edge, that is, an edge whose two ends can be deleted so that the rest is
3-edge-colourable.

```
lake exe cache get
lake --wfail build GraphPuzzles.FrankNonStrong.Audit GraphPuzzles.FrankNonStrong.Sanity
python3 papers/gp410/native.py
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used.

## The two inputs

Theorem 1.2, Corollary 1.3 and Theorem 5.1 take two hypotheses. The other results in the claims table use neither input.

* **`GMRCensus`** (`Defs.lean`): every snark on at most 36 vertices other than the Petersen graph
  has Frank number two. This is the computer search of J. Goedgebeur, E. Máčajová and J. Renders,
  *The Frank number and nowhere-zero flows on graphs*, European J. Combin. **126** (2025), 104127,
  Proposition 2. The paper uses it in the same place: it gives the bound (2) on the order in
  Section 5. It is stated for graphs on `Fin n` with edges `Fin m`; the transfer to arbitrary
  finite types is proved.
* **`IntervalSpec.check = true`** (`IntervalSpec.lean`, import-free): the closed computation of
  Lemma 5.12, over all orders of `k` blocks for `3 ≤ k ≤ 11`. The kernel is never asked to
  evaluate it. `python3 papers/gp410/native.py` compiles the specification with `lean -c` and
  `leanc -O3` and checks that the value is `true`; allow about five minutes on a laptop. The
  deduction of Lemma 5.12 from the computation is proved (`FiniteCheck.lean`).

## The claims (`Claims.lean`, namespace `GraphPuzzles.FrankNonStrong.Claims`)

`IsSnark G`: connected, simple, cubic, girth at least five, cyclically 4-edge-connected, no
3-edge-colouring. `FrankNumberEq G 2`: two strong orientations cover the edges by their deletable
edges, and no single strong orientation does. `HasPair G`: the first half of this. The Petersen
graph is excluded by `¬ Nonempty (EndpointIso G petersen)`.

| Paper | Lean | Hypotheses |
| --- | --- | --- |
| Theorem 1.2 | `theorem_1_2` | census, computation |
| Theorem 1.2 with Jaeger's definition of a strong snark | `theorem_1_2_jaeger` | census, computation |
| Corollary 1.3 (i), (ii), (iii) | `corollary_1_3_i`, `corollary_1_3_ii`, `corollary_1_3_iii` | census, computation |
| Theorem 3.5 | `theorem_3_5` | none |
| Theorem 4.1 | `theorem_4_1` | none |
| Theorem 5.1 | `theorem_5_1` | census, computation |
| Theorem 6.1 | `theorem_6_1` | none |
| Lemma 7.1 | `lemma_7_1` | none |
| Nedela and Škoviera, Proposition 4.2, for snarks | `nedela_skoviera_4_2` | none |
| The two definitions of a strong snark agree | `nonStrong_iff_not_jaegerStrong` | none |

The paper cites Proposition 4.2 of Nedela and Škoviera; here it is proved for snarks.

## Files

* `Defs.lean`: snarks, non-removable pairs, critical edges, the classes of Corollary 1.3, the
  graph `G ∼ e`, the census. The remarks `[R1]`–`[R16]`, here and in the statement files, name
  every place where the wording of the paper admits two formal readings and say which one is
  taken.
* `IntervalSpec.lean`: the computation of Lemma 5.12.
* `Shared.lean`: definitions shared by the sections (assignments, colourings with terminals,
  readings of a circuit, rims and ports).
* `Statements*.lean`: every lemma of the paper as a `def …Statement : Prop`, with its number in
  the paper; `StatementsMain.lean` has Theorem 1.2 and Corollary 1.3.
* The proofs, one prefix for each part; `<Prefix>Main.lean` proves the statements of the part from
  the statements it uses.

  | Prefix | Paper |
  | --- | --- |
  | `Pre` | Section 2; the transfer of the census and the bound (2) |
  | `Adj` | Section 3 (Theorem 3.5); Lemma 7.1; Proposition 4.2 of Nedela and Škoviera; the classes of Corollary 1.3 |
  | `Oc` | Section 4 (Theorem 4.1) |
  | `Rim` | Lemmas 5.2–5.10 and 5.15; Theorem 5.1 |
  | `Finite` | Lemmas 5.11–5.14 |
  | `Repair` | Lemmas 5.16–5.19 and 5.23 |
  | `Cuts` | Lemmas 5.20–5.22 and 5.24–5.29 |
  | `Four` | Section 6 (Theorem 6.1) |

* `Main.lean`: all 73 statements, each derived from the earlier ones, in the order of the paper's
  dependencies; a statement carries the census or the computation as a hypothesis exactly when
  its derivation uses it.
* `Claims.lean`, `Audit.lean`: the results in the form of the paper, and the axiom guards.
* `Sanity.lean`, `SanityPair.lean`: checks that the definitions behave as intended. `IsSnark`
  agrees with `LoopMultigraph.IsProperSnark`. The Petersen graph is a snark, bicritical, critical,
  hypohamiltonian, and has a 2-factor of two circuits, so it meets every hypothesis of
  Theorem 1.2 and Corollary 1.3 except the exclusion; and it has no Frank pair
  (`petersen_not_hasPair`, `petersen_not_frankNumberEq_two`), so the exclusion is needed. Nothing
  in the formalization depends on these two files.

## Where the proofs differ in form from the paper

The statements are those of the paper. Some proofs reach them by a different local step.

* Section 2. Lemma 2.4(ii) uses the bound `|S| + 2 ≤ d(S)` for a set without a circuit in place
  of the exact formula of 2.4(i). The other end of a path of two colours is found by parity.
  Lemma 2.11(ii), (iii) are proved for every colouring of `G - {u, v}`.
* Section 3. In Lemma 3.4 "odd distance" is expressed by a 2-colouring of the vertices of the
  circuit; the two cases that the paper sets aside by "we may assume" are treated directly.
* Section 4. Arcs carry signed values at a vertex in place of tables of tails and heads. In
  Lemma 4.4 the signs extend from the rim to all vertices by a flow argument on components.
  The paths of Lemmas 4.5–4.8 come from a lemma on two involutions of a finite set.
* Section 5. Lemma 5.8 finds the anchor by counting the edges of three sets in a cut. The cut
  arguments of Lemmas 5.20–5.29 use an additive count of the edges between two sets. For
  Lemma 5.12 only the soundness of the computation is proved; the counts of the paper's table
  are not formalized. Lemmas 5.18, 5.19, 5.23 compare cardinalities where the paper lists
  bijections.
* Section 6. Lemma 6.5 uses maps between sets of colourings in place of bijections, and
  Lemma 6.6 reduces the general position of the signs to one by renumbering.

The [C++17 program and expected counts](../../papers/gp410/) reproduce the finite table in the paper.
