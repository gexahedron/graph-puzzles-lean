# AK18: `5 ∣ F_G(0)` for cubic graphs without a 3-edge-colouring

Source: I. Agol and V. Krushkal, *Structure of the flow and Yamada polynomials of cubic graphs*,
arXiv:1801.00502, Theorem 1.2 (with (2.8), (4.5), (4.7) and Section 3).

## Claims (`Claims.lean`, guarded in `Audit.lean`)

| Statement | Declaration |
|---|---|
| AK18 Theorem 1.2: `G` finite cubic (`∀ v, G.degree v = 3`, loops and multiple edges allowed), `¬ ∃ g, G.ProperOff ∅ g` ⇒ `5 ∣ F_G(0)` | `GraphPuzzles.AK18.Claims.five_dvd_flowPoly_zero` |
| Theorem 240: same hypotheses ⇒ `240 ∣ F_G(0)` | `GraphPuzzles.AK18.Claims.theorem_240` |

Both depend only on `propext`, `Classical.choice`, `Quot.sound`.  They have no hypotheses beyond
those of the theorem.  `theorem_240` combines Theorem 1.2 with
`FlowPolynomial.Claims.theorem_240_of_five`.

## Route

All values are taken modulo 5.  The over/under information of a crossing plays no part at
`q = ±1`, so the Yamada polynomial is replaced by two renormalised state sums over the crossings:
`A` (the values `F(0)`, smoothings `P`, `X`, `Q`) and `B` (the values `F(4)`, signs `+ − +`).

1. **Diagrams** (`Basic`, `Diagram`, `Degrees`).  A strand graph `K` with ports `C × Fin 4`.  The
   configured graph `cfg K port κ` puts one of the gadgets `P | X | Q | I | U` at each crossing.
   `U` is the uncrossed crossing.  This file also proves deletion–contraction
   `F(X) = F(I) + F(P)` and Tutte's relation mod 5 at an `I`-gadget (AK18 (2.8)), using
   `GoldenIdentity.tutte_flip`.
2. **(4.5) at `Q = 0`** (`Local45`, `Peel`).  `F(P)(0) + F(X)(0) + F(Q)(0) + F(U)(0) = 0` at every
   crossing.  The proof reduces the outer graph by deletion–contraction to an edgeless one; the
   base case is a kernel check.
3. **Golden identity mod 5** (`Mod5`).  `F(0) ≡ 3^(|E|−n₂) F(4)²` for planar subcubic graphs, from
   `GoldenIdentity.golden_identity_subcubic`.
4. **Theorem 3.1 mod 5** (`Theorem31`).  By induction over the crossings,
   `A ≡ (−1)^{|L|} 3^m B²`.  The step uses Tutte's relation, `m_I = m_P + 3` and `27 ≡ 2`.
5. **Penrose (4.7)** (`Penrose`).  `B` counts nowhere-zero `Z₂²`-flows of the uncrossed graph with
   local signs.  So `B = 0` when `cfg U` has no such flow (local table: kernel check).
6. **Assembly** (`Assembly.five_dvd_of_diagram`).  This gives `5 ∣ F(cfg U)(0)` for every diagram
   with `DiagramHyp`: degree ≤ 3, and a planar rotation system with `I`-forms for every
   configuration in `{P, Q, I}`.
7. **Existence of diagrams** (`Wiring*`, `Sorting`, `Suppress`, `Ops`, `Maps`, `Main`).
   * List the half-edges of `G` twice: by vertex (stars on positions `3k, 3k+1, 3k+2`) and by edge
     (caps on `2k, 2k+1`).  A wiring diagram whose crossings are adjacent transpositions realises
     the permutation between the two lists (`Sorting.exists_wiring`).
   * Planarity of every configuration is built combinatorially as an explicit planar map
     (`IsPlanarMap σ (endFlip _)`).  The stars come first, as a bouquet of loops and cuts
     (`WiringInit`).  Then come the crossings, one at a time, at a hub vertex, each with its
     `P`/`Q`/`I` gadget (`WiringCross`, `Ops.crossOp`, `Ops.gadP/gadQ/gadI`).  The caps come last
     (`WiringEnds`).  Each step is a dart merge, a loop insertion or a cut of one vertex cycle,
     and each preserves planarity (`Planarity` lane).
   * The final permutation keeps vertices and has no fixed point.  The graph is subcubic, so
     this makes it a rotation system (`rotationSystem_of_small`).
   * `F(cfg U) = F_G` (`WiringU.flowPoly_wU`).  The proof reverses some edges, then suppresses all
     degree-2 vertices along each strand with a decreasing rank (`Suppress.flowPoly_suppress`),
     then relabels.
   * `cfg U` has no nowhere-zero `Z₂²`-flow, by `FlowPolynomial.small_dvd` (`F_G(4) = 0`).

## Finite kernel checks

* `Local45.capList_sum_zero` (`decide +kernel`): the four gadget values of (4.5) on an edgeless
  outer graph, for all `4⁴` terminal patterns `Fin 4 → Fin 4`, through the verified evaluator.
* `Penrose.lam_mkLoc` (`decide +kernel`): the local `Z₂²` sign table of (4.7).
* `Degrees`: local degrees of the gadgets (`decide` on `Fin 3`).

## Deviations from the paper

* The paper works with the Yamada polynomial of an arbitrary plane diagram of `G`.  Here the
   proof works only modulo 5.  It uses the state sums `A`, `B` at `q = ±1` and one specific kind
   of diagram, a wiring diagram.  Planarity of the configurations is proved through rotation
   systems instead of plane topology.
* (4.5) is proved by deletion–contraction and a finite base case, instead of the Gram matrix of
   the flow category `F_{0,4}`.
* The golden identity and Tutte's relation (2.8) come from the `GoldenIdentity` lane and are
   used modulo 5 only.
* The residues in (1.7) and (1.8) are outside the scope of this development.
