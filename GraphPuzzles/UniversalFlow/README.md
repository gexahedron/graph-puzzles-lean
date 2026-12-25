# A universal S⁵-flow (Graph Puzzles II.3)

Formalization of `universal_s5_flow.tex`. Graphs are `GraphPuzzles.LoopMultigraph`s (loops and
multiple edges allowed), oriented `endAt e 0 → endAt e 1`. All statements are collected in
`Claims.lean`; `Audit.lean` checks that each depends only on `propext`, `Classical.choice`,
`Quot.sound`.

| Paper | Declaration |
|---|---|
| Thm 1.1: the set `𝒫`, `|𝒫| = 64`, `𝒫 = -𝒫`, `𝒫 ⊂ S⁵ ∩ ℚ(√3)⁶` | `Claims.card_P`, `P_centrallySymmetric`, `norm_of_mem_P`, `coord_of_mem_P` (definitions in `Values.lean`) |
| Thm 1.1: `G` has a `𝒫`-flow iff bridgeless | `Claims.theorem_1_1` |
| Proof of Thm 1.1, converse (bridge ⇒ no `ℝ⁶`-flow nonzero on it) | `Claims.no_S5_flow_of_bridge` |
| Sections 2–4, eq. (pairs), (bits), (flow) | `Claims.PFlow_of_sixFlow` (`Flow.exists_PFlow_of_sixFlow`) |
| Section 4: `|𝒫₁| = 48`, `|𝒫₂| = 16` | `Claims.card_P1_P2` |
| Remark: `λ ∘ F` is a nowhere-zero 6-flow | `Claims.lam_comp_PFlow'`, `Claims.lam_spec` |
| Prop. 5.1: `𝒫 ∪ 𝒫₀` is a root system with 72 roots | `Claims.proposition_5_1_root_system` |
| Prop. 5.1: type `E₆` | `Claims.proposition_5_1_type_E6` |
| Prop. 5.1: `L⁶ ⊇` a set congruent to `𝒫` ⇒ `√3 ∈ L` | `Claims.proposition_5_1_sqrt3` (and `…_sqrt3'`) |
| Seymour's 6-flow theorem [Sey81] | `Claims.seymour_six_flow`, `Claims.seymour_cdcLean` (proves `CDCLean.FiniteGraph.SeymourSixFlowStatement`) |
| Tutte's lifting theorem [Tut54] | `Claims.tutte_lifting` |
| Thomassen's Prop. 1 [Tho14], in the form (pairs) | `Claims.thomassen_pairs` |
| Circulations of even subgraphs (Section 3) | `Claims.circulation_of_even` |
| Intro: the `112` vectors (BJJ83 cover), `|P112| = 112`, `P112 ⊂ S⁶`, `P112`-flow iff bridgeless | `Claims.P112_universal` (`Seven.lean`) |
| Section 3: `F = ι ∘ X` with `X = ½(a, b, c, d₀₀, …, d₁₁)` a `P112`-flow in `W`; `ι` an isometry | `Claims.PFlow_eq_iota_comp`, `Claims.iota_isometry` |
| Section 3: `aU + bV = e^{πi/4} h / √2` on `H` | `Claims.flow_rotated_copy` |
| Intro: circulations of a `k`-family of even subgraphs covering each edge `m` times give an `S^{k-1}`-flow | `Claims.flow_of_even_cover` (`Covers.lean`) |
| Intro: nowhere-zero 4-flow ⇒ three even subgraphs covering twice ⇒ `P12`-flow; `|P12| = 12`, `P12 ⊂ S²` | `Claims.P12_flow_of_fourFlow`, `Claims.P12_spec` |
| Intro: 5CDC conjecture ⇒ `P40`-flow; `|P40| = 40`, `P40 ⊂ S⁴ ∩ ℚ(√2)⁵` | `Claims.P40_flow_of_fiveCDC`, `Claims.P40_spec` (`FiveCycleDoubleCoverConjecture` is the conjecture's statement) |
| Intro: least `k` ≤ 5; ≤ 4 if 5CDC holds | `Claims.least_k_le_five`, `Claims.least_k_le_four_of_fiveCDC` |
| Intro: Berge–Fulkerson ⇒ six even subgraphs covering 4 times ⇒ `P240`-flow, `P240 ⊂ S⁵ ∩ ℚ⁶` (cubic graphs) | `Claims.P240_flow_of_perfectMatchings`, `Claims.P240_spec` |
| Intro: least `k` ≥ 2 (`K₄` cubic, bridgeless, not bipartite; a cubic graph with an `S¹`-flow is bipartite [Tho14, Prop. 1]) | `Claims.least_k_ge_two`, `Claims.K4_spec`, `Claims.cubic_unitFlow_bipartite` (`LowDim.lean`) |
| Proof of Prop. 5.1: `Φ₇` (unit vectors of `Λ`), 126 roots, root system, type `E₇` | `Claims.Phi7_type_E7` (`RootSystems.lean`) |
| Proof of Prop. 5.1: `Φ₆ = Φ₇ ∩ W`, 72 roots, `ι(Φ₆) = 𝒫 ∪ 𝒫₀` | `Claims.Phi6_spec` |
| §5 last paragraph: the `112` vectors are the roots of `Φ₇` outside `ℤ⁷` | `Claims.P112_eq_roots_outside_Z7` |
| §5 last paragraph: the `12` and `40` vectors are root systems of types `A₃`, `D₅` | `Claims.P12_type_A3`, `Claims.P40_type_D5` |

The cited results are proved in `GraphPuzzles/SixFlow` (see its README).

## Deviations

* `𝒫` is defined through integer codes: `vec (a, b, w) = (aU + bV, w/2)`, with `(a, b)` one of
  the six pairs and the support of `w` one of the two sets of the paper (`allowedSupports`), or
  `(a, b) = 0` and `w ∈ {±1}⁴`. The coordinates are written out in `vec_apply`.
* Finite checks replace hand case analyses whose claims are themselves finite, all by
  `decide +kernel`: the membership `F(e) ∈ 𝒫` (`code_check`, the content of (bits)), the counts
  and the symmetry of `𝒫`, the values of `λ` on `𝒫`, the identification of `𝒫 ∪ 𝒫₀` with the
  unit vectors of `Λ ∩ W` (`rootCodes_eq_filter`), the Cartan matrix of the base, the expansion
  of the 72 roots in the base, and `det E₆ = 3`.
* Type `E₆` is shown by a base whose Cartan matrix is Mathlib's `CartanMatrix.E 6` and in which
  every root has integer coefficients of one sign (`HasBaseOfTypeE6`; in general
  `HasBaseOfCartan Φ C`), instead of counting roots against the classification [Hum90]. The same
  is done for `Φ₇` (`CartanMatrix.E 7`), the `12` vectors (`CartanMatrix.A 3`, the `3 × 3` matrix
  of type `A₃`) and the `40` vectors (`CartanMatrix.D 5`). Linear independence of the bases comes
  from the Gram matrix and an integer matrix `A` with `C · A = d · 1`, not from the classification.
* For `√3 ∈ L` the hypothesis is only that `g` preserves the distances between the points of
  `𝒫`; the proof uses the six vectors `g(p) - g(-p)` for the simple roots `p` (Gram matrix
  `2 E₆`, determinant `192 = 3 · 8²`) instead of the affine decomposition of `g` and the basis
  `b₁, …, b₆` of `W`. The isometry form is a corollary.
* Closure under reflections follows the paper's lattice argument (`two_dvd_ip7`,
  `reflect_mem_rootCodes`; for `Φ₇` `two_dvd_dot7`, `reflect_mem_roots7`, and the description of
  the unit vectors of `Λ` is `mem_roots7_iff`). For the `12` and `40` vectors closure is a
  `decide +kernel` check, as are the counts `112`, `126`, `72`, `12`, `40`, `240`, the bases'
  Cartan matrices and the expansions of all roots in the bases.
* Circulations of even subgraphs are obtained from Tutte's lifting theorem with `n = 2`
  (`SixFlow.exists_circulation`, used through `SixFlow.exists_parity_flow` in
  `Flow.exists_PFlow_of_sixFlow`, Flow.lean:150), not by orienting closed Euler trails as in
  Section 1 of the paper.
* The `112`-vector flow `X` of Section 3 is obtained from the `𝒫`-flow `F` (its integer code is a
  flow because `vec` is additive and injective) rather than assembled first; the two constructions
  give the same function. The seven supports are indexed by the linear forms
  `x, y, x + y, z, z + x, z + y, z + x + y` on the membership vector in `(A, B, C)`.
* A cubic graph's colouring in `isBipartite_of_unitFlow` (Thomassen's cube argument) is given by
  whether some outgoing value at the vertex has its cube in the upper half-plane.
* `least_k_ge_two` quantifies over graphs with vertex and edge types in `Type`.

## Not formalized

Background statements of the paper that cite other papers and are not used in its proofs:

* Thomassen's Proposition 1 [Tho14] beyond the two directions used (the converse "bipartite cubic
  ⇒ `S¹`-flow", and the complex form `h ∈ {1, ω, ω²}` other than the integer form
  `thomassen_pairs`).
* The reduction of the Berge–Fulkerson consequence to all bridgeless graphs ("every bridgeless
  graph would then have six even subgraphs covering each edge exactly four times"): only the cubic
  case is formalized (`P240_flow_of_perfectMatchings`).
* Bermond–Jackson–Jaeger's own construction of the seven-subgraph cover [BJJ83, §3.5]; the cover
  used here comes from Seymour's theorem as in Sections 2–3 of the paper.
* Jain's `S²`-flow conjecture and its proof [GP22], the construction of Houdrouge–Miraftab–Morin
  [HMM26], the classification of irreducible root systems and their root counts [Hum90] (replaced
  by explicit bases), and the open questions (the least `k`, minimality of `64`).
