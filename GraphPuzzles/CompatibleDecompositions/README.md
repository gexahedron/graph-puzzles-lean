# Compatible circuit decompositions from 6 spanning trees (GP III.5)

Lean formalisation of the paper
*Compatible circuit decompositions from 6 spanning trees* (Graph Puzzles III.5).
Graphs are `GraphPuzzles.LoopMultigraph`s; the namespace is
`GraphPuzzles.CompatibleDecompositions`.  Checked statements are in `Claims.lean`, their
axiom guards in `Audit.lean` (all depend only on `propext`, `Classical.choice`,
`Quot.sound`).

## Palomar comparison

The six statements in [the challenge](../../Palomar/GP35/Challenge.lean) cover
Theorem 1.1 and Corollaries 1.2 and 1.3, including the edge-connectivity variants
and the equivalence of the two connectivity thresholds. The [solution](../../Palomar/GP35/Solution.lean)
applies Corollary 1.2 to the transitions of any given decomposition. Its partner
shares no transition and no circuit through any edge, so distinctness is independent
of the ordering of the circuits. The examples and intermediate results can be checked
separately through `Audit.lean`.

## Status

Every numbered result of the paper is formalised in the paper's form, with no hypotheses
beyond the paper's: Theorem 1.1 (`Claims.theorem_1_1`), Corollary 1.2 (`Claims.corollary_1_2`,
and for `11`-edge-connected graphs `Claims.corollary_1_2_edgeConnected`), Corollary 1.3
(`Claims.corollary_1_3`, `Claims.corollary_1_3_edgeConnected`), and all lemmas and
propositions of Sections 2–6 (Lemma 2.4 also per triangle component, Lemma 4.2 for every
numbering with `w₀` smallest, Lemma 6.1 for integer `s`).  The facts stated in the prose are
formalised as well: the remarks on partial systems, transitions of circuit decompositions,
mutual compatibility and edge-cut transitions (Section 1), the examples `K₅`, `K₇`, `2H` and
`2P` (Section 1), `dim B_ij = 5`, `dim B_ijk = 6` and the Künneth formula as an equality
(Section 3), `μ(U_F) = Σ_C μ_C` and the duality `H_j(U_F, ∂(a)) = 0 ⇔ H^j(ℰ(a)) = 0`
(Section 6).  No `sorry`, no new axioms, no `native_decide`; `Audit.lean` checks that every
claim depends only on `propext`, `Classical.choice`, `Quot.sound`.

Not formalised: results of other papers that the introduction quotes as background and the
proof does not use — the theorems of Fleischner (planar graphs), Fan–Zhang (no `K₅`-minor),
Fleischner–Bagheri Gh.–Zhang–Zhang (transition minors), DeVos (`80`/`210`-edge-connected
graphs), the cycle double cover theorem with Zhang's reduction to `3`-connected cubic graphs
(Theorem 1.2.4 of Zhang's monograph), the equivalence "`H` has a cycle double cover ⇔ the
parallel pairs on `2H` admit a compatible circuit decomposition" (Fleischner–Genest–Jackson,
Section 1; its even-subgraph analogue `Claims.parallelPairs_compatible_iff` is formalised), and
the proof of Sabidussi's conjecture.  Conjectures and open questions are not statements of fact.
The Nash-Williams–Tutte theorem is imported from `cdc_lean`, and the non-`3`-edge-colourability
of the Petersen graph from `GraphPuzzles.FlowPolynomial.Petersen`.

## Paper ↔ Lean

| Paper | Lean | File |
|---|---|---|
| Section 1: Eulerian, partial 2-transition system, compatible partition | `Eulerian`, `TransitionSystem`, `IsCompatibleEvenColouring` | `Basic.lean` |
| spanning trees, edge cuts, `k`-edge-connectivity | `IsSpanningTree`, `HasDisjointSpanningTrees`, `edgeCut`, `IsKEdgeConnected` | `Basic.lean` |
| conflict graph `Γ` | `TransitionSystem.conflict` | `Basic.lean` |
| Section 1: partial systems extend to `2`-transition systems; compatibility passes down | `Claims.partial_system_extends` (`TransitionSystem.IsFull`, `Extends`, `exists_full_extension`) | `Transitions.lean` |
| Section 1: transitions of a circuit decomposition form a `2`-transition system; mutually compatible ⇔ each compatible with the other's transitions | `Claims.decompTransitions_full`, `Claims.mutuallyCompatible_iff_each` | `Transitions.lean` |
| Section 1: a transition that is an edge cut blocks every compatible decomposition | `Claims.edgeCut_transition_obstruction` | `Transitions.lean` |
| Section 1: `K₅` and its two `5`-circuits | `Claims.K5_example` (`K5`, `S5`, finite check `K5_check`) | `K5Example.lean` |
| Section 1: `K₇` is `6`-edge-connected without six trees (`21 < 36`) | `Claims.K7_example`, `Claims.trees_edge_count` | `Examples.lean` |
| Section 1: `2H`, parallel pairs, `2H` is `6`-edge-connected | `double`, `parallelPairs`; `Claims.double_example`, `Claims.parallelPairs_compatible_iff` | `Examples.lean` |
| Section 1: Petersen graph, `[Zha12, Thm 1.3.2]`, `2P` needs five parts; three trees do not suffice | `Claims.cubic_doubleCover_colourable`, `Claims.petersen_example`, `Claims.three_trees_example`, `Claims.trees_of_edgeConnected` | `Examples.lean` |
| Lemma 2.1 | `Claims.lemma_2_1` (`IsTriangleComponent.triangle`, `PrescribedTriangle.isTriangleComponent`) | `Triangles.lean` |
| palettes, `D`, `p⋆`, identity (2.2) | `Palette`, `Palette.compl`, `Palette.sum_bilin_compl` | `Palette.lean` |
| `W ⊗ D`, parity matrix `M(c)`, switches | `Mat`, `N`, `parityMat`, `parityMat_switch` | `Parity.lean` |
| `L`, `Q`, classes `b_e ⊗ p + L`; trees span `Q` | `Lsp`, `LN`, `Q`, `cls`, `span_cls_eq_top` | `Quotient.lean` |
| Definition 2.2 (allowed faces), basis face, gaps | `IsFace`, `IsBasisFace`, `IsGap`, `GapCondition` | `Faces.lean` |
| runs, dimers, triples | `run`, `dimer_structure`, `IsFace.triple_structure` | `Runs.lean` |
| (2.1) | `IsFace.no_chain` | `Chains.lean` |
| Lemma 2.3 | `Claims.lemma_2_3` (`IsFace.basis_adjust`) | `BasisAdjust.lean` |
| Lemma 2.4 | `Claims.lemma_2_4_triangle` (paper's form: one component `Δ`, `w ∈ L_Δ`, one translation `t`; `tri_trans`, `LDelta`), `Claims.lemma_2_4` (all of `L`) | `TriTransLocal.lean`, `TriTrans.lean` |
| Proposition 2.5 | `Claims.proposition_2_5` (`prop_reduction`) | `BasisAdjust.lean`, `Reduction.lean` |
| Section 3: chains `⋀(⊕ D_i)` (degree ≤ 1 in each `D_i`), `∂`, `6μ(Y/A) ≥ c` | `Ch`, `bd`, `Bound`, `ExactRel`; SES lemma `Bound.trans` | `Ambient.lean` |
| block / cone lemmas (complements, cones of isomorphisms) | `bound_blockSp(C)`, `bound_coneSp(C)` | `LocalTools.lean`, `Cones.lean` |
| wedges `⋀ p_i`, `B_{ij}` | `wedge`, `dimerSp`, `dgen` | `Wedges.lean`, `PathCx.lean` |
| `dim B_ij = 5`, `dim B_ijk = 6` | `Claims.dim_dimer`, `Claims.dim_triple` (`finrank_dimerSp`, `finrank_tripSp`) | `DimerDims.lean` |
| weights `w̃_i`, zero/weak/strong | `wt`, `IsWeak`, `IsStrong` | `Weights.lean` |
| Lemma 3.1 | `Claims.lemma_3_1` (`lemma_tri_local`, `triSp`, `wtri`) | `TriLocal.lean` |
| Lemma 3.2 | `Claims.lemma_3_2` (`dimerSp_map_ctr_left/right`; spanning form `strong_span`) | `PathTools.lean`, `Weights.lean` |
| path complex `P₀`, `W̃₀` | `pathCx`, `wsum`; faces: `Claims.pathCx_spanned_by_faces` | `PathCx.lean`, `Configs.lean` |
| Proposition 3.3 | `Claims.proposition_3_3` (`prop_paths`) | `Paths.lean` |
| complex `X` of a cycle, decomposition at `s`, (3.6) | `cfgSp`, `IsCyc`, `cyc_decomp`, `bound_cyc_min` | `CycleCx.lean`, `CycleBounds.lean` |
| Proposition 3.4 (i), (ii) | `Claims.proposition_3_4_i`, `Claims.proposition_3_4_ii` (`evenSp`, `pat110_card`) | `CycleBounds.lean`, `EvenCycles.lean` |
| weights `w_i` of Section 4, full positions, `X'`, `𝒞_C = X'_{≤ m+1}` | `twt`, `IsFull`, `Cfg3OK`, `cfg3Sp`, `oddSp` | `OddWeights.lean` |
| numbering of an odd cycle, placements | `OddCyc`, `OddCyc.plc` | `OddCycle.lean` |
| Proposition 4.1 | `Claims.proposition_4_1` (`prop_odd_local`; bound form `prop_odd_local_bound`) | `OddLocal.lean` |
| Lemma 4.2 | `Claims.lemma_4_2` (paper's form; every numbering `C : OddCyc` with `w₀` smallest), `Claims.lemma_4_2_rep_all`; also `Claims.lemma_4_2_degree`, `Claims.lemma_4_2_rep` (`lem_odd_rep_paper`, `lem_odd_rep_all`, `OddCyc.exists_listing`) | `OddRepAll.lean`, `OddRep.lean` |
| Lemma 4.2, Steps 1–5 and the Claim | `bound_cfg3_cfg`, `odd_step2`, `odd_step3`, `bound_cyc_path`, `claim_paths` | `OddStep1.lean`, `OddStep4.lean`, `OddClaim.lean` |
| Lemma 4.3 | `Claims.lemma_4_3` (`lem_all_full`; algebra `alg_case1`, `alg_case2a/b`) | `OddFull.lean`, `OddAlg.lean` |
| moves, transfer identity (4.1), properties (i), (ii), `V_*` | `transfer`, `move_lift`, `nz_move`, `OddCyc.claim_transport`, `OddCyc.inV_all` | `OddMoves.lean`, `OddPath.lean`, `OddLocal.lean` |
| Lemma 5.1 | `Claims.lemma_5_1`, `Claims.lemma_5_1_core` (`Aligned.lemma_5_1`, `Aligned.common_line_core`) | `AlignedAlg.lean` |
| Section 5: transfer identity (4.1), (eq:product), (5.1), (5.2) | `Aligned.transfer`, `Aligned.eq_product5/7`, `Aligned.n5_1`, `Aligned.n5_2` | `AlignedCx.lean`, `AlignedLen5.lean`, `AlignedLen7.lean` |
| Proposition 5.2 | `Claims.proposition_5_2` (`prop_5_2_exact`, from `Aligned.prop_len5`), `Claims.proposition_5_2_bound` (`μ ≥ 3`) | `AssembleOdd.lean`, `AlignedFinal.lean` |
| Proposition 5.3 | `Claims.proposition_5_3` (`prop_5_3`, from `Aligned.prop_len7`) | `AssembleOdd.lean`, `AlignedFinal.lean` |
| Lemma 6.1 | `Claims.lemma_6_1_int` (integer `s`; `poly_exact_int`, shift `MatCx.shift1`; `Claims.trdeg_finite`), `Claims.lemma_6_1` (`s ∈ ℕ`; `poly_exact_trdeg`, `poly_exact`) | `PolyExactInt.lean`, `PolyExact.lean` |
| `U`, `U = ⊗_C U_C`, Künneth | `faceSp`; `Claims.faceSp_tensor`, `Claims.kunneth_bound`, `Claims.faceSp_bound_components` | `GlobalCx.lean`, `Kunneth.lean` |
| Künneth formula `μ(Y'⊗Y'') = μ(Y') + μ(Y'')`, `μ(U_F, ∂(a)) = Σ_C μ_C` | `muE`; `Claims.kunneth_formula` (`muE_tensor`), `Claims.mu_components` (`muE_faceSp_univ`), `Claims.bound_iff_muE` | `KunnethEq.lean` |
| `U_C ⊗ F = 𝒞_C` (triangle, path, even cycle, odd cycle) | `Claims.faceSp_triangle`, `faceSp_path` (+ `path_listing`), `faceSp_even_cycle`, `faceSp_odd_cycle` (+ `cycle_component`) | `LocalFaces.lean`, `CompList.lean`, `BridgeOdd.lean` |
| χ_i^k, ∂_k, (6.1) `eq:commute`, (6.2) `eq:chi-a` | `chiK`, `chiA`, `Claims.eq_commute`, `Claims.eq_chi_a` | `SwitchFnl.lean`, `PolyCx.lean` |
| Lemma 6.2 | `Claims.lemma_6_2` (`lemma_6_2_trdeg`; subfamily form `lemma_6_2_bound`; odd-cycle input `oddLocal_components`) | `SwitchFnl.lean`, `TrdegForm.lean`, `Main.lean` |
| ℰ, ℰ(a) = dual of `(U_F, ∂(a))`, (eq:exact) | `Ecx`, `Claims.specialisation_dual_iff` (each degree, both directions; `exactRel_iff_exactAt`), `Claims.specialisation_dual`, `Claims.eq_exact` (`Ecx_exactAt`) | `PolyCx.lean`, `SpecDual.lean`, `SpecDualIff.lean`, `Main.lean` |
| extraction of a basis face (ω_J, determinant) | `Claims.extraction` (`exists_basisFace_of_exact`, `bdL_ofFn_wedge`) | `BasisFace.lean` |
| **Theorem 1.1** | `Claims.theorem_1_1` (`theorem_1_1_general`, without `Loopless`) | `Main.lean` |
| **Corollary 1.2** | `Claims.corollary_1_2`, `Claims.corollary_1_2_edgeConnected`, `Claims.corollary_1_2_eleven_iff_twelve` | `Main.lean`, `CorAssembly.lean` |
| **Corollary 1.3** | `Claims.corollary_1_3`, `Claims.corollary_1_3_edgeConnected` | `Main.lean`, `CorAssembly.lean` |
| Corollaries 1.2, 1.3 from Theorem 1.1 | `corollary_1_2_of_theorem`, `corollary_1_3_of_theorem`, `nonLoopPart_edgeConnected` | `CorAssembly.lean` |
| Cor. 1.2: 11-edge-connected ⇒ six trees (Nash-Williams–Tutte) | `Claims.corollary_1_2_trees` | `Corollaries.lean` |
| Cor. 1.2: compatible partition ⇒ compatible circuit decomposition | `Claims.corollary_1_2_decomposition` | `Corollaries.lean` |
| Cor. 1.2: mutually compatible pair, distinct | `Claims.corollary_1_2_mutual` (`decompTransitions`) | `Corollaries.lean` |
| Cor. 1.3: loops (all steps except Theorem 1.1) | `Claims.corollary_1_3_reduction` | `Loops.lean` |

The Nash-Williams–Tutte theorem is `CDCLean.FiniteGraph.nashWilliamsTutte` from `cdc_lean`.

## Deviations

* `W ⊗ D` is modelled as `V → Fin 4 → F₂` with zero row and column sums; `D` is the
  even-weight subspace of `F₂⁴` and a palette is a `2`-subset of `Fin 4`.
* Proposition 2.5: the colouring step is a greedy list colouring (`exists_listColouring`)
  instead of colouring each path in order; the counting is the same.
* Lemma 2.3: the order in which the dimers are processed comes from
  `IsFace.exists_unconstrained` (every nonempty closed union of dimers contains a dimer that
  no gap constrains against the rest or against a triple), proved by contradiction from (2.1)
  and a handshake parity count, instead of describing the gap graph as a union of paths.  The
  determinant is taken with respect to the basis of `Q` given by the original basis face.
* Lemma 6.1 for an integer `s` (`Claims.lemma_6_1_int`): since `trdeg_K K(a)` is a natural
  number for finitely many `a` (`Claims.trdeg_finite`), the hypothesis is stated as "if
  `trdeg_K K(a) = t` then `H^j(ℰ(a)) = 0` for `j < s + t`", with `j, t ∈ ℕ` and `s ∈ ℤ`.  A
  negative `s` is reduced to `s + 1` by the shift `E[1]` (`MatCx.shift1`, `E[1]^0 = 0`), not by
  the paper's induction, which is the same for every `s`.
* Lemma 2.4 is stated with `L_Δ = span {b_e ⊗ u : e ∈ V(Δ)}` and colours in `Fin 4` with the
  group law `cadd` of `F₂²`; the translation is `transl c Δ t`.
* Lemma 4.2: a numbering of the positions around `C` is an `OddCyc adj V m` (a bijection
  `ℤ/(2m+1) → V` along the cycle, either direction); `K_1 ⊗ K_3 ⊗ ⋯ ⊗ K_{2m-1}` is
  `kerSp χ (C.plc (-1))`.  The second part is also proved under the weaker hypothesis
  `6m < W_C` (`Claims.lemma_4_2_rep_all`).
* Künneth formula and `μ`: `μ(Y) ∈ ℕ∞` is `muE χ Y`, the least `j` with `H_j(Y) ≠ 0`
  (`⊤` if there is none).  Shifted complexes `Y[s]` do not occur as separate objects: a
  wedge on `I` has degree `|I|`, so tensoring with a factor of degree `s` shifts degrees by `s`.
* Section 1 examples: `2H` is `double H`, with edges `E × Fin 2`; "`2H` is `6`-edge-connected"
  is proved for every `3`-edge-connected `H` (every `3`-connected cubic graph is one).
  `[Zha12, Theorem 1.3.2]` is used only in the direction "four even subgraphs covering each edge
  twice ⇒ proper `3`-edge-colouring" of a cubic graph, proved directly
  (`properOff_of_doubleCover`).  The edge-connectivity of `K₇` and of the Petersen graph and the
  circuit count in `K₅` are kernel-checked `decide` over all vertex (edge) subsets.
* Lemma 6.1: the transcendence-degree hypothesis is also available in the weaker form
  `SpecHyp` (exactness of `E(a)` in degrees `< s + |ι|` for every algebraically independent
  subfamily `a ∘ f`, `f : ι ↪ σ`); `poly_exact` is proved in this form, and
  `poly_exact_trdeg` (the paper's statement, with `Algebra.trdeg K K(a)`) follows from it.
  Complexes of finite free modules are given by ranks and matrices (`MatCx`).
* Corollary 1.3: transitions with loops are pairs of incidences `E × Fin 2` at a vertex
  belonging to distinct edges (`LoopTransitionSystem`).
* Section 3 ambient model: all local complexes are subspaces of one space
  `Ch F α = (α → Option (Fin 3)) → F` (a coordinate in `Fin 3` at a selected position is a
  basis vector `e_a`); products of chains on disjoint position sets are `mulB B`.  Instead of
  `μ` we use `Bound χ Y A c` (`H_j(Y/A) = 0` for `6j < c`), and the paper's exactness and
  quasi-isomorphism arguments become the block lemma (direct summand `W ⊗ P` with `∂W ⊆` lower
  pieces) and the cone lemma (cone of an isomorphism `L ≅ I`), chained by `Bound.trans` (the
  long exact sequence).  In Case 3 of Proposition 3.3 these lemmas are used relative to the
  window `C = {x₀, x₁, x₂}`, and `D̄₁ = D₁/I₀` is realised as `ι_{χ₂}(L₂)` for a complement
  `L₂` of `ι_{χ₂}⁻¹(I₀)` in `B₁₂`.
* Paths are duplicate-free lists; `pathCx` is defined by the first-position recursion of the
  proof of Proposition 3.3 and shown equal to the span of the faces (`pathCx_eq_cfgSp`).
* Cycles: `IsCyc adj V` says that every position `s` starts a listing `s, a, M, b` of `V`
  around the cycle (length ≥ 4).  Proposition 3.4 is stated with `W̃_C = Σ w̃_i`; the paper's
  final step `W̃_C ≥ W_C` is immediate from `w̃_i ≥ w_i` and is not restated.
* Lemma 3.1: `wtri` is the case form of the triangular weight (0 if `χ_i = 0`, 1 if `χ_i ≠ 0`
  vanishes on a palette, 2 otherwise), which equals `2 - rk{p + ⟨u⟩ : χ_i(p) = 0}` when
  `χ_i(u) = 0`.
* Section 4: the weights `w_i` are `twt c = #{potential values} - 1`; on an odd cycle of
  length `≥ 5` the rule "runs of length ≤ 3, at most one triple" of Definition 2.2 (iv) is
  "at most one selected position with two selected neighbours" (`Cfg3OK`, `isFace_iff_cfg3`).
* Section 4, Lemma 4.2: Step 4 replaces the connecting-map argument by the cone and block
  lemmas (`B_{s,1} = K' ⊕ L` with `L ≅ D_s` under `ι_{χ_1}`); Step 5 proves the Künneth
  formula for `S_2 = P_1 ⊗ P_{≥3}` by hand (`kunneth_single`).
* Section 4, moves: property (ii) and the independence of `V_i(I)` from `I` come from the Claim
  (`OddCyc.claim_transport`), not from moves: `V_a` (`InV`) uses all degree-`(m−1)` cycles of
  the path complex of `C − {a−1,a,a+1}`, and the Claim moves any such cycle, up to homology,
  onto kernel products on `{a+2, a+4, …, a+2m−2}`, changing the slice form only by a multiple
  of `χ_a`.  The transfer step goes `V_a → V_{a−1}`, the mirror of the paper's `V_i → V_{i+1}`.
  Kernel vectors `k_t` are replaced by arbitrary elements of their span `kerSp χ S` (the
  statements are linear).  Both orientations of Case 1 of Lemma 4.3 use one move frame.
* Section 5: `V_*` is not built; Lemma 5.1 is applied to slice forms whose
  `⋆`-partner is given by the transfer identity, (eq:product) is proved for the placements
  used (`n = 5, 7`), finite shape checks are kernel-checked `decide`; aligned `χ_i = λ_i c` is
  reduced to `χ_i = c` by rescaling (`bd_resc`).  Lemma 4.2 enters as the existence of a
  placement carrying the class (`RepHyp`, from `lem_odd_rep` by `repHyp_of_odd_rep`).
* Section 6: `U_F` is the `F`-span of the face wedges in the ambient chain space, and the base
  change `bc` sends an `F₂`-basis of `U_j` to an `F`-basis (`comb_injective`, `exists_comb`).
  The transcendence-degree inequalities of Lemma 6.2 are carried by *charges*: for every
  component a set of generators of the χ-values over `F₂`, of size at most the local bound,
  for any six disjoint sets of positions (`Charge`, `exists_charge`); an algebraically
  independent family inside the field generated by `n` elements has at most `n` members
  (`card_le_of_mem_adjoin`).  Lemma 6.2 is proved for algebraically independent subfamilies
  `a ∘ f` (`lemma_6_2_bound`, the form used by Lemma 6.1) and in the paper's form
  `j < trdeg 𝔽₂(a)` (`lemma_6_2_trdeg`, a transcendence basis among the `a_k`).
  Characteristic `2` is an `𝔽₂`-algebra structure on `F`.
* Extraction: ω_J are the functionals `ω ∘ ∏_{k ∈ J} ∂_k` (`OmJ`); the permanent formula is
  proved by Laplace expansion along the first column (`bdL_ofFn_wedge`), where all signs are
  `1` in characteristic `2`.
* Theorem 1.1 is proved without the looplessness hypothesis (`theorem_1_1_general`); the
  paper's form `Claims.theorem_1_1` keeps it.
* Corollary 1.2: two circuit decompositions are mutually compatible when no transition of one
  is a transition of the other (`MutuallyCompatible`: at every vertex the transition sets of
  `decompTransitions` are disjoint).  The "equivalently, 12-edge-connected" remark is
  `corollary_1_2_eleven_iff_twelve` (edge cuts of Eulerian graphs are even).
