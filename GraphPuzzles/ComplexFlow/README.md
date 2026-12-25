# ComplexFlow — the complex flow number of the Petersen graph (GP V.2)

This directory formalizes [*The complex flow number of the Petersen graph*](https://hexagonmath.org/2612.01302v1).
The paper's statements appear in `Claims.lean` under `GraphPuzzles.ComplexFlow.Claims`.
The checks in `Audit.lean` restrict their axioms to `propext`, `Classical.choice` and `Quot.sound`.

The Palomar comparison covers Theorem 1.1, Theorem 6.1 for arbitrary attachments,
the isomorphism identifying the first flower snark with a one-vertex expansion,
and Corollary 6.2. The table below also lists results checked separately in this directory.

## Definitions (MMRT23)

| Paper | Lean (`Defs.lean`) |
| --- | --- |
| complex flow on `G` | `f : E → ℂ` with `IsVFlow G f` (orientation `endAt e 0 → endAt e 1`) |
| `(r, d)`-flow: `1 ≤ |f(e)| ≤ r − 1` | `IsRFlow G r f` |
| `φ_c(G)`, `φ_d(G)` | `phiC G`, `phiD d G` (infimum of admissible `r`) |
| `rad(f)` | `rad f = (⨆ ‖f e‖) / (⨅ ‖f e‖)` |
| `P` | `GraphPuzzles.LoopMultigraph.petersen` (`Graph/Petersen.lean`) |
| automorphisms of `P` | `EndpointIso petersen petersen` (edges may be reversed), acting by `pullIso` |
| `P_S`, `P_Δ` | `PS S`, `PDelta` (`ExpansionGraph.lean`); any attachment: `PSG S π` |
| `J₃` (Isaacs) | `flowerJ3 : LoopMultigraph (Fin 12) (Fin 18)` (`Flower.lean`) |
| `J_n` (Isaacs) | `flowerJ n : LoopMultigraph (JV n) (JE n)` (`FlowerFamily.lean`; `flowerJ 3 ≅ flowerJ3`) |
| flow triangle `T_v` (Gáborik, Def. 7) | `flowTri F v`, the convex hull of the chained incoming values (`Tessellation.lean`) |
| `T`-triangulation of a walk (Def. 8) | `IsTTri F W T` |
| admits a tessellation (Def. 10) | `AdmitsTessellation F` |

## Paper ↔ Lean

| Paper | Claim (`Claims.lean`) | Proof |
| --- | --- | --- |
| Theorem 1.1, `rad(f) ≥ √(7/3)` | `theorem_1_1_rad_ge` | `Main.rad_ge` |
| Theorem 1.1, equality attained | `theorem_1_1_attained` | `Main.fopt_nz`, `Optimal.fopt` |
| Theorem 1.1, `φ_c(P) = φ_2(P) = 1 + √(7/3)` | `theorem_1_1_phi` | `Main.phiC_petersen`, `phiD_two_petersen`, `Defs.phiD_two` |
| Theorem 1.1, one orbit | `theorem_1_1_orbit` | `Main.optimal_iff`, `Rigid.rigid` |
| MMRT23 p. 2, infimum attained | `flowNum_attained'` | `Attain.lean` (compactness) |
| eq. (1) `eq:basic` | `eq_basic` | `Triangle.lean` |
| MR26 Lemma 2 (used in Step 1) | — | `MR26.mr26` |
| Lemma 2.1 | `lemma_2_1` | `CycleLemma.lean`, `CycleMain.lean`, `SignCheck.lean` |
| Lemma 2.1, the remaining edges | `lemma_2_1_edges` | `CycleRemarks.remaining_edges` |
| Lemma 2.1, the thirty positive turns lie once each on the five cycles | `lemma_2_1_turns` | `CycleRemarks.positive_turns_once` |
| eq. (3) `eq:chord`, (5) `eq:sum` | `eq_sum` | `Polygon.lean`, `Arcs.lean` |
| Lemma 3.1 (arcbound), eqs. (6)–(8) | `lemma_3_1` | `GFun.gg_props`, `ArcBound.lean`, `Half.lean`, `Double.lean` |
| Lemma 3.2 (balance), eqs. (9)–(10) | `lemma_3_2` | `Balance.balance` |
| §4: `W`, eq. (11) `eq:cross` | — | `WFun.WW_cross` |
| §4: model `T`, `r`, eq. (12), constants (16), numerical comparisons | — | `Model.lean`, `ModelNum.lean`, `Constants.lean`, `Numerics.lean` |
| Lemma 4.1 (replace) | `lemma_4_1` | `Replace.lean` |
| eq. (14) `eq:half` | — | `Half.half` |
| §5 optimal flows | — | `Equality.lean` (`case_one`, `case_two`), `Optimal.lean`, `Rigid.lean` |
| End of §5: positive-turn embedding on the torus (faces `9, 5, 5, 5, 6`) | `torus_embedding_fopt` | `Tessellation.torus_embedding` |
| End of §5: flow triangles form a flow triangulation (Gáborik, Def. 7) | `flow_triangulation_fopt` | `Tessellation.isFlowTriangulation` |
| End of §5: the triangulation admits a tessellation (Gáborik, Def. 10) | `tessellation_fopt`, `tiling_fopt` | `Tessellation.admits_tessellation`, `tiles_disjoint` |
| Theorem 6.1 | `theorem_6_1`, `theorem_6_1_attach` | `Expansion.expansion`, `Attachment.expansion_attach` |
| Corollary 6.2 | `corollary_6_2`, `flowerJ3_iso` | `Expansion.flower`, `Flower.flower_J3`, `Flower.j3Iso` |
| After Corollary 6.2: `φ_c(J_n) ≤ 2.387893647 < φ_c(J₃)` for odd `n ≥ 5` | `flower_family` | `FlowerFamily.phiC_flowerJ_lt` |

## Deviations from the paper

* **Finite calculations.** Lean evaluates the following Boolean checks with `decide +kernel`.
  * Lemma 2.1, Steps 2–3 (the sign patterns that survive Step 1 are mapped to the standard one
    by an automorphism): `SignCheck.lean`, over the 120 automorphisms `auts`
    (each proved to be an automorphism, `auts_isAut`).
  * §6: which vertices of the optimal flow have outward lengths `(1,1,1)`/`(1,R,R)` and which
    have two perpendicular outward values (`checkQB`, `checkRAB`); every four pairwise
    nonadjacent vertices are mapped onto `{s, w₀, w₁, w₂}` by an automorphism (`checkIndepB`;
    the paper argues with the Kneser model); the isomorphism `P_{u₀} ≅ J₃` (`j3_map`);
    closure of `auts` under inverses and the reversal `ρ` (`Rigid.lean`).
* Numerics in radians with rational Taylor bounds (`Numerics.lean`) instead of degrees.
* MR26 Lemma 2 is proved only for the case `λ = R` used here, with the closed form
  `θ* = arccos(R/3)`.
* eq. (11) `eq:cross` via monotonicity of `W` rather than integrating `W_xz`; in Lemma 4.1 the
  derivative bound uses `4 cos θ + 3 sin θ > 0` at a rational point instead of `cot 54°`.
* eq. (14) for `p < 0` uses concavity through an antitone first derivative.
* §5, case 2 is handled directly (explicit flow `f7'`) and then identified with
  `(1 + ω) · conj(f7 ∘ ρ)`, the paper's "reverse and reflect".
* Theorem 6.1, necessity: where the paper shows that `0, ξ₁, ξ₂, ξ₃` would be a convex
  quadrilateral and compares angles, the Lean proof uses the Cayley–Menger determinant
  (`cmF`): it vanishes for four points of the plane (`cm_zero`) and is positive when the
  triangle has squared sides `(1,1,1)` or `(1, 7/3, 7/3)` and the other three squared distances
  lie in `[1, 7/3]` (`cm_pos_*`, by `nlinarith`). Same conclusion (no vertex mapped to
  `s, w_i` is expanded), different elementary argument.
* `PS S` fixes one attachment; `PSG S π` covers every attachment and is proved isomorphic to
  `PS S` (`Attachment.lean`), so Theorem 6.1 holds for all of them.
* `P_S` has an `8`-flow (`PS_nonempty`, extending the optimal flow with a large triangle value),
  needed so that `φ_c(P_S)` is an infimum over a nonempty set.

* **After Corollary 6.2.** The paper combines MR26, Corollary 4 (`φ_c(J_n)` is nonincreasing)
  with the numerical flow of MMRT23, Proposition 17 on `J₅`. Here an exact flow is built on
  every `J_n`, odd `n ≥ 5` (`fJ`): six blocks of Gaussian integers (scale `10⁷`, common
  normalisation `√m₀`), with the block of the `J₅` flow repeated `(n - 5) / 2` times as in the
  insertion of MR26, Lemma 3. Its ratio is `1.387893647`, which gives the paper's bound
  `2.387893647` exactly. Monotonicity (MR26, Corollary 4) is not used.
* **End of §5.** The torus: the positive turns define a rotation system (`rot`), its face
  permutation `faceNext` has the five cycles of Lemma 2.1 as orbits, and `V - E + F = 0`.
  The tessellation: instead of gluing the triangles by translations into a flat torus and
  lifting, the Lean proof writes the lifted tiling down. In coordinates `ez (a, b) =
  (R/21)(a + bω)`, the tile of `v` is `T_v + c_v` (`cZ`), the lattice is spanned by
  `g₁ = (21, 42)` and `g₂ = (42, 21)`, and any two distinct tiles are separated by a line in
  the direction of a flow value (`boxB`, `|m|, |n| ≤ 1`) or by a period line (far tiles). In a
  `T`-triangulation the side condition forces each translation (`step_forced`), so all its
  triangles are tiles up to one common translation (`walk_shift`). The covering of the plane
  by the tiles is not needed for Definition 10 and is not formalized; nor is the
  identification of an orientable surface with `χ = 0` as the torus (classification of
  surfaces).

## Not formalized

* MR26, Theorem 1 (`φ_c(J_n) ≥ 2.310`) and MR26, Corollary 4 (monotonicity), quoted after
  Corollary 6.2 for comparison; the paper's bound `φ_c(J_n) ≤ 2.387893647` and
  `φ_c(J₃) > φ_c(J_n)` are formalized without them.
* The suspicion of Mattiolo and Rajník that `φ_c(J_n)` decreases strictly (a question).
* That the flow triangles cover the flat torus (beyond disjoint interiors), and the
  classification of surfaces behind "the surface is the torus".

## Notes

* The neighbour table `nb`, the edge index `eix` and the finite checks use the edge order
  in `GraphPuzzles/Graph/Petersen.lean`.
* Run `lake build GraphPuzzles.ComplexFlow.Audit` to check the full set of claims.
