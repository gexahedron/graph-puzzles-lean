# Golden identity (for Graph Puzzles V.4, golden snark flow polynomials)

Tutte's golden identity for planar cubic graphs, in the flow form used in Section 3 of
[Graph Puzzles V.4](https://hexagonmath.org/2612.04783v1), and Tutte's linear relation for planar
four-terminal pieces. Graphs are `GraphPuzzles.LoopMultigraph`s: loops, multiple edges, several
components and bridges are allowed. Planarity is `GraphPuzzles.Planarity.IsPlanar`, with
rotation systems, as in `GraphPuzzles/Planarity/`. Flow polynomials (`flowPoly`, `glue`, `evR`,
`phi`, `aG = 2 - φ`, `bG = 3 - φ`) come from `GraphPuzzles/FlowPolynomial/`. All statements are
collected in `Claims.lean`. `Audit.lean` checks that each one depends only on `propext`,
`Classical.choice` and `Quot.sound`.

| Statement | Declaration |
|---|---|
| AK18 (7.1): `(-φ)^m F_G(3 - φ) = F_G(2 - φ)²`, planar cubic `G` with `m` edges | `Claims.golden_identity` |
| AK18 (1.1): `F_G(φ + 2) = φ^m F_G(φ + 1)²` | `Claims.golden_identity_conj` |
| Maximum degree `≤ 3`, any `t` with `t² = t + 1`: `(-t)^(|E| - n₂) F_G(3 - t) = F_G(2 - t)²` | `Claims.golden_identity_subcubic`, `…_subcubic_conj` |
| Degrees in `{2, 3}`: both forms with exponent `3 n₃ / 2` | `Claims.golden_identity_two_three` |
| Tutte's relation: `Q² - 3Q + 1` divides `Q F(I) - (Q - 1) F(23∣41) + F(12∣34)` for a planar piece | `Claims.tutte_relation` |
| AK18 (2.8) at `Q = φ + 1`, (2.9) at `Q = 2 - φ`, and the residue mod 5 at `Q = 4` | `Claims.tutte_relation_phi_add_one`, `…_two_sub_phi`, `…_mod_five` |
| Planar pieces are closed under deletion and contraction inside the piece | `Claims.planarPiece_deleteEdge`, `…_contractEdge` |
| Tutte's relation for an edge of a planar graph, and the flip | `Claims.tutte_flip`, `Claims.flowPoly_sub_flip`, `Claims.isPlanarMap_flip` |

`n₂` and `n₃` count the vertices of degree two and three (`nTwo`, `nThree`).

## Four-terminal pieces

A piece is `K : LoopMultigraph V E` with terminals `p : Fin 4 → V`. Its terminals `p 0, p 1,
p 2, p 3` correspond to the boundary points 1, 2, 3, 4 of the paper. It is glued (`glue K p r`)
to a local graph on two new vertices `u = Sum.inr 0` and `v = Sum.inr 1`:

* `rH`, the H-cap: `e = uv`, then `u p₀`, `u p₁`, `v p₂`, `v p₃`;
* `r12`, the smoothing `12|34`: the H-cap without `e`;
* `r23`, the smoothing `23|41`: the flipped cap without its middle edge.

`PlanarPiece K p` asks for a planar rotation system of `K ∪ rH` that turns `e → t₁ → t₂` at `u`
and `e → t₃ → t₄` at `v` (`RotSix ρ.rot localDarts`). Equivalently, `K` embeds in the plane
with `p 0, p 1, p 2, p 3` in this cyclic order on one face.

## Route

The identity follows Agol–Krushkal, *Structure of the flow and Yamada polynomials of cubic
graphs*, arXiv:1801.00502, §7 (Appendix), which is itself a variation of Tutte's proof (Tutte,
*More about chromatic polynomials and the golden ratio*, 1970). §7 as printed leaves two gaps.
We close both and record them here.

1. **Normalisation.** Equations (A)–(D) of §7 leave out the powers of `-φ`. The capped graphs
   have different edge numbers: an H-cap has three more edges than a smoothing. As printed,
   (A)–(D) satisfy no relation `λ(A - B) = C - D` at all. We checked this symbolically in the
   six coefficients, so in particular the stated `(φ⁻² - φ⁻⁴)(A - B) = C - D` fails. With the
   factors `(-φ)^{-E}` restored, the relation is `C - D = -φ³ (A - B)`. This was also checked
   symbolically; it is not part of the formalization. So "any three imply the fourth" holds after
   the correction.
2. **Transitivity of flips.** §7 uses, without proof, that flips act transitively on connected
   planar cubic graphs with a fixed number of vertices. This is Wagner's theorem on diagonal
   flips, in dual form. We do not use it. The main induction (`Golden.lean`) has two layers: an
   outer induction on `|E|`, and an inner induction on the length of the face of one fixed dart
   `d`. The inner step flips the edge `e` whose dart `ĥ₂` is `d`. In the flipped rotation the
   face of `d` is strictly shorter (`minimalPeriod_flip_lt`), and the flip is still planar,
   because the face permutation changes by four transpositions (`isPlanarMap_flipRot`). A flip
   needs `G` simple, bridgeless, and with all degrees in `{0, 3}`. Every other graph is reduced
   directly:
   * a vertex of degree one, or a bridge, gives `F = 0`;
   * a loop at a degree-2 vertex uses `F_G = (Q - 1) F_{G - f}` and `(3 - t) - 1 = (2 - t - 1)²`;
   * a loop at a degree-3 vertex gives `F = 0`;
   * at a vertex of degree two, contracting gives `F_G = F_{G/f}`;
   * a digon uses `F_G = (Q - 2) F_{(G/f) - g}` and `(-t)³ (3 - t - 2) = (2 - t - 2)²`.

   This is why the induction runs over graphs of maximum degree three with exponent `|E| - n₂`,
   not over cubic graphs only.

The flip step (`alg_flip`) avoids the `C₂` coefficients `α, β, γ`. It uses three facts:

* the deletion–contraction identity `F_G - F_{G'} = F_{G'-e} - F_{G-e}` (`flowPoly_sub_flip`;
  `G/e = G'/e`), at `z = 3 - t` and at `w = 2 - t`;
* Tutte's relation at `w` (`tutte_flip`);
* the identity for `G - e`, `G' - e` (outer hypothesis) and for `G'` (inner hypothesis).

From these the identity for `G` holds modulo `t² - t - 1`.

Tutte's relation (`Tutte.lean`) is AK18 (2.8)/(2.9). We prove it by deletion–contraction on the
edges of `K`, which commutes with gluing and keeps `PlanarPiece`. The base case is an edgeless
`K`, where only the pattern of coinciding terminals matters:

* `{1234}`: the relation holds modulo `(Q - 2)(Q² - 3Q + 1)`;
* `{12|34}` and `{14|23}`: it holds identically;
* a lone terminal: all three graphs have a bridge;
* the crossing `{13|24}`: impossible, since its rotation has a single face (genus one,
  `not_planarPiece_cross`).

`Bridge.lean` cuts a planar `G` along the five edges at `e` into such a piece `K`.

## Modules

| Module | Content |
|---|---|
| `Basic.lean` | a dart alone at its vertex forces `F = 0`; degrees after deletion and contraction; `nTwo`; rotation at a degree-3 vertex |
| `RotOps.lean` | rotations carried along relabellings, deletion, contraction; planarity of each |
| `Flip.lean` | the flip graph and rotation, its planarity, the face shortening, the deletion–contraction identity |
| `Tutte.lean` | glue pieces, `PlanarPiece`, closure, base cases, Tutte's relation and its evaluations |
| `Bridge.lean` | `G` as `K` with the H-cap; `tutte_flip` |
| `Golden.lean` | the main induction and the consequences |
| `Claims.lean`, `Audit.lean` | statements and axiom guards |

## Deviations

* The flip-transitivity step is replaced by the face-length induction above. This needs no
  Wagner theorem and nothing beyond planar rotation systems.
* The `C₂` basis expansion of §7 is not formalized. Tutte's relation in glue form is the reusable
  four-terminal statement.
* The identity is proved for maximum degree `≤ 3`, with exponent `|E| - n₂`, at both roots of
  `t² = t + 1`. The cubic forms are corollaries.
