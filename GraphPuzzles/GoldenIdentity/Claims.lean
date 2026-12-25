module

public import GraphPuzzles.GoldenIdentity.Golden

@[expose] public section

/-!
# Claims of the golden-identity lane

Graphs are `GraphPuzzles.LoopMultigraph`s (finite; loops, multiple edges, several components and
bridges allowed); `flowPoly G` is the flow polynomial, `evR P x` its value at a real `x`,
`phi = (1 + √5)/2`, `aG = 2 - φ`, `bG = 3 - φ`; planarity is `GraphPuzzles.Planarity.IsPlanar`.

* **Tutte's golden identity** (Tutte; Agol–Krushkal, arXiv:1801.00502, (7.1) and (1.1)):
  for every planar cubic `G` with `m` edges, `(-φ)^m F_G(3 - φ) = F_G(2 - φ)²` and
  `F_G(φ + 2) = φ^m F_G(φ + 1)²` (`golden_identity`, `golden_identity_conj`).
* The general form proved by the induction: every planar `G` of maximum degree `≤ 3` and every
  real `t` with `t² = t + 1` satisfy `(-t)^(|E| - n₂) F_G(3 - t) = F_G(2 - t)²`, `n₂` the number
  of vertices of degree two (`golden_identity_subcubic`, and the conjugate
  `golden_identity_subcubic_conj`); for degrees in `{2, 3}` the exponent is `3 n₃ / 2`
  (`golden_identity_two_three`).
* **Tutte's linear relation** for planar four-terminal pieces (AK18 (2.8) at `Q = φ + 1`, (2.9)
  at `Q = 2 - φ`): `Q F(I) - (Q - 1) F(23|41) + F(12|34)` is divisible by `Q² - 3Q + 1`
  (`tutte_relation` and its evaluations), its closure under deletion and contraction inside the
  piece, and its form for an edge of a planar graph (`tutte_flip`).
-/

namespace GraphPuzzles.GoldenIdentity.Claims

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial
open GraphPuzzles.Planarity hiding deleteEdge

universe u₁ u₂

set_option linter.unusedSectionVars false

variable {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### The golden identity -/

/-- **Tutte's golden identity**, AK18 (7.1): `(-φ)^m F_G(3 - φ) = F_G(2 - φ)²` for every planar
cubic multigraph with `m` edges. -/
theorem golden_identity (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hG : Planarity.IsPlanar G) :
    (-phi) ^ Fintype.card E * evR (flowPoly G) bG = evR (flowPoly G) aG ^ 2 :=
  GoldenIdentity.gold_cubic G hcubic hG

/-- AK18 (1.1), the Galois conjugate: `F_G(φ + 2) = φ^m F_G(φ + 1)²`. -/
theorem golden_identity_conj (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hG : Planarity.IsPlanar G) :
    evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 :=
  GoldenIdentity.gold_cubic_conj G hcubic hG

/-- The identity for planar multigraphs of maximum degree at most three, at either root of
`t² = t + 1`, with exponent `|E| - n₂`. -/
theorem golden_identity_subcubic (G : LoopMultigraph V E) (hdeg : ∀ v, G.degree v ≤ 3)
    (hG : Planarity.IsPlanar G) (t : ℝ) (ht : t ^ 2 = t + 1) :
    (-t) ^ (Fintype.card E - GoldenIdentity.nTwo G) * evR (flowPoly G) (3 - t) =
      evR (flowPoly G) (2 - t) ^ 2 :=
  GoldenIdentity.gold_subcubic G hdeg hG t ht

/-- The conjugate form for maximum degree at most three. -/
theorem golden_identity_subcubic_conj (G : LoopMultigraph V E) (hdeg : ∀ v, G.degree v ≤ 3)
    (hG : Planarity.IsPlanar G) :
    evR (flowPoly G) (phi + 2) =
      phi ^ (Fintype.card E - GoldenIdentity.nTwo G) * evR (flowPoly G) (phi + 1) ^ 2 :=
  GoldenIdentity.gold_subcubic_conj G hdeg hG

/-- Degrees in `{2, 3}`: both forms with exponent `E' = 3 n₃ / 2`. -/
theorem golden_identity_two_three (G : LoopMultigraph V E)
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hG : Planarity.IsPlanar G) :
    (-phi) ^ (3 * GoldenIdentity.nThree G / 2) * evR (flowPoly G) (3 - phi) =
        evR (flowPoly G) (2 - phi) ^ 2 ∧
      evR (flowPoly G) (phi + 2) =
        phi ^ (3 * GoldenIdentity.nThree G / 2) * evR (flowPoly G) (phi + 1) ^ 2 :=
  GoldenIdentity.gold_two_three G hdeg hG

/-! ### Tutte's linear relation -/

/-- Tutte's relation for a planar four-terminal piece `K` (terminals `p 0, p 1, p 2, p 3` in this
cyclic order on a face): `Q F(I) - (Q - 1) F(23|41) + F(12|34) ≡ 0 mod Q² - 3Q + 1`, where `I` is
`K` with the H-cap `rH`, and `12|34`, `23|41` are the smoothings `r12`, `r23`. -/
theorem tutte_relation {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : GoldenIdentity.PlanarPiece K p) :
    (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣
      X * flowPoly (glue K p GoldenIdentity.rH) - (X - 1) * flowPoly (glue K p GoldenIdentity.r23) +
        flowPoly (glue K p GoldenIdentity.r12) :=
  GoldenIdentity.tutte_relation h

/-- AK18 (2.8), at `Q = φ + 1`. -/
theorem tutte_relation_phi_add_one {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : GoldenIdentity.PlanarPiece K p) :
    evR (flowPoly (glue K p GoldenIdentity.rH)) (phi + 1) =
      phi⁻¹ * evR (flowPoly (glue K p GoldenIdentity.r23)) (phi + 1) -
        phi⁻¹ ^ 2 * evR (flowPoly (glue K p GoldenIdentity.r12)) (phi + 1) :=
  GoldenIdentity.tutte_relation_phi_add_one h

/-- AK18 (2.9), at `Q = 2 - φ`. -/
theorem tutte_relation_two_sub_phi {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : GoldenIdentity.PlanarPiece K p) :
    evR (flowPoly (glue K p GoldenIdentity.rH)) (2 - phi) =
      -phi * evR (flowPoly (glue K p GoldenIdentity.r23)) (2 - phi) -
        phi ^ 2 * evR (flowPoly (glue K p GoldenIdentity.r12)) (2 - phi) :=
  GoldenIdentity.tutte_relation_two_sub_phi h

/-- The relation at `Q = 4`, where `Q² - 3Q + 1 = 5`: `F(I) ≡ 2 F(23|41) + F(12|34) mod 5`. -/
theorem tutte_relation_mod_five {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : GoldenIdentity.PlanarPiece K p) :
    (flowPoly (glue K p GoldenIdentity.rH)).eval 4 ≡
      2 * (flowPoly (glue K p GoldenIdentity.r23)).eval 4 +
        (flowPoly (glue K p GoldenIdentity.r12)).eval 4 [ZMOD 5] :=
  GoldenIdentity.tutte_relation_mod_five h

/-- Planar pieces are closed under deleting an edge of the piece. -/
theorem planarPiece_deleteEdge {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : GoldenIdentity.PlanarPiece K p) (f : E) :
    GoldenIdentity.PlanarPiece (FlowPolynomial.deleteEdge K f) p :=
  h.delete f

/-- Planar pieces are closed under contracting a non-loop edge of the piece. -/
theorem planarPiece_contractEdge {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : GoldenIdentity.PlanarPiece K p) (f : E) (hf : K.endAt f 0 ≠ K.endAt f 1) :
    GoldenIdentity.PlanarPiece (contractEdge K f) (fun d ↦ contractVertex K f (p d)) :=
  h.contract f hf

/-- Tutte's relation for an edge `e` (the edge of the dart `x`) of a planar graph whose two ends
have degree three and whose ten surrounding darts are distinct: with `G'` the flip of `e`,
`Q F_G - (Q - 1) F_{G' - e} + F_{G - e}` is divisible by `Q² - 3Q + 1`. -/
theorem tutte_flip {G : LoopMultigraph V E} {ρ : RotationSystem G} {x : HalfEdge E}
    (hF : GoldenIdentity.FlipHyp ρ x) (hρ : IsPlanarMap ρ.rot (endFlip E)) :
    (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣
      X * flowPoly G -
          (X - 1) * flowPoly (FlowPolynomial.deleteEdge (GoldenIdentity.flipGraph ρ x) x.1) +
        flowPoly (FlowPolynomial.deleteEdge G x.1) :=
  GoldenIdentity.tutte_flip hF hρ

/-- The flip keeps the contraction: `F_G - F_{G'} = F_{G' - e} - F_{G - e}`. -/
theorem flowPoly_sub_flip {G : LoopMultigraph V E} {ρ : RotationSystem G} {x : HalfEdge E}
    (hF : GoldenIdentity.FlipHyp ρ x) :
    flowPoly G - flowPoly (GoldenIdentity.flipGraph ρ x) =
      flowPoly (FlowPolynomial.deleteEdge (GoldenIdentity.flipGraph ρ x) x.1) -
        flowPoly (FlowPolynomial.deleteEdge G x.1) :=
  GoldenIdentity.flowPoly_sub_flip hF

/-- The flip of a planar rotation is planar. -/
theorem isPlanarMap_flip {G : LoopMultigraph V E} {ρ : RotationSystem G} {x : HalfEdge E}
    (hF : GoldenIdentity.FlipHyp ρ x) (hρ : IsPlanarMap ρ.rot (endFlip E)) :
    IsPlanarMap (GoldenIdentity.flipRot hF).rot (endFlip E) :=
  GoldenIdentity.isPlanarMap_flipRot hF hρ

end GraphPuzzles.GoldenIdentity.Claims
