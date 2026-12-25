module

public import GraphPuzzles.FourColour.Tait

@[expose] public section

/-!
# Tait's reduction of the four-colour theorem

The four-colour theorem is NOT proved in this project.  It is stated in Gonthier's form
(`FourColour.FourColourHypermapStatement`, Gonthier, *Formal proof — the four-colour theorem*,
Notices AMS 55 (2008), theorem `four_color_hypermap` of the Coq development) and in the
equivalent form for the combinatorial maps of `GraphPuzzles.Planarity`
(`FourColour.FourColourMapStatement`).  Every theorem below is an implication from one of these
statements, or an unconditional lemma of Tait's reduction; each depends only on `propext`,
`Classical.choice` and `Quot.sound` (`Audit.lean`).

Graphs are `GraphPuzzles.LoopMultigraph`s (finite, loops and multiple edges allowed); planarity
is `GraphPuzzles.Planarity.IsPlanar` (a rotation system of genus zero on every component).
-/

namespace GraphPuzzles.FourColour.Claims

open GraphPuzzles GraphPuzzles.LoopMultigraph GraphPuzzles.Planarity GraphPuzzles.FlowPolynomial

universe u u₁ u₂

set_option linter.unusedSectionVars false

/-- Gonthier's hypermap form of the four-colour theorem implies the map form used here
(`edge = α`, `node = σ⁻¹`, `face = σ * α`). -/
theorem fourColourMap_of_hypermap (h : FourColourHypermapStatement.{u}) :
    FourColourMapStatement.{u} :=
  FourColour.fourColourMap_of_hypermap h

/-- For a map (`α` a fixed-point-free involution), the Euler equation of `Planarity` is
Gonthier's condition `genus = 0`. -/
theorem hypermapOfMap_planar {D : Type u} [Fintype D] {σ α : Equiv.Perm D}
    (hα : ∀ x, α (α x) = x) (hfix : ∀ x, α x ≠ x) (hp : IsPlanarMap σ α) :
    (hypermapOfMap σ α hα).Planar :=
  FourColour.hypermapOfMap_planar hα hfix hp

section Graph

variable {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Main lemma of Tait's reduction.** In a genus-zero rotation system of a multigraph, an edge
whose two half-edges lie in the same face is a bridge: some two-colouring of the vertices is
constant along every other edge and differs at the ends of this edge. -/
theorem exists_cut_of_sameCycle_face (G : LoopMultigraph V E) (ρ : RotationSystem G)
    (hp : IsPlanarMap ρ.rot (endFlip E)) (x : HalfEdge E)
    (hxf : (ρ.rot * endFlip E).SameCycle x (endFlip E x)) :
    ∃ c : V → Bool, (∀ f, f ≠ x.1 → c (G.endAt f 0) = c (G.endAt f 1)) ∧
      c (G.endAt x.1 0) ≠ c (G.endAt x.1 1) :=
  FourColour.exists_cut_of_sameCycle_face ρ hp x hxf

/-- The planar map of a bridgeless multigraph is bridgeless in Gonthier's sense. -/
theorem isBridgelessMap_of_isBridgeless (G : LoopMultigraph V E) (ρ : RotationSystem G)
    (hp : IsPlanarMap ρ.rot (endFlip E)) (hb : G.IsBridgeless) :
    IsBridgelessMap ρ.rot (endFlip E) :=
  FourColour.isBridgelessMap_of_isBridgeless ρ hp hb

/-- **Tait's colouring.** For a cubic multigraph with a rotation system, a face four-colouring
`k` of the map gives the proper 3-edge-colouring `e ↦ k (e, 0) + k (e, 1)` (colours `Fin 4`
read as the Klein group `Color = F₂ × F₂`). -/
theorem properOff_taitColouring (G : LoopMultigraph V E) (ρ : RotationSystem G)
    (hc : ∀ v, G.degree v = 3) (k : HalfEdge E → Fin 4)
    (hk : IsFaceColouring ρ.rot (endFlip E) k) :
    G.ProperOff ∅ (taitColouring k) :=
  FourColour.properOff_taitColouring ρ hc k hk

/-- **Tait (1880): four-colour theorem ⇒ 3-edge-colourings.** The four-colour theorem for planar
bridgeless maps implies Tait's form `FlowPolynomial.Final.TaitStatement`: every bridgeless planar
cubic multigraph has a proper 3-edge-colouring. -/
theorem taitStatement_of_fourColourMap (h4 : FourColourMapStatement.{u₂}) :
    Final.TaitStatement.{u₁, u₂} :=
  FourColour.taitStatement_of_fourColourMap h4

/-- Tait's form from Gonthier's hypermap form. -/
theorem taitStatement_of_fourColourHypermap (h4 : FourColourHypermapStatement.{u₂}) :
    Final.TaitStatement.{u₁, u₂} :=
  FourColour.taitStatement_of_fourColourHypermap h4

/-- **Snarks are non-planar**, given the four-colour theorem: a bridgeless cubic multigraph with
no proper 3-edge-colouring is not planar. -/
theorem not_isPlanar_of_fourColourMap (h4 : FourColourMapStatement.{u₂})
    (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : ¬ IsPlanar G := fun hp ↦
  hnc (taitStatement_of_fourColourMap.{u₁, u₂} h4 V E G hcub hb hp)

/-- **Strict case of Theorem golden** (gp5_4), given the four-colour theorem for planar maps:
for every bridgeless cubic multigraph `G` with `m` edges and without a proper 3-edge-colouring,
`F_G(2 - φ)² < (-φ)^m F_G(3 - φ)`. -/
theorem golden_strict_of_fourColourMap (h4 : FourColourMapStatement.{u₂})
    (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    evR (flowPoly G) aG ^ 2 < (-phi) ^ Fintype.card E * evR (flowPoly G) bG :=
  Final.theorem_golden_strict_of_tait (taitStatement_of_fourColourMap.{u₁, u₂} h4) G hcub hb hnc

/-- The strict case of Theorem golden from Gonthier's hypermap form of the four-colour
theorem. -/
theorem golden_strict_of_fourColourHypermap (h4 : FourColourHypermapStatement.{u₂})
    (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    evR (flowPoly G) aG ^ 2 < (-phi) ^ Fintype.card E * evR (flowPoly G) bG :=
  golden_strict_of_fourColourMap (fourColourMap_of_hypermap h4) G hcub hb hnc

end Graph

end GraphPuzzles.FourColour.Claims
