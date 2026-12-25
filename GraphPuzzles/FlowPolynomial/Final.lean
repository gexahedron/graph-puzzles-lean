module

public import GraphPuzzles.FlowPolynomial.Claims
public import GraphPuzzles.GoldenIdentity.Claims
public import GraphPuzzles.AK18.Claims

@[expose] public section

/-!
# Final statements of GP V.4: Theorem 240, Theorem golden and Corollary conjugate-eq

`Final.theorem_240` combines `Claims.theorem_240_of_five` with the factor `5` of Agol and
Krushkal (arXiv:1801.00502, Theorem 1.2), proved in `GraphPuzzles/AK18/`.

`FlowPolynomial.Claims.theorem_golden'` and `corollary_conjugate_eq'` take the planar golden
identity as the hypothesis `GoldenIdentityStatement`.  The proof of this identity
(`GoldenIdentity.Claims.golden_identity`, Tutte's identity, AK18 (7.1)) gives both statements
for every bridgeless cubic multigraph.

For snarks, strictness is proved equivalent to Tait's form of the four-colour theorem.
The latter is an explicit hypothesis of `theorem_golden_strict_of_tait`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.FlowPolynomial.Final

open GraphPuzzles LoopMultigraph FlowPolynomial

universe u₁ u₂

variable {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 240** (gp5_4): every finite cubic multigraph without a proper `3`-edge-colouring
has `240 ∣ F_G(0)`. -/
theorem theorem_240 (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : (240 : ℤ) ∣ (flowPoly G).eval 0 :=
  AK18.Claims.theorem_240 G hc hnc

/-- The planar golden identity in the form used by the assembly of Theorem golden. -/
theorem goldenIdentityStatement : GoldenIdentityStatement :=
  fun _ _ _ _ _ _ G h hG ↦ GoldenIdentity.Claims.golden_identity G h hG

/-- **Theorem golden** (gp5_4): for every bridgeless cubic multigraph `G` with `m` edges,
`F_G(2 - φ)² ≤ (-φ)^m F_G(3 - φ)`, with equality if and only if `G` is planar. -/
theorem theorem_golden (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    evR (flowPoly G) aG ^ 2 ≤ (-phi) ^ Fintype.card E * evR (flowPoly G) bG ∧
      ((-phi) ^ Fintype.card E * evR (flowPoly G) bG = evR (flowPoly G) aG ^ 2 ↔
        Planarity.IsPlanar G) :=
  Claims.theorem_golden' goldenIdentityStatement G hcub hb

/-- **Corollary conjugate-eq** (gp5_4): for every bridgeless cubic multigraph `G` with `m`
edges, `F_G(φ + 2) = φ^m F_G(φ + 1)²` if and only if `G` is planar, and the same holds with
`|F_G(φ + 2)|` in place of `F_G(φ + 2)`. -/
theorem corollary_conjugate_eq (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    (evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 ↔
        Planarity.IsPlanar G) ∧
      (|evR (flowPoly G) (phi + 2)| = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 ↔
        Planarity.IsPlanar G) :=
  Claims.corollary_conjugate_eq' goldenIdentityStatement G hcub hb

/-- **Tait's form of the four-colour theorem**: every bridgeless planar cubic multigraph has a
proper `3`-edge-colouring.  It is stated here as a proposition and is NOT proved in this
project; the strict case of Theorem golden is equivalent to it given `theorem_golden`. -/
def TaitStatement : Prop :=
  ∀ (V' : Type u₁) (E' : Type u₂) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V' E'), (∀ v, G.degree v = 3) → G.IsBridgeless → Planarity.IsPlanar G →
      ∃ g : E' → Color, G.ProperOff ∅ g

/-- **Strict case of Theorem golden, from the four-colour theorem** (implication only): if every
bridgeless planar cubic multigraph is `3`-edge-colourable, then the golden inequality is strict
for every bridgeless cubic multigraph without a proper `3`-edge-colouring. -/
theorem theorem_golden_strict_of_tait (h4 : TaitStatement.{u₁, u₂}) (G : LoopMultigraph V E)
    (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    evR (flowPoly G) aG ^ 2 < (-phi) ^ Fintype.card E * evR (flowPoly G) bG := by
  obtain ⟨hle, hiff⟩ := theorem_golden G hcub hb
  refine lt_of_le_of_ne hle fun heq => hnc ?_
  exact h4 V E G hcub hb (hiff.1 heq.symm)

/-- Conversely, the strict case of Theorem golden for all graphs gives Tait's form of the
four-colour theorem: the two are equivalent given `theorem_golden`. -/
theorem tait_of_theorem_golden_strict
    (hs : ∀ (V' : Type u₁) (E' : Type u₂) [Fintype V'] [Fintype E'] [DecidableEq V']
      [DecidableEq E'] (G : LoopMultigraph V' E'), (∀ v, G.degree v = 3) → G.IsBridgeless →
      (¬ ∃ g : E' → Color, G.ProperOff ∅ g) →
        evR (flowPoly G) aG ^ 2 < (-phi) ^ Fintype.card E' * evR (flowPoly G) bG) :
    TaitStatement.{u₁, u₂} := by
  intro V' E' _ _ _ _ G hcub hb hp
  by_contra hnc
  have hlt := hs V' E' G hcub hb hnc
  have heq := ((theorem_golden G hcub hb).2.2 hp)
  exact (ne_of_lt hlt) heq.symm

end GraphPuzzles.FlowPolynomial.Final
