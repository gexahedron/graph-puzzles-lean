module

public import GraphPuzzles.AK18.Main
public import GraphPuzzles.FlowPolynomial.Claims

@[expose] public section

/-!
# Claims of the `AK18` lane

Agol–Krushkal, *Structure of the flow and Yamada polynomials of cubic graphs*,
arXiv:1801.00502, Theorem 1.2: for every cubic graph `G` without a 3-edge-colouring,
`5 ∣ F_G(0)`.  With the unconditional part of Theorem 240 (`48 ∣ F_G(0)`) this gives
`240 ∣ F_G(0)`.
-/

namespace GraphPuzzles.AK18.Claims

open GraphPuzzles GraphPuzzles.FlowPolynomial Polynomial

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **AK18 Theorem 1.2.** Every finite cubic multigraph (loops allowed) without a proper
3-edge-colouring has `5 ∣ F_G(0)`. -/
theorem five_dvd_flowPoly_zero (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : (5 : ℤ) ∣ (flowPoly G).eval 0 :=
  AK18.five_dvd_flowPoly_zero G hc hnc

/-- **Theorem 240.** Every finite cubic multigraph without a proper 3-edge-colouring has
`240 ∣ F_G(0)`. -/
theorem theorem_240 (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : (240 : ℤ) ∣ (flowPoly G).eval 0 :=
  FlowPolynomial.Claims.theorem_240_of_five G hc hnc (five_dvd_flowPoly_zero G hc hnc)

end GraphPuzzles.AK18.Claims
