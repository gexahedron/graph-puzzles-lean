module

public import GraphPuzzles.FlowPolynomial.Divisibility
public import GraphPuzzles.FlowPolynomial.Blanusa

@[expose] public section

/-!
# The divisors `240` and `1680` are best possible

`DividesAllSnarkValues n k` says that `n` divides `F_G(k)` for every finite cubic multigraph `G`
with no proper `3`-edge-colouring.  The Petersen graph (`F(0) = 240`, `F(8) = 1680 · 17`) and the
first Blanuša snark (`F(8) = 1680 · 11896`) show that every such `n` divides `240` for `k = 0` and
`1680` for `k = 8`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

/-- `n ∣ F_G(k)` for every finite cubic multigraph `G` with no proper `3`-edge-colouring. -/
def DividesAllSnarkValues (n k : ℤ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → (¬ ∃ g : E → Color, G.ProperOff ∅ g) →
      n ∣ (flowPoly G).eval k

theorem dividesAll_1680 : DividesAllSnarkValues 1680 8 :=
  fun _ _ _ _ _ _ G hc hnc ↦ dvd_1680_eval_eight G hc hnc

theorem dividesAll_336 : DividesAllSnarkValues 336 8 :=
  fun _ _ _ _ _ _ G hc hnc ↦ dvd_336_eval_eight G hc hnc

theorem dividesAll_48 : DividesAllSnarkValues 48 0 :=
  fun _ _ _ _ _ _ G hc hnc ↦ dvd_48_eval_zero G hc hnc

/-- `240` is best possible in Theorem 240 (the Petersen graph). -/
theorem dvd_240_of_dividesAll {n : ℤ} (h : DividesAllSnarkValues n 0) : n ∣ 240 := by
  have := h (Fin 10) (Fin 15) petersen petersen_cubic petersen_not_colourable
  rwa [flowPoly_petersen_eval_zero] at this

/-- `1680` is best possible in Corollary 336 (the Petersen graph and the first Blanuša snark). -/
theorem dvd_1680_of_dividesAll {n : ℤ} (h : DividesAllSnarkValues n 8) : n ∣ 1680 := by
  have hP := h (Fin 10) (Fin 15) petersen petersen_cubic petersen_not_colourable
  have hB := h (Fin 18) (Fin 27) blanusa blanusa_cubic blanusa_not_colourable
  rw [flowPoly_petersen_eval_eight] at hP
  rw [flowPoly_blanusa_evals.2.2] at hB
  -- Bézout: `(-2799) · 17 + 4 · 11896 = 1`.
  have hg := (hP.mul_left (-2799)).add (hB.mul_left 4)
  norm_num at hg
  exact hg

end GraphPuzzles.FlowPolynomial
