module

public import GraphPuzzles.FlowPolynomial.Mod16

@[expose] public section

/-!
# Divisibility of `F_G(0)` and `F_G(8)`

For every cubic multigraph `G` with no proper `3`-edge-colouring:

* `16 ∣ F_G(8)` (Lemma mod16; loops kill all flows, loopless graphs by `Mod16.lean`);
* `1680 ∣ F_G(8)` (Corollary 336), hence `336 ∣ F_G(8)`;
* `48 ∣ F_G(0)`, the `16 · 3` part of Theorem 240;
* `5 ∣ F_G(0) → 240 ∣ F_G(0)`: Agol and Krushkal's Theorem 1.2 gives the factor `5`.
  `AK18.Claims.five_dvd_flowPoly_zero` proves it, and `Final.theorem_240` combines the two steps.

The `16`-part of `F_G(0)` is derived as in the paper, from `F_G(q) = (q-1)(q-2)(q-3)(q-4) Q(q)`
with `Q ∈ ℤ[q]`: `16 ∣ F_G(8) = 840 Q(8)` forces `Q(8)` even, `8 ∣ Q(8) - Q(0)`, and
`F_G(0) = 24 Q(0)`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

universe uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
  (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g)
include hc hnc

/-- `16 ∣ F_G(8)`, as a count of nowhere-zero `F₂³`-flows. -/
theorem nzCount_color3_dvd : 16 ∣ nzCount Color3 G := by
  by_cases hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1
  · exact nzCount_color3_dvd_of_loopless G hl hc hnc
  · push Not at hl
    obtain ⟨l, hloop⟩ := hl
    rw [nzCount_eq_zero_of_loop G hc hloop]
    exact dvd_zero _

theorem flowPoly_eval_eight_eq : (flowPoly G).eval 8 = nzCount Color3 G := by
  have := flowPoly_eval_card G Color3
  rwa [nat_card_color3] at this

/-- **Lemma mod16** (for all cubic multigraphs without proper `3`-edge-colouring). -/
theorem dvd_sixteen_eval_eight : (16 : ℤ) ∣ (flowPoly G).eval 8 := by
  rw [flowPoly_eval_eight_eq G hc hnc]
  exact_mod_cast nzCount_color3_dvd G hc hnc

/-- The quotient by `(q-1)(q-2)(q-3)(q-4)` takes an even value at `8` and at `0`. -/
theorem exists_quotient :
    ∃ Q : Polynomial ℤ, flowPoly G = (X - 1) * (X - 2) * (X - 3) * (X - 4) * Q ∧
      2 ∣ Q.eval 8 ∧ 2 ∣ Q.eval 0 := by
  obtain ⟨Q, hQ⟩ := small_dvd G hc hnc
  refine ⟨Q, hQ, ?_⟩
  have h16 := dvd_sixteen_eval_eight G hc hnc
  rw [hQ] at h16
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat] at h16
  have h8 : (2 : ℤ) ∣ Q.eval 8 := by omega
  have hd : ((8 : ℤ) - 0) ∣ Q.eval 8 - Q.eval 0 := sub_dvd_eval_sub 8 0 Q
  refine ⟨h8, ?_⟩
  norm_num at hd
  omega

/-- **Corollary 336**, first part: `1680 ∣ F_G(8)`. -/
theorem dvd_1680_eval_eight : (1680 : ℤ) ∣ (flowPoly G).eval 8 := by
  obtain ⟨Q, hQ, h8, -⟩ := exists_quotient G hc hnc
  rw [hQ]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
  omega

theorem dvd_336_eval_eight : (336 : ℤ) ∣ (flowPoly G).eval 8 :=
  dvd_trans (by norm_num) (dvd_1680_eval_eight G hc hnc)

/-- **Theorem 240**, the part `16 · 3`: `48 ∣ F_G(0)`. -/
theorem dvd_48_eval_zero : (48 : ℤ) ∣ (flowPoly G).eval 0 := by
  obtain ⟨Q, hQ, -, h0⟩ := exists_quotient G hc hnc
  rw [hQ]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
  omega

/-- **Theorem 240** from the factor `5` (Agol–Krushkal, Theorem 1.2 of AK18). -/
theorem dvd_240_eval_zero_of_dvd_5 (h5 : (5 : ℤ) ∣ (flowPoly G).eval 0) :
    (240 : ℤ) ∣ (flowPoly G).eval 0 := by
  have := dvd_48_eval_zero G hc hnc
  omega

end GraphPuzzles.FlowPolynomial
