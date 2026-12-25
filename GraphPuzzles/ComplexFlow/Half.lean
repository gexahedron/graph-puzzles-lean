module

public import GraphPuzzles.ComplexFlow.Replace
public import GraphPuzzles.ComplexFlow.GFun

@[expose] public section

/-!
# §4: display `eq:half`

Every outer side, with deficit `p = (γ - α)/U`, satisfies `t + W(x, R) ≥ 2a + U g(p)`.
For `p ≥ 0` this is Lemma 4.1 with `z = R`.  For `p < 0` we use `t ≥ arcsin (sin α / R)` and the
concavity of `α ↦ arcsin (sin α / R)` on `[0, π/2]`.
-/

namespace GraphPuzzles.ComplexFlow

open Real Set

/-- `α ↦ arcsin (sin α / R)`. -/
noncomputable def hS (α : ℝ) : ℝ := arcsin (sin α / RR)

/-- Its derivative. -/
noncomputable def hSd (α : ℝ) : ℝ := 1 / √(1 - (sin α / RR) ^ 2) * (cos α / RR)

theorem sin_div_RR_sq_lt (α : ℝ) : (sin α / RR) ^ 2 < 1 := by
  have h1 := sin_sq_le_one α
  have hR := one_lt_RR
  rw [div_pow, div_lt_one (by positivity)]
  nlinarith

theorem hasDerivAt_hS (α : ℝ) : HasDerivAt hS (hSd α) α := by
  have h := sin_div_RR_sq_lt α
  have h1 : sin α / RR ≠ -1 := by intro e; rw [e] at h; norm_num at h
  have h2 : sin α / RR ≠ 1 := by intro e; rw [e] at h; norm_num at h
  exact (hasDerivAt_arcsin h1 h2).comp α ((hasDerivAt_sin α).div_const RR)

theorem hSd_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π / 2) : 0 ≤ hSd α := by
  have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1
  unfold hSd
  have := RR_pos
  positivity

theorem hSd_sq (α : ℝ) : hSd α ^ 2 = cos α ^ 2 / (RR ^ 2 - sin α ^ 2) := by
  have h := sin_div_RR_sq_lt α
  have hq : 0 < 1 - (sin α / RR) ^ 2 := by linarith
  have hR := RR_pos
  rw [hSd, mul_pow, div_pow, one_pow, sq_sqrt hq.le]
  have : RR ^ 2 - sin α ^ 2 = RR ^ 2 * (1 - (sin α / RR) ^ 2) := by field_simp
  rw [this]
  field_simp

theorem hSd_anti {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ π / 2) :
    hSd α₂ ≤ hSd α₁ := by
  have n1 := hSd_nonneg h0 (h12.trans h2)
  have n2 := hSd_nonneg (h0.trans h12) h2
  rw [← pow_le_pow_iff_left₀ n2 n1 two_ne_zero, hSd_sq, hSd_sq]
  have hs : sin α₁ ≤ sin α₂ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h2 h12
  have hs1 : 0 ≤ sin α₁ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hss : sin α₁ ^ 2 ≤ sin α₂ ^ 2 := pow_le_pow_left₀ hs1 hs 2
  have hR := RR_sq
  have hd1 : 0 < RR ^ 2 - sin α₁ ^ 2 := by nlinarith [sin_sq_le_one α₁]
  have hd2 : 0 < RR ^ 2 - sin α₂ ^ 2 := by nlinarith [sin_sq_le_one α₂]
  rw [div_le_div_iff₀ hd2 hd1, cos_sq', cos_sq']
  nlinarith

theorem hS_concave : ConcaveOn ℝ (Icc 0 (π / 2)) hS := by
  have hd : deriv hS = hSd := funext fun α => (hasDerivAt_hS α).deriv
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
  · exact fun α _ => (hasDerivAt_hS α).continuousAt.continuousWithinAt
  · exact fun α _ => (hasDerivAt_hS α).differentiableAt.differentiableWithinAt
  · rw [hd, interior_Icc]
    intro x hx y hy hxy
    exact hSd_anti hx.1.le hxy hy.2.le

theorem hS_gam : hS gam = aa := by
  have : sin gam / RR = sin aa := by
    rw [sin_gam, sin_aa]
    have := RR_pos; have := sqrt3_pos
    field_simp
    rw [RR_sq]
    nlinarith [sqrt3_sq]
  rw [hS, this, arcsin_sin (by linarith [aa_pos, pi_pos]) (by linarith [aa_lt, pi_gt'])]

/-- `α_L = 2π/3 - c`, the angle of deficit `-λ`. -/
noncomputable def alL : ℝ := 2 * π / 3 - cc

theorem alL_sub_gam : alL - gam = lam * UU := by rw [lam_eq, alL, gam]; ring

theorem hS_alL : aa + 35 / 100 * UU < hS alL := by
  have h : RR * sin (aa + 35 / 100 * UU) < sin alL := sin_arcsin_bound
  have hR := RR_pos
  have hU := UU_lt
  have ha := aa_lt
  have hp := pi_gt'
  have hx : aa + 35 / 100 * UU ∈ Icc (-(π / 2)) (π / 2) := by
    constructor <;> nlinarith [aa_pos, UU_pos]
  rw [← arcsin_sin hx.1 hx.2, hS]
  apply arcsin_lt_arcsin (by linarith [neg_one_le_sin (aa + 35 / 100 * UU)])
  · rw [lt_div_iff₀ hR]; linarith
  · rw [div_le_one hR]; linarith [sin_le_one alL, one_lt_RR]

namespace Outer

variable {y x ℓ : ℝ} (S : Outer y x ℓ)
include S

/-- `t ≥ arcsin (sin α / R)`. -/
theorem hS_le_t : hS (tri y ℓ x) ≤ tri y x ℓ := by
  have hl := S.lower
  have hst := S.sin_t_pos
  have hR := RR_pos
  have h1 : sin (tri y ℓ x) / RR ≤ sin (tri y x ℓ) := by
    rw [div_le_iff₀ hR]; nlinarith [S.hx.2]
  calc hS (tri y ℓ x) ≤ arcsin (sin (tri y x ℓ)) := arcsin_le_arcsin h1
    _ = tri y x ℓ := arcsin_sin (by linarith [S.t_pos, pi_pos]) S.t_lt.le

/-- **`eq:half` for `p < 0`.** -/
theorem half_neg (hp : gam < tri y ℓ x) :
    2 * aa + UU * gg ((gam - tri y ℓ x) / UU) ≤ tri y x ℓ + WW x RR := by
  have hU := UU_pos
  have hW := aa_le_WW S.hx InR_RR
  have ht := S.hS_le_t
  have hal := S.al_le
  have hbet := bet_lt
  have hc := cc_gt
  have hp1 := pi_lt'
  have hp2 := pi_gt'
  have hlam := lam_pos
  have hc2 := cc_lt
  have hal0 := S.al_pos
  set α := tri y ℓ x with hα
  have hneg : (gam - α) / UU < 0 := div_neg_of_neg_of_pos (by linarith) hU
  have hg : gg ((gam - α) / UU) = 35 / 100 * min ((α - gam) / (lam * UU)) 1 := by
    rw [gg, ite_eq_left hneg]
    congr 2
    field_simp
    ring
  rw [hg]
  have hmin := min_le_left ((α - gam) / (lam * UU)) 1
  have hmin1 := min_le_right ((α - gam) / (lam * UU)) 1
  have hL := alL_sub_gam
  -- `hS α ≥ a + 0.35 U min (θ, 1)`
  have key : aa + UU * (35 / 100 * min ((α - gam) / (lam * UU)) 1) ≤ hS α := by
    rcases le_or_gt α alL with h | h
    · have hsub : ConcaveOn ℝ (Icc gam alL) hS :=
        hS_concave.subset (Icc_subset_Icc gam_pos.le (by rw [alL]; linarith)) (convex_Icc _ _)
      have hch := concave_chord_le hsub (by linarith) (x := α) ⟨hp.le, h⟩
      rw [hS_gam, hL] at hch
      have hθ : 0 ≤ (α - gam) / (lam * UU) := div_nonneg (by linarith) (by positivity)
      have hA := hS_alL
      have : 35 / 100 * UU * ((α - gam) / (lam * UU)) ≤ (hS alL - aa) * ((α - gam) / (lam * UU)) :=
        mul_le_mul_of_nonneg_right (by linarith) hθ
      nlinarith
    · have hsin : sin alL ≤ sin α := by
        have e := sin_sub_sin α alL
        have p1 : 0 ≤ sin ((α - alL) / 2) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rw [alL]; linarith)
        have p2 : 0 ≤ cos ((α + alL) / 2) :=
          cos_nonneg_of_neg_pi_div_two_le_of_le (by rw [alL]; linarith) (by rw [alL]; linarith)
        have := mul_nonneg (mul_nonneg two_pos.le p1) p2
        linarith
      have : hS alL ≤ hS α := arcsin_le_arcsin (div_le_div_of_nonneg_right hsin RR_pos.le)
      have hA := hS_alL
      nlinarith
  linarith

/-- **`eq:half`**: `t + W(x, R) ≥ 2a + U g(p)`. -/
theorem half : 2 * aa + UU * gg ((gam - tri y ℓ x) / UU) ≤ tri y x ℓ + WW x RR := by
  rcases le_or_gt (tri y ℓ x) gam with h | h
  · have hU := UU_pos
    have hc := S.cc_le_al
    have hp0 : 0 ≤ (gam - tri y ℓ x) / UU := div_nonneg (by linarith) hU.le
    have hpN : (gam - tri y ℓ x) / UU ≤ NN := by
      rw [div_le_iff₀ hU, NN_eq]; linarith
    rw [gg_of_nonneg hp0 hpN, Tp]
    have e : gam - UU * ((gam - tri y ℓ x) / UU) = tri y ℓ x := by field_simp; ring
    rw [e]
    have := S.half_nonneg h
    have : UU * (2 * (mT (tri y ℓ x) - aa) / UU) = 2 * (mT (tri y ℓ x) - aa) := by
      field_simp
    linarith
  · exact S.half_neg h

end Outer

end GraphPuzzles.ComplexFlow
