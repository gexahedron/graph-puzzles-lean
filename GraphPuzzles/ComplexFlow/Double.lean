module

public import GraphPuzzles.ComplexFlow.GFun

@[expose] public section

/-!
# §4: concavity of `F` (proof of `eq:double`)

For `1 ≤ z ≤ R` the function `p ↦ T(p) + W(r(p), z)` is concave on `[0, N]`.  As in the paper,
the second derivative is `T'' + W_xx (r')² + W_x r''`, where `W_xx ≤ 0`, `|W_x| < 4/3`,
`|K² - r⁴| ≤ 11/3` and `-r' > 11/12`, so that `r³ (T'' + W_x r'') < -11/9 + 11/9 = 0`.
We differentiate with respect to `α = γ - U p`; the second derivative has the same sign.
-/

namespace GraphPuzzles.ComplexFlow

open Real Set

/-! ### The second derivative of `W` in its first argument -/

/-- `∂²C/∂x²`. -/
noncomputable def Cxx (x z : ℝ) : ℝ := (z ^ 2 - 1) / (z * x ^ 3)

/-- `W_xx`. -/
noncomputable def wxx (x z : ℝ) : ℝ :=
  -(Cxx x z * (1 - cosRule x z 1 ^ 2) + cosRule x z 1 * Cx x z ^ 2) /
    ((1 - cosRule x z 1 ^ 2) * √(1 - cosRule x z 1 ^ 2))

theorem hasDerivAt_Cx {x z : ℝ} (hx : x ≠ 0) (hz : z ≠ 0) :
    HasDerivAt (fun x => Cx x z) (Cxx x z) x := by
  have hn : HasDerivAt (fun y : ℝ => y ^ 2 - z ^ 2 + 1) (2 * x) x := by
    have := ((hasDerivAt_pow 2 x).sub_const (z ^ 2)).add_const 1
    exact this.congr_deriv (by ring)
  have hd : HasDerivAt (fun y : ℝ => 2 * y ^ 2 * z) (4 * x * z) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).mul_const z
    exact this.congr_deriv (by ring)
  have h := hn.div hd (by positivity)
  refine h.congr_deriv ?_
  unfold Cxx
  field_simp
  ring

theorem hasDerivAt_wx {x z : ℝ} (hx : InR x) (hz : InR z) :
    HasDerivAt (fun x => wx x z) (wxx x z) x := by
  have hx0 := hx.pos
  have hz0 := hz.pos
  have hq : 0 < 1 - cosRule x z 1 ^ 2 := by have := cosRule_sq_lt_one hx hz; linarith
  have hC := hasDerivAt_C hx0.ne' hz0.ne'
  have hq' : HasDerivAt (fun x => 1 - cosRule x z 1 ^ 2) (-(2 * cosRule x z 1 * Cx x z)) x := by
    have := (hC.pow 2).const_sub 1
    exact this.congr_deriv (by ring)
  have hs := hq'.sqrt hq.ne'
  have hcx := hasDerivAt_Cx (z := z) hx0.ne' hz0.ne'
  have h := hcx.neg.div hs (sqrt_pos.2 hq).ne'
  refine h.congr_deriv ?_
  unfold wxx
  have hsq := sq_sqrt hq.le
  have hsp := sqrt_pos.2 hq
  simp only [Pi.neg_apply]
  field_simp
  rw [hsq]
  ring

theorem Cxx_nonneg {x z : ℝ} (hx : InR x) (hz : InR z) : 0 ≤ Cxx x z := by
  unfold Cxx
  have := hx.pos; have := hz.pos
  apply div_nonneg _ (by positivity)
  nlinarith [hz.1]

theorem cosRule_nonneg {x z : ℝ} (hx : InR x) (hz : InR z) : 0 ≤ cosRule x z 1 := by
  unfold cosRule
  have := hx.pos; have := hz.pos
  apply div_nonneg _ (by positivity)
  nlinarith [hx.1, hz.1]

/-- `W_xx ≤ 0`. -/
theorem wxx_nonpos {x z : ℝ} (hx : InR x) (hz : InR z) : wxx x z ≤ 0 := by
  have hq : 0 < 1 - cosRule x z 1 ^ 2 := by have := cosRule_sq_lt_one hx hz; linarith
  have h1 := Cxx_nonneg hx hz
  have h2 := cosRule_nonneg hx hz
  unfold wxx
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have : 0 ≤ Cxx x z * (1 - cosRule x z 1 ^ 2) + cosRule x z 1 * Cx x z ^ 2 := by positivity
  linarith

/-! ### Second derivatives of the model -/

/-- `d²T/dα²`. -/
noncomputable def mTdd (α : ℝ) : ℝ := -(KK * RR * sin α) / mD α ^ 2

/-- `d²r/dα²`. -/
noncomputable def mrdd (α : ℝ) : ℝ := (KK ^ 2 - mD α ^ 2) / (4 * mr α ^ 3)

theorem hasDerivAt_mD (α : ℝ) : HasDerivAt mD (2 * RR * sin α) α :=
  (((hasDerivAt_cos α).const_mul (2 * RR)).const_sub (1 + RR ^ 2)).congr_deriv (by ring)

theorem hasDerivAt_mTd (α : ℝ) : HasDerivAt mTd (mTdd α) α := by
  have hn : HasDerivAt (fun α => RR * cos α - 1) (-(RR * sin α)) α :=
    (((hasDerivAt_cos α).const_mul RR).sub_const 1).congr_deriv (by ring)
  have h := hn.div (hasDerivAt_mD α) (mD_pos α).ne'
  refine h.congr_deriv ?_
  unfold mTdd KK
  have := mD_pos α
  field_simp
  rw [mD]
  ring

theorem hasDerivAt_mrd (α : ℝ) : HasDerivAt mrd (mrdd α) α := by
  have hn : HasDerivAt (fun α => RR * sin α) (RR * cos α) α := (hasDerivAt_sin α).const_mul RR
  have h := hn.div (hasDerivAt_mr α) (mr_pos α).ne'
  refine h.congr_deriv ?_
  unfold mrdd mrd KK
  have hr := mr_pos α
  have hsq : mr α ^ 2 = mD α := mr_sq α
  have hs := sin_sq_add_cos_sq α
  field_simp
  have e4 : mD α ^ 2 = mr α ^ 4 := by rw [← hsq]; ring
  rw [e4]
  have : mr α ^ 4 = mr α ^ 2 * mr α ^ 2 := by ring
  rw [this, hsq, mD]
  have hs2 : sin α ^ 2 = 1 - cos α ^ 2 := by linarith
  rw [hs2]
  ring

/-- `(dr/dα)² ≥ 25/28` when `1 ≤ r ≤ R`. -/
theorem mrd_sq_ge {α : ℝ} (hr : InR (mr α)) : 25 / 28 ≤ mrd α ^ 2 := by
  have hpos := mr_pos α
  have hsq := mr_sq α
  have hR := RR_sq
  have hs := sin_sq_add_cos_sq α
  have hu1 : 1 ≤ mD α := by rw [← hsq]; nlinarith [hr.1]
  have hu2 : mD α ≤ 7 / 3 := by rw [← hsq, ← hR]; exact pow_le_pow_left₀ hpos.le hr.2 2
  rw [mrd, div_pow, mul_pow, hsq, le_div_iff₀ (by linarith)]
  -- `R cos α = (1 + R² - r²)/2`
  have hc : 2 * RR * cos α = 1 + RR ^ 2 - mD α := by rw [mD]; ring
  have : (RR * cos α) ^ 2 = ((1 + RR ^ 2 - mD α) / 2) ^ 2 := by rw [← hc]; ring
  have hsin : RR ^ 2 * sin α ^ 2 = RR ^ 2 - ((1 + RR ^ 2 - mD α) / 2) ^ 2 := by
    rw [← this]; nlinarith
  rw [hsin, hR]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 7 / 3 - mD α) (by linarith : (0 : ℝ) ≤ mD α - 16 / 21)]

theorem mrd_gt {α : ℝ} (h0 : 0 < α) (h1 : α < π) (hr : InR (mr α)) : 11 / 12 < mrd α := by
  have hsq := mrd_sq_ge hr
  have hpos : 0 < mrd α := by
    rw [mrd]; have := sin_pos_of_pos_of_lt_pi h0 h1; have := mr_pos α; have := RR_pos
    positivity
  nlinarith

theorem abs_KK_sq_sub {α : ℝ} (hr : InR (mr α)) : |KK ^ 2 - mD α ^ 2| ≤ 11 / 3 := by
  have hpos := mr_pos α
  have hsq := mr_sq α
  have hR := RR_sq
  have hu1 : 1 ≤ mD α := by rw [← hsq]; nlinarith [hr.1]
  have hu2 : mD α ≤ 7 / 3 := by rw [← hsq, ← hR]; exact pow_le_pow_left₀ hpos.le hr.2 2
  rw [KK_eq, abs_le]
  constructor <;> nlinarith

/-! ### Concavity -/

/-- `k_z(α) = T(α) + W(r(α), z)`. -/
noncomputable def kz (z α : ℝ) : ℝ := mT α + WW (mr α) z

/-- `k_z'`. -/
noncomputable def kzd (z α : ℝ) : ℝ := mTd α + wx (mr α) z * mrd α

/-- `k_z''`. -/
noncomputable def kzdd (z α : ℝ) : ℝ :=
  mTdd α + wxx (mr α) z * mrd α ^ 2 + wx (mr α) z * mrdd α

theorem hasDerivAt_kz {z α : ℝ} (hz : InR z) (hr : InR (mr α)) :
    HasDerivAt (kz z) (kzd z α) α :=
  (hasDerivAt_mT α).add ((hasDerivAt_WW hr hz).comp α (hasDerivAt_mr α))

theorem hasDerivAt_kzd {z α : ℝ} (hz : InR z) (hr : InR (mr α)) :
    HasDerivAt (kzd z) (kzdd z α) α := by
  have h := (hasDerivAt_mTd α).add
    (((hasDerivAt_wx hr hz).comp α (hasDerivAt_mr α)).mul (hasDerivAt_mrd α))
  refine h.congr_deriv ?_
  unfold kzdd
  simp only [Function.comp]
  ring

theorem kzdd_neg {z α : ℝ} (hz : InR z) (h0 : cc ≤ α) (h1 : α ≤ gam) : kzdd z α < 0 := by
  have hr := mr_InR h0 h1
  have hα0 : 0 < α := lt_of_lt_of_le cc_pos h0
  have hαπ : α < π := lt_of_le_of_lt h1 gam_lt_pi
  have hpos := mr_pos α
  have hsq := mr_sq α
  have hd := mrd_gt hα0 hαπ hr
  have hW := abs_wx_lt hr hz
  have hK := abs_KK_sq_sub hr
  have hxx := wxx_nonpos hr hz
  have hr3 : 0 < mr α ^ 3 := by positivity
  -- `T'' = -K r'/r³`
  have e1 : mTdd α = -(4 / 3) * mrd α / mr α ^ 3 := by
    rw [mTdd, mrd, KK_eq]
    have : mD α ^ 2 = mr α ^ 4 := by rw [← hsq]; ring
    rw [this]
    field_simp
  -- `|W_x r''| ≤ 11/(9 r³)`
  have e2 : wx (mr α) z * mrdd α ≤ 11 / 9 / mr α ^ 3 := by
    have : |wx (mr α) z * mrdd α| ≤ 11 / 9 / mr α ^ 3 := by
      rw [abs_mul, mrdd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * mr α ^ 3)]
      have : |KK ^ 2 - mD α ^ 2| / (4 * mr α ^ 3) ≤ 11 / 3 / (4 * mr α ^ 3) :=
        div_le_div_of_nonneg_right hK (by positivity)
      calc |wx (mr α) z| * (|KK ^ 2 - mD α ^ 2| / (4 * mr α ^ 3))
          ≤ 4 / 3 * (11 / 3 / (4 * mr α ^ 3)) :=
            mul_le_mul hW.le this (by positivity) (by norm_num)
        _ = 11 / 9 / mr α ^ 3 := by field_simp; ring
    exact (abs_le.1 this).2
  have e3 : wxx (mr α) z * mrd α ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hxx (sq_nonneg _)
  have e4 : -(4 / 3) * mrd α / mr α ^ 3 < -(11 / 9) / mr α ^ 3 := by
    apply div_lt_div_of_pos_right _ hr3
    linarith
  unfold kzdd
  rw [e1]
  have : -(11 / 9) / mr α ^ 3 + 11 / 9 / mr α ^ 3 = 0 := by ring
  linarith

/-- `α ↦ T(α) + W(r(α), z)` is concave on `[c, γ]`. -/
theorem kz_concave {z : ℝ} (hz : InR z) : ConcaveOn ℝ (Icc cc gam) (kz z) := by
  have hr : ∀ α ∈ Icc cc gam, InR (mr α) := fun α hα => mr_InR hα.1 hα.2
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (f' := kzd z) (f'' := kzdd z)
  · exact fun α hα => (hasDerivAt_kz hz (hr α hα)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun α hα => (hasDerivAt_kz hz (hr α ⟨hα.1.le, hα.2.le⟩)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun α hα => (hasDerivAt_kzd hz (hr α ⟨hα.1.le, hα.2.le⟩)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun α hα => (kzdd_neg hz hα.1.le hα.2.le).le

/-- `p ↦ T(p) + W(r(p), z)` is concave on `[0, N]`. -/
theorem Fp_concave {z : ℝ} (hz : InR z) :
    ConcaveOn ℝ (Icc 0 NN) (fun p => Tp p + WW (rp p) z) := by
  have h : ConcaveOn ℝ (Icc (gam - UU * NN) (gam - UU * 0)) (kz z) := by
    rw [mul_zero, sub_zero, gam_sub_NN]; exact kz_concave hz
  exact concave_comp_affine UU_pos h

end GraphPuzzles.ComplexFlow
