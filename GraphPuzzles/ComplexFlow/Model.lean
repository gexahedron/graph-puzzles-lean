module

public import GraphPuzzles.ComplexFlow.WFun
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# §4: the model triangle (display `eq:model`)

For an angle `α`, consider the triangle with a vertex at `O`, a side of length `R` from `O` and a
side of length `1` making the angle `α` with it.  Its third side is `r(α)`, and its angle at `O`
is `T(α)`:
`r(α)² = 1 + R² - 2R cos α`, `T(α) = arctan (sin α / (R - cos α))`.
The paper parametrises by the deficit `p`, with `α = γ - U p`; here we work with `α` and pass to
`p` in `GFun.lean`.
-/

namespace GraphPuzzles.ComplexFlow

open Real Set

/-- `r(α)²`. -/
noncomputable def mD (α : ℝ) : ℝ := 1 + RR ^ 2 - 2 * RR * cos α

/-- `r(α)`. -/
noncomputable def mr (α : ℝ) : ℝ := √(mD α)

/-- `T(α)`. -/
noncomputable def mT (α : ℝ) : ℝ := arctan (sin α / (RR - cos α))

/-- `dT/dα`. -/
noncomputable def mTd (α : ℝ) : ℝ := (RR * cos α - 1) / mD α

/-- `dr/dα`. -/
noncomputable def mrd (α : ℝ) : ℝ := RR * sin α / mr α

theorem RR_sub_cos_pos (α : ℝ) : 0 < RR - cos α := by
  have := cos_le_one α; have := one_lt_RR; linarith

theorem mD_pos (α : ℝ) : 0 < mD α := by
  have h1 := cos_le_one α
  have h2 := one_lt_RR
  have : 2 * RR * cos α ≤ 2 * RR := by nlinarith
  unfold mD; nlinarith

theorem mr_pos (α : ℝ) : 0 < mr α := sqrt_pos.2 (mD_pos α)

theorem mr_sq (α : ℝ) : mr α ^ 2 = mD α := sq_sqrt (mD_pos α).le

theorem one_add_sq_eq (α : ℝ) :
    1 + (sin α / (RR - cos α)) ^ 2 = mD α / (RR - cos α) ^ 2 := by
  have hc := RR_sub_cos_pos α
  rw [mD]; field_simp; nlinarith [sin_sq_add_cos_sq α]

theorem hasDerivAt_mT (α : ℝ) : HasDerivAt mT (mTd α) α := by
  have hc := RR_sub_cos_pos α
  have h1 := (hasDerivAt_sin α).div ((hasDerivAt_cos α).const_sub RR) hc.ne'
  refine h1.arctan.congr_deriv ?_
  have hnum : cos α * (RR - cos α) - sin α * -(-sin α) = RR * cos α - 1 := by
    linear_combination (-1 : ℝ) * sin_sq_add_cos_sq α
  simp only [Pi.div_apply]
  rw [hnum, one_add_sq_eq, mTd]
  have := mD_pos α
  field_simp

theorem hasDerivAt_mr (α : ℝ) : HasDerivAt mr (mrd α) α := by
  have h1 : HasDerivAt mD (2 * RR * sin α) α :=
    (((hasDerivAt_cos α).const_mul (2 * RR)).const_sub (1 + RR ^ 2)).congr_deriv (by ring)
  refine (h1.sqrt (mD_pos α).ne').congr_deriv ?_
  rw [mrd, mr]
  have := sqrt_pos.2 (mD_pos α)
  field_simp

theorem sqrt_one_add_sq (α : ℝ) :
    √(1 + (sin α / (RR - cos α)) ^ 2) = mr α / (RR - cos α) := by
  have hc := RR_sub_cos_pos α
  rw [one_add_sq_eq, sqrt_div' _ (by positivity), sqrt_sq hc.le, mr]

theorem cos_mT (α : ℝ) : cos (mT α) = (RR - cos α) / mr α := by
  rw [mT, cos_arctan, sqrt_one_add_sq]
  have := RR_sub_cos_pos α; have := mr_pos α
  field_simp

theorem sin_mT (α : ℝ) : sin (mT α) = sin α / mr α := by
  rw [mT, sin_arctan, sqrt_one_add_sq]
  have := RR_sub_cos_pos α; have := mr_pos α
  field_simp

theorem mr_mul_sin_mT (α : ℝ) : mr α * sin (mT α) = sin α := by
  rw [sin_mT]; have := mr_pos α; field_simp

theorem sin_add_mT (α : ℝ) : sin (α + mT α) = RR * sin (mT α) := by
  rw [sin_add, cos_mT, sin_mT]
  have := mr_pos α
  field_simp
  ring

theorem mrd_eq (α : ℝ) : mrd α = sin (α + mT α) := by
  rw [sin_add_mT, sin_mT, mrd]; ring

theorem mT_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) : 0 ≤ mT α :=
  arctan_nonneg.2 (div_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 h1) (RR_sub_cos_pos α).le)

theorem mT_pos {α : ℝ} (h0 : 0 < α) (h1 : α < π) : 0 < mT α := by
  rw [mT, ← arctan_zero]
  exact arctan_strictMono (div_pos (sin_pos_of_pos_of_lt_pi h0 h1) (RR_sub_cos_pos α))

theorem mT_lt (α : ℝ) : mT α < π / 2 := arctan_lt_pi_div_two _

/-- `T(α) = W(r(α), R)`. -/
theorem mT_eq_WW {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) : mT α = WW (mr α) RR := by
  have hr := mr_pos α
  have e : cosRule (mr α) RR 1 = cos (mT α) := by
    rw [cos_mT, cosRule, mr_sq, mD]
    have := RR_pos
    field_simp
    ring
  rw [WW, tri, e, arccos_cos (mT_nonneg h0 h1) (by linarith [mT_lt α, pi_pos])]

/-- The identity `sin T (sin (α + τ) - R sin τ) = sin α sin (T - τ)`. -/
theorem mT_identity (α τ : ℝ) :
    sin (mT α) * (sin (α + τ) - RR * sin τ) = sin α * sin (mT α - τ) := by
  have h := sin_add_mT α
  rw [sin_add] at h
  rw [sin_add, sin_sub]
  linear_combination (sin τ) * h

/-- `T(α) > τ` as soon as `sin (α + τ) > R sin τ`. -/
theorem lt_mT_of {α τ : ℝ} (h0 : 0 < α) (h1 : α < π) (_hτ0 : 0 ≤ τ) (hτ : τ < π)
    (h : RR * sin τ < sin (α + τ)) : τ < mT α := by
  have hid := mT_identity α τ
  have hT := mT_pos h0 h1
  have hTl := mT_lt α
  have hsT : 0 < sin (mT α) := sin_pos_of_pos_of_lt_pi hT (by linarith [pi_pos])
  have hsa := sin_pos_of_pos_of_lt_pi h0 h1
  have : 0 < sin (mT α - τ) := by
    have : 0 < sin (mT α) * (sin (α + τ) - RR * sin τ) := mul_pos hsT (by linarith)
    rw [hid] at this
    exact (pos_iff_pos_of_mul_pos this).1 hsa
  by_contra hc; push Not at hc
  have := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : mT α - τ ≤ 0) (by linarith)
  linarith

/-- `T(α) ≤ t` as soon as `sin (α + t) ≤ R sin t`. -/
theorem mT_le_of {α t : ℝ} (h0 : 0 < α) (h1 : α < π) (ht0 : 0 < t) (_ht : t < π)
    (h : sin (α + t) ≤ RR * sin t) : mT α ≤ t := by
  have hid := mT_identity α t
  have hT := mT_pos h0 h1
  have hTl := mT_lt α
  have hsT : 0 < sin (mT α) := sin_pos_of_pos_of_lt_pi hT (by linarith [pi_pos])
  have hsa := sin_pos_of_pos_of_lt_pi h0 h1
  by_contra hc; push Not at hc
  have hp : 0 < sin (mT α - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : sin (mT α) * (sin (α + t) - RR * sin t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsT.le (by linarith)
  rw [hid] at this
  have := mul_pos hsa hp
  linarith

/-! ### Values -/

theorem mD_gam : mD gam = RR ^ 2 := by
  rw [mD, cos_gam]; have := RR_pos; field_simp; ring

theorem mr_gam : mr gam = RR := by rw [mr, mD_gam, sqrt_sq RR_pos.le]

theorem gam_pos : 0 < gam := by rw [gam]; have := aa_lt; have := pi_gt'; linarith

theorem gam_lt_pi : gam < π := by rw [gam]; have := aa_pos; have := pi_pos; linarith

theorem mT_gam : mT gam = aa := by
  rw [mT_eq_WW gam_pos.le gam_lt_pi.le, mr_gam, WW_RR]

theorem mD_cc : mD cc = 1 := by rw [mD, cos_cc]; ring

theorem mr_cc : mr cc = 1 := by rw [mr, mD_cc, sqrt_one]

theorem cc_pos : 0 < cc := by have := cc_gt; linarith

theorem cc_lt_pi : cc < π := by have := cc_lt; have := pi_gt'; linarith

theorem mT_cc : mT cc = cc := by
  rw [mT_eq_WW cc_pos.le cc_lt_pi.le, mr_cc, WW, tri, cosRule]
  congr 1
  have := RR_pos
  field_simp
  ring

/-- `α_M = π/2 - b`, the angle of deficit `M`. -/
noncomputable def alM : ℝ := π / 2 - bb

theorem cos_alM : cos alM = 1 / RR := by rw [alM, cos_pi_div_two_sub, sin_bb]

theorem sin_alM : sin alM = 2 / (√3 * RR) := by rw [alM, sin_pi_div_two_sub, cos_bb]

theorem mD_alM : mD alM = 4 / 3 := by
  rw [mD, cos_alM, RR_sq]; have := RR_pos; field_simp; norm_num

theorem tan_bb : tan bb = √3 / 2 := by
  rw [tan_eq_sin_div_cos, sin_bb, cos_bb]
  have := RR_pos; have := sqrt3_pos
  field_simp

theorem bb_eq_arctan : bb = arctan (√3 / 2) := by
  rw [← tan_bb, arctan_tan (by linarith [bb_pos, pi_pos]) bb_lt_pi_div_two]

theorem mT_alM : mT alM = bb := by
  rw [bb_eq_arctan, mT, sin_alM, cos_alM]
  congr 1
  have := RR_pos; have := sqrt3_pos
  have h3 : RR ^ 2 = 7 / 3 := RR_sq
  have hne : RR - 1 / RR ≠ 0 := by
    have := one_lt_RR
    have : 1 / RR < 1 := by rw [div_lt_one RR_pos]; exact this
    linarith
  rw [div_eq_div_iff hne (by norm_num)]
  field_simp
  rw [sqrt3_sq, h3]
  ring

/-- `T ≤ b` everywhere: `b` is the maximum of `T`. -/
theorem mT_le_bb (α : ℝ) : mT α ≤ bb := by
  rw [bb_eq_arctan, mT, arctan_le_arctan_iff, div_le_div_iff₀ (RR_sub_cos_pos α) (by norm_num)]
  have h7 := sqrt3_mul_RR_sq
  have hs := sin_sq_add_cos_sq α
  have hp : 0 < √3 * RR := mul_pos sqrt3_pos RR_pos
  have h3 := sqrt3_sq
  nlinarith [sq_nonneg (√3 * sin α - 2 * cos α), sq_nonneg (2 * sin α + √3 * cos α - √3 * RR)]

/-! ### Monotonicity and concavity in `α` -/

theorem mD_mono {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ π) : mD α₁ ≤ mD α₂ := by
  have := cos_le_cos_of_nonneg_of_le_pi h0 h2 h12
  have := RR_pos
  unfold mD; nlinarith

theorem mr_mono {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ π) : mr α₁ ≤ mr α₂ :=
  sqrt_le_sqrt (mD_mono h0 h12 h2)

theorem mr_InR {α : ℝ} (h0 : cc ≤ α) (h1 : α ≤ gam) : InR (mr α) := by
  constructor
  · rw [← mr_cc]; exact mr_mono cc_pos.le h0 (h1.trans gam_lt_pi.le)
  · rw [← mr_gam]; exact mr_mono (cc_pos.le.trans h0) h1 gam_lt_pi.le

theorem mTd_anti {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ π) :
    mTd α₂ ≤ mTd α₁ := by
  have hc := cos_le_cos_of_nonneg_of_le_pi h0 h2 h12
  have d1 := mD_pos α₁
  have d2 := mD_pos α₂
  rw [mTd, mTd, div_le_div_iff₀ d2 d1, mD, mD]
  have := one_lt_RR
  have hR := RR_sq
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (by nlinarith : (0 : ℝ) ≤ RR * (RR ^ 2 - 1))]

theorem mT_concave : ConcaveOn ℝ (Icc 0 π) mT := by
  have hd : deriv mT = mTd := funext fun α => (hasDerivAt_mT α).deriv
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 π)
  · exact fun α _ => (hasDerivAt_mT α).continuousAt.continuousWithinAt
  · exact fun α _ => (hasDerivAt_mT α).differentiableAt.differentiableWithinAt
  · rw [hd, interior_Icc]
    intro x hx y hy hxy
    exact mTd_anti hx.1.le hxy hy.2.le

/-! ### Concave functions on intervals -/

theorem concave_ge_min {f : ℝ → ℝ} {u v x : ℝ} (hf : ConcaveOn ℝ (Icc u v) f)
    (hx : x ∈ Icc u v) : min (f u) (f v) ≤ f x := by
  have huv : u ≤ v := hx.1.trans hx.2
  have := hf.min_le_of_mem_Icc (x := u) (y := v) (z := x) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ hx
  simpa using this

/-- The chord below a concave function. -/
theorem concave_chord_le {f : ℝ → ℝ} {u v x : ℝ} (hf : ConcaveOn ℝ (Icc u v) f)
    (huv : u < v) (hx : x ∈ Icc u v) :
    f u + (f v - f u) * ((x - u) / (v - u)) ≤ f x := by
  have hθ0 : 0 ≤ (x - u) / (v - u) := div_nonneg (by linarith [hx.1]) (by linarith)
  have hθ1 : (x - u) / (v - u) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [hx.2]
  have := hf.2 (⟨le_rfl, huv.le⟩ : u ∈ Icc u v) (⟨huv.le, le_rfl⟩ : v ∈ Icc u v)
    (by linarith : (0 : ℝ) ≤ 1 - (x - u) / (v - u)) hθ0 (by ring)
  simp only [smul_eq_mul] at this
  have e : (1 - (x - u) / (v - u)) * u + (x - u) / (v - u) * v = x := by
    rw [show (1 - (x - u) / (v - u)) * u + (x - u) / (v - u) * v =
      u + (x - u) / (v - u) * (v - u) by ring, div_mul_cancel₀ _ (sub_pos.2 huv).ne']
    ring
  rw [e] at this
  linarith

/-- A concave function with a maximum at `m` is monotone on `[u, m]`. -/
theorem concave_mono_of_max {f : ℝ → ℝ} {u v m : ℝ} (hf : ConcaveOn ℝ (Icc u v) f)
    (hm : m ∈ Icc u v) (hmax : ∀ x ∈ Icc u v, f x ≤ f m) : MonotoneOn f (Icc u m) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with h | h
  · rw [h]; exact hmax x ⟨hx.1, hx.2.trans hm.2⟩
  rcases eq_or_lt_of_le hxy with h' | h'
  · rw [h']
  have hxm : x < m := by linarith
  have hsub : ConcaveOn ℝ (Icc x m) f :=
    hf.subset (Icc_subset_Icc hx.1 hm.2) (convex_Icc x m)
  have := concave_chord_le hsub hxm ⟨hxy, hy.2⟩
  have hfm := hmax x ⟨hx.1, hx.2.trans hm.2⟩
  have hθ : 0 ≤ (y - x) / (m - x) := div_nonneg (by linarith) (by linarith)
  nlinarith

/-- A concave function with a maximum at `m` is antitone on `[m, v]`. -/
theorem concave_anti_of_max {f : ℝ → ℝ} {u v m : ℝ} (hf : ConcaveOn ℝ (Icc u v) f)
    (hm : m ∈ Icc u v) (hmax : ∀ x ∈ Icc u v, f x ≤ f m) : AntitoneOn f (Icc m v) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; exact hmax y ⟨hm.1.trans hy.1, hy.2⟩
  rcases eq_or_lt_of_le hxy with h' | h'
  · rw [h']
  have hsub : ConcaveOn ℝ (Icc m y) f :=
    hf.subset (Icc_subset_Icc hm.1 hy.2) (convex_Icc m y)
  have := concave_chord_le hsub (by linarith) ⟨hx.1, hxy⟩
  have hfm := hmax y ⟨hm.1.trans hy.1, hy.2⟩
  have hθ : (x - m) / (y - m) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  nlinarith

/-- Concavity is preserved by the affine substitution `α = γ - U p`. -/
theorem concave_comp_affine {f : ℝ → ℝ} {u v s k : ℝ} (hk : 0 < k)
    (hf : ConcaveOn ℝ (Icc (s - k * v) (s - k * u)) f) :
    ConcaveOn ℝ (Icc u v) (fun p => f (s - k * p)) := by
  refine ⟨convex_Icc u v, fun x hx y hy a b ha hb hab => ?_⟩
  have mx : s - k * x ∈ Icc (s - k * v) (s - k * u) :=
    ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
  have my : s - k * y ∈ Icc (s - k * v) (s - k * u) :=
    ⟨by nlinarith [hy.2], by nlinarith [hy.1]⟩
  have := hf.2 mx my ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : a * (s - k * x) + b * (s - k * y) = s - k * (a * x + b * y) := by
    linear_combination s * hab
  rw [e] at this
  exact this

end GraphPuzzles.ComplexFlow
