module

public import GraphPuzzles.ComplexFlow.Numerics

@[expose] public section

/-!
# The constants of the paper

`R = √(7/3)`, `a = arccos (11/14)`, `b = π/3 - a/2` (so that `a + 2b = 2π/3` and `sin b = 1/R`),
`c = arccos (R/2)`, `γ = π/2 - a/2`, `U = 2π/3 - 3a`, `M = (2γ - 2π/3)/U`, `N = (γ - c)/U`,
`λ = N - M`.  All angles are in radians.  The numerical bounds of display `eq:constants` and
`eq:numerics` of the paper are proved here from Taylor bounds (`Numerics.lean`) and
`Real.pi_gt_d20`, `Real.pi_lt_d20`.
-/

namespace GraphPuzzles.ComplexFlow

open Real

/-- `R = √(7/3)`. -/
noncomputable def RR : ℝ := √(7 / 3)
/-- `a = arccos (11/14)`. -/
noncomputable def aa : ℝ := arccos (11 / 14)
/-- `b = π/3 - a/2`; it equals `arcsin (1/R)` (`bb_eq_arcsin`). -/
noncomputable def bb : ℝ := π / 3 - aa / 2
/-- `c = arccos (R/2)`. -/
noncomputable def cc : ℝ := arccos (RR / 2)
/-- `γ = 90° - a/2`. -/
noncomputable def gam : ℝ := π / 2 - aa / 2
/-- `U = 120° - 3a`. -/
noncomputable def UU : ℝ := 2 * π / 3 - 3 * aa
/-- `M = (2γ - 120°)/U`. -/
noncomputable def MM : ℝ := (2 * gam - 2 * π / 3) / UU
/-- `N = (γ - c)/U`. -/
noncomputable def NN : ℝ := (gam - cc) / UU
/-- `λ = N - M`. -/
noncomputable def lam : ℝ := NN - MM
/-- `K = R² - 1 = 4/3`. -/
noncomputable def KK : ℝ := RR ^ 2 - 1

/-! ### `R` -/

theorem RR_sq : RR ^ 2 = 7 / 3 := by
  rw [RR, sq_sqrt (by norm_num)]

theorem RR_mul_self : RR * RR = 7 / 3 := by rw [← sq, RR_sq]

theorem RR_pos : 0 < RR := sqrt_pos.2 (by norm_num)

theorem KK_eq : KK = 4 / 3 := by rw [KK, RR_sq]; norm_num

theorem RR_gt : (15275252316 : ℝ) / 10000000000 < RR := by
  rw [RR, lt_sqrt (by norm_num)]; norm_num

theorem RR_lt : RR < (15275252317 : ℝ) / 10000000000 := by
  rw [RR, sqrt_lt' (by norm_num)]; norm_num

theorem one_lt_RR : 1 < RR := by have := RR_gt; linarith

theorem RR_lt_two : RR < 2 := by have := RR_lt; linarith

theorem sqrt3_sq : √3 ^ 2 = 3 := sq_sqrt (by norm_num)

theorem sqrt3_pos : 0 < √3 := sqrt_pos.2 (by norm_num)

theorem sqrt3_gt : (1732050807 : ℝ) / 1000000000 < √3 := by
  rw [lt_sqrt (by norm_num)]; norm_num

theorem sqrt3_lt : √3 < (1732050808 : ℝ) / 1000000000 := by
  rw [sqrt_lt' (by norm_num)]; norm_num

/-- `√3 · R = √7`; we only need `(√3 R)² = 7`. -/
theorem sqrt3_mul_RR_sq : (√3 * RR) ^ 2 = 7 := by
  rw [mul_pow, sqrt3_sq, RR_sq]; norm_num

/-! ### Bounds for `π` -/

theorem pi_gt' : (314159265358979323846 : ℝ) / 100000000000000000000 < π := by
  have := Real.pi_gt_d20; norm_num at this ⊢; linarith

theorem pi_lt' : π < (314159265358979323847 : ℝ) / 100000000000000000000 := by
  have := Real.pi_lt_d20; norm_num at this ⊢; linarith

/-! ### Comparing angles through their cosines -/

theorem lt_arccos_of_lt_cos {x y : ℝ} (_hx0 : 0 ≤ x) (hxπ : x ≤ π) (hy1 : -1 ≤ y)
    (h : y < cos x) : x < arccos y := by
  by_contra hcon
  push Not at hcon
  have hy2 : y ≤ 1 := by have := cos_le_one x; linarith
  have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg y) hxπ hcon
  rw [cos_arccos hy1 hy2] at this
  linarith

theorem arccos_lt_of_cos_lt {x y : ℝ} (hx0 : 0 ≤ x) (_hxπ : x ≤ π) (hy2 : y ≤ 1)
    (h : cos x < y) : arccos y < x := by
  by_contra hcon
  push Not at hcon
  have hy1 : -1 ≤ y := by have := neg_one_le_cos x; linarith
  have := cos_le_cos_of_nonneg_of_le_pi hx0 (arccos_le_pi y) hcon
  rw [cos_arccos hy1 hy2] at this
  linarith

/-! ### `a` -/

theorem cos_aa : cos aa = 11 / 14 := cos_arccos (by norm_num) (by norm_num)

theorem sin_aa : sin aa = 5 * √3 / 14 := by
  rw [aa, sin_arccos]
  have h : (5 * √3 / 14) ^ 2 = 75 / 196 := by rw [div_pow, mul_pow, sqrt3_sq]; norm_num
  rw [show (1 : ℝ) - (11 / 14) ^ 2 = (5 * √3 / 14) ^ 2 by rw [h]; norm_num]
  exact sqrt_sq (by positivity)

theorem aa_gt : (66694634 : ℝ) / 100000000 < aa := by
  apply lt_arccos_of_lt_cos (by norm_num) (by linarith [pi_gt']) (by norm_num)
  refine lt_of_lt_of_le ?_ (cos_ge_of_taylor _ 10 (by norm_num) (by norm_num))
  norm_num [cosT, Finset.sum_range_succ, Nat.factorial]

theorem aa_lt : aa < (66694635 : ℝ) / 100000000 := by
  apply arccos_lt_of_cos_lt (by norm_num) (by linarith [pi_gt']) (by norm_num)
  refine lt_of_le_of_lt (cos_le_of_taylor _ 10 (by norm_num) (by norm_num)) ?_
  norm_num [cosT, Finset.sum_range_succ, Nat.factorial]

theorem aa_pos : 0 < aa := by have := aa_gt; linarith

/-! ### `c` -/

theorem cos_cc : cos cc = RR / 2 :=
  cos_arccos (by linarith [RR_pos]) (by linarith [RR_lt_two])

theorem sin_cc_sq : sin cc ^ 2 = 5 / 12 := by
  rw [sin_sq, cos_cc, div_pow, RR_sq]; norm_num

theorem cc_gt : (7016741 : ℝ) / 10000000 < cc := by
  apply lt_arccos_of_lt_cos (by norm_num) (by linarith [pi_gt']) (by linarith [RR_pos])
  have h := cos_ge_of_taylor ((7016741 : ℝ) / 10000000) 10 (by norm_num) (by norm_num)
  have hR := RR_lt
  have : RR / 2 < cosT 10 ((7016741 : ℝ) / 10000000) -
      ((7016741 : ℝ) / 10000000) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2 := by
    refine lt_of_lt_of_le (by linarith : RR / 2 < (15275252317 : ℝ) / 10000000000 / 2) ?_
    norm_num [cosT, Finset.sum_range_succ, Nat.factorial]
  linarith

theorem cc_lt : cc < (7016742 : ℝ) / 10000000 := by
  apply arccos_lt_of_cos_lt (by norm_num) (by linarith [pi_gt']) (by linarith [RR_lt_two])
  have h := cos_le_of_taylor ((7016742 : ℝ) / 10000000) 10 (by norm_num) (by norm_num)
  have hR := RR_gt
  have : cosT 10 ((7016742 : ℝ) / 10000000) +
      ((7016742 : ℝ) / 10000000) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2 < RR / 2 := by
    refine lt_of_le_of_lt ?_ (by linarith : (15275252316 : ℝ) / 10000000000 / 2 < RR / 2)
    norm_num [cosT, Finset.sum_range_succ, Nat.factorial]
  linarith

theorem sin_cc_pos : 0 < sin cc := by
  have := cc_gt; have := cc_lt; have := pi_gt'
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-! ### `U`, `M`, `N`, `λ` -/

theorem UU_pos : 0 < UU := by
  have := aa_lt; have := pi_gt'; rw [UU]; linarith

theorem UU_gt : (9355605 : ℝ) / 100000000 < UU := by
  have := aa_lt; have := pi_gt'; rw [UU]; linarith

theorem UU_lt : UU < (9355609 : ℝ) / 100000000 := by
  have := aa_gt; have := pi_lt'; rw [UU]; linarith

theorem MM_eq : MM * UU = π / 3 - aa := by
  rw [MM, div_mul_cancel₀ _ UU_pos.ne', gam]; ring

theorem NN_eq : NN * UU = gam - cc := by
  rw [NN, div_mul_cancel₀ _ UU_pos.ne']

theorem lam_eq : lam * UU = π / 6 + aa / 2 - cc := by
  rw [lam, sub_mul, NN_eq, MM_eq, gam]; ring

theorem UU_def : UU = 2 * π / 3 - 3 * aa := rfl

theorem MM_gt : 4 < MM := by
  have h := MM_eq
  have := aa_gt; have := pi_lt'; have := UU_def
  by_contra hc; push Not at hc
  have : MM * UU ≤ 4 * UU := mul_le_mul_of_nonneg_right hc UU_pos.le
  linarith

theorem MM_lt : MM < 4.1 := by
  have h := MM_eq
  have := aa_lt; have := pi_gt'; have := UU_def
  by_contra hc; push Not at hc
  have : 4.1 * UU ≤ MM * UU := mul_le_mul_of_nonneg_right hc UU_pos.le
  norm_num at this; linarith

theorem lam_gt : 1.66 < lam := by
  have h := lam_eq
  have := aa_gt; have := cc_lt; have := pi_gt'; have := pi_lt'; have := UU_def
  by_contra hc; push Not at hc
  have : lam * UU ≤ 1.66 * UU := mul_le_mul_of_nonneg_right hc UU_pos.le
  norm_num at this; linarith

theorem NN_gt_MM : MM < NN := by
  have := lam_gt; rw [lam] at this; linarith

/-- `2 (c - a) / U > 0.741`, i.e. `g (N) > 0.741`. -/
theorem gN_gt : 0.741 * UU < 2 * (cc - aa) := by
  have := aa_lt; have := aa_gt; have := cc_gt; have := pi_lt'
  rw [UU]; norm_num; linarith

/-! ### Exact trigonometric values -/

theorem sin_half_aa : sin (aa / 2) = 1 / (2 * RR) := by
  have h0 : 0 < aa / 2 := by have := aa_pos; linarith
  have h1 : aa / 2 < π := by have := aa_lt; have := pi_gt'; linarith
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have hsq : sin (aa / 2) ^ 2 = (1 / (2 * RR)) ^ 2 := by
    rw [sin_sq_eq_half_sub, show 2 * (aa / 2) = aa by ring, cos_aa, div_pow, mul_pow, RR_sq]
    norm_num
  have hpos : 0 < 1 / (2 * RR) := by have := RR_pos; positivity
  nlinarith [sq_nonneg (sin (aa / 2) - 1 / (2 * RR)), sq_nonneg (sin (aa / 2) + 1 / (2 * RR))]

theorem cos_half_aa : cos (aa / 2) = 5 / (2 * √3 * RR) := by
  have h0 : -(π / 2) < aa / 2 := by have := aa_pos; have := pi_gt'; linarith
  have h1 : aa / 2 < π / 2 := by have := aa_lt; have := pi_gt'; linarith
  have hc := cos_pos_of_mem_Ioo ⟨h0, h1⟩
  have hsq : cos (aa / 2) ^ 2 = (5 / (2 * √3 * RR)) ^ 2 := by
    rw [cos_sq, show 2 * (aa / 2) = aa by ring, cos_aa, div_pow, mul_pow, mul_pow, sqrt3_sq,
      RR_sq]
    norm_num
  have hpos : 0 < 5 / (2 * √3 * RR) := by have := RR_pos; have := sqrt3_pos; positivity
  nlinarith [sq_nonneg (cos (aa / 2) - 5 / (2 * √3 * RR)),
    sq_nonneg (cos (aa / 2) + 5 / (2 * √3 * RR))]

theorem cos_gam : cos gam = 1 / (2 * RR) := by
  rw [gam, cos_pi_div_two_sub, sin_half_aa]

theorem sin_gam : sin gam = 5 / (2 * √3 * RR) := by
  rw [gam, sin_pi_div_two_sub, cos_half_aa]

theorem sin_bb : sin bb = 1 / RR := by
  rw [bb, sin_sub, sin_pi_div_three, cos_pi_div_three, cos_half_aa, sin_half_aa]
  have := RR_pos; have := sqrt3_pos
  field_simp
  norm_num

theorem cos_bb : cos bb = 2 / (√3 * RR) := by
  rw [bb, cos_sub, sin_pi_div_three, cos_pi_div_three, cos_half_aa, sin_half_aa]
  have := RR_pos; have := sqrt3_pos
  field_simp
  rw [sqrt3_sq]; ring

/-- `a + 2b = 2π/3`, i.e. `U = 2 (b - a)`. -/
theorem UU_eq_two_mul : UU = 2 * (bb - aa) := by rw [UU, bb]; ring

theorem bb_pos : 0 < bb := by have := aa_lt; have := pi_gt'; rw [bb]; linarith

theorem bb_lt_pi_div_two : bb < π / 2 := by have := aa_pos; have := pi_pos; rw [bb]; linarith

theorem bb_eq_arcsin : bb = arcsin (1 / RR) := by
  rw [← sin_bb, arcsin_sin (by linarith [bb_pos, pi_pos]) bb_lt_pi_div_two.le]

end GraphPuzzles.ComplexFlow
