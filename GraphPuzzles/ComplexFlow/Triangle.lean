module

public import GraphPuzzles.ComplexFlow.Constants

@[expose] public section

/-!
# Triangles with sides in `[1, R]` (display `eq:basic` of the paper)

`cosRule x z y = (x² + z² - y²)/(2xz)` is the cosine of the angle between the sides `x` and `z`
of a triangle whose third side is `y`, and `tri x z y = arccos (cosRule x z y)` is that angle.
For sides in `[1, R]` we prove `-1/6 ≤ cosRule ≤ 11/14`, hence `a ≤ tri ≤ β` with
`β = arccos (-1/6) < 5π/9` (the paper's `100°`).

For complex numbers `u, w ≠ 0`, `|arg (w/u)| = tri ‖u‖ ‖w‖ ‖w - u‖`.
-/

namespace GraphPuzzles.ComplexFlow

open Real

/-- The cosine rule: the cosine of the angle between sides `x` and `z` opposite to `y`. -/
noncomputable def cosRule (x z y : ℝ) : ℝ := (x ^ 2 + z ^ 2 - y ^ 2) / (2 * x * z)

/-- The angle between the sides `x` and `z` of a triangle with third side `y`. -/
noncomputable def tri (x z y : ℝ) : ℝ := arccos (cosRule x z y)

/-- `β = arccos (-1/6)`, the largest angle of a triangle with sides in `[1, R]`. -/
noncomputable def bet : ℝ := arccos (-1 / 6)

/-- A length in `[1, R]`. -/
def InR (x : ℝ) : Prop := 1 ≤ x ∧ x ≤ RR

theorem cosRule_comm (x z y : ℝ) : cosRule x z y = cosRule z x y := by
  unfold cosRule; ring_nf

theorem tri_comm (x z y : ℝ) : tri x z y = tri z x y := by rw [tri, tri, cosRule_comm]

/-- `x² + z² - 1 ≤ (11/7) x z` on `[1, R]²`. -/
theorem key_upper {x z : ℝ} (hx : InR x) (hz : InR z) :
    x ^ 2 + z ^ 2 - 1 ≤ 11 / 7 * x * z := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hz1, hz2⟩ := hz
  have hR := RR_sq
  have hRg := RR_gt
  have hRl := RR_lt
  -- `f (1, z) ≥ 0`
  have h1 : 0 ≤ 11 / 7 * z - z ^ 2 := by nlinarith
  -- `f (R, z) ≥ 0`
  have h2 : 0 ≤ 11 / 7 * RR * z - RR ^ 2 - z ^ 2 + 1 := by
    have e : 11 / 7 * RR * z - RR ^ 2 - z ^ 2 + 1 =
        (z - 1) * (RR - z) + (1 - 4 * RR / 7) * (RR - z) := by
      have : 4 * RR ^ 2 / 7 = 4 / 3 := by rw [hR]; norm_num
      linear_combination (-3 / 7 : ℝ) * hR
    rw [e]
    have : 0 ≤ 1 - 4 * RR / 7 := by linarith
    have : 0 ≤ RR - z := by linarith
    positivity
  have h3 : 0 ≤ (RR - 1) * (11 / 7 * x * z - x ^ 2 - z ^ 2 + 1) := by
    have e : (RR - 1) * (11 / 7 * x * z - x ^ 2 - z ^ 2 + 1) =
        (RR - x) * (11 / 7 * z - z ^ 2) + (x - 1) * (11 / 7 * RR * z - RR ^ 2 - z ^ 2 + 1) +
          (RR - 1) * ((x - 1) * (RR - x)) := by ring
    rw [e]
    have : 0 ≤ RR - x := by linarith
    have : 0 ≤ x - 1 := by linarith
    have : 0 ≤ RR - 1 := by linarith
    positivity
  have : 0 < RR - 1 := by linarith
  have := (mul_nonneg_iff_of_pos_left this).1 h3
  linarith

/-- Lower half of `eq:basic`. -/
theorem cosRule_ge {x z y : ℝ} (hx : InR x) (hz : InR z) (hy : InR y) :
    -1 / 6 ≤ cosRule x z y := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hy1, hy2⟩ := hy
  have hR := RR_sq
  have hy3 : y ^ 2 ≤ 7 / 3 := by rw [← hR]; exact pow_le_pow_left₀ (by linarith) hy2 2
  unfold cosRule
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Upper half of `eq:basic`. -/
theorem cosRule_le {x z y : ℝ} (hx : InR x) (hz : InR z) (hy : InR y) :
    cosRule x z y ≤ 11 / 14 := by
  have hk := key_upper hx hz
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hy1, hy2⟩ := hy
  unfold cosRule
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem cosRule_le_one {x z y : ℝ} (hx : InR x) (hz : InR z) (hy : InR y) :
    cosRule x z y ≤ 1 := by have := cosRule_le hx hz hy; linarith

theorem neg_one_le_cosRule {x z y : ℝ} (hx : InR x) (hz : InR z) (hy : InR y) :
    -1 ≤ cosRule x z y := by have := cosRule_ge hx hz hy; linarith

theorem cos_tri {x z y : ℝ} (hx : InR x) (hz : InR z) (hy : InR y) :
    cos (tri x z y) = cosRule x z y :=
  cos_arccos (neg_one_le_cosRule hx hz hy) (cosRule_le_one hx hz hy)

/-- Every angle of a triangle with sides in `[1, R]` is at least `a`. -/
theorem aa_le_tri {x z y : ℝ} (hx : InR x) (hz : InR z) (hy : InR y) : aa ≤ tri x z y :=
  arccos_le_arccos (cosRule_le hx hz hy)

/-- Every angle of a triangle with sides in `[1, R]` is at most `β`. -/
theorem tri_le_bet {x z y : ℝ} (hx : InR x) (hz : InR z) (hy : InR y) : tri x z y ≤ bet :=
  arccos_le_arccos (cosRule_ge hx hz hy)

/-! ### `β < 5π/9` (the paper's `100°`) -/

theorem sin_pi_div_18_gt : 1 / 6 < sin (π / 18) := by
  have hp := pi_gt'
  have hp2 := pi_lt'
  have h0 : 0 < π / 18 := by positivity
  have h3 : (π / 18) ^ 3 < (7 / 40) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) h0.le (by norm_num)
  linarith [Real.sin_gt_sub_cube h0]

theorem bet_lt : bet < 5 * π / 9 := by
  have hp := pi_gt'
  apply arccos_lt_of_cos_lt (by positivity) (by linarith) (by norm_num)
  have : cos (5 * π / 9) = - sin (π / 18) := by
    rw [show 5 * π / 9 = π / 18 + π / 2 by ring, cos_add_pi_div_two]
  rw [this]
  have := sin_pi_div_18_gt
  linarith

theorem bet_lt_pi : bet < π := by have := bet_lt; have := pi_pos; linarith

theorem bet_pos : 0 < bet := arccos_pos.2 (by norm_num)

theorem cos_bet : cos bet = -1 / 6 := cos_arccos (by norm_num) (by norm_num)

theorem pi_div_two_lt_bet : π / 2 < bet := by
  apply lt_arccos_of_lt_cos (by positivity) (by linarith [pi_pos]) (by norm_num)
  rw [cos_pi_div_two]; norm_num

theorem sin_bet_pos : 0 < sin bet := sin_pos_of_pos_of_lt_pi bet_pos bet_lt_pi

/-! ### The angle between two complex numbers -/

theorem re_div_mul_norm_sq (w u : ℂ) :
    (w / u).re * ‖u‖ ^ 2 = w.re * u.re + w.im * u.im := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have : ‖u‖ ^ 2 = Complex.normSq u := (Complex.normSq_eq_norm_sq u).symm
  rw [this, Complex.div_re]
  have hn : Complex.normSq u ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  field_simp

theorem norm_sub_sq (w u : ℂ) :
    ‖w - u‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * (w.re * u.re + w.im * u.im) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- `cos (arg (w/u))` by the cosine rule. -/
theorem cos_arg_div {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) :
    cos (Complex.arg (w / u)) = cosRule ‖u‖ ‖w‖ ‖w - u‖ := by
  have hwu : w / u ≠ 0 := div_ne_zero hw hu
  rw [Complex.cos_arg hwu, norm_div, cosRule, norm_sub_sq]
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := re_div_mul_norm_sq w u
  field_simp
  nlinarith [h]

/-- The unsigned angle from `u` to `w` is the triangle angle with sides `‖u‖, ‖w‖, ‖w - u‖`. -/
theorem abs_arg_div {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) :
    |Complex.arg (w / u)| = tri ‖u‖ ‖w‖ ‖w - u‖ := by
  rw [tri, ← cos_arg_div hu hw, ← Real.cos_abs, arccos_cos (abs_nonneg _)
    (Complex.abs_arg_le_pi _)]

/-- Basic bounds on the turn between two flow values with lengths in `[1, R]`. -/
theorem abs_arg_div_bounds {u w : ℂ} (hu : InR ‖u‖) (hw : InR ‖w‖) (hwu : InR ‖w - u‖) :
    aa ≤ |Complex.arg (w / u)| ∧ |Complex.arg (w / u)| ≤ bet := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith [hu.1]
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith [hw.1]
  rw [abs_arg_div hu0 hw0]
  exact ⟨aa_le_tri hu hw hwu, tri_le_bet hu hw hwu⟩

theorem InR.pos {x : ℝ} (h : InR x) : 0 < x := by linarith [h.1]

theorem InR.ne_zero_of_norm {u : ℂ} (h : InR ‖u‖) : u ≠ 0 := by
  intro hu; rw [hu, norm_zero] at h; linarith [h.1]

theorem InR_RR : InR RR := ⟨one_lt_RR.le, le_rfl⟩

theorem InR_one : InR 1 := ⟨le_rfl, one_lt_RR.le⟩

end GraphPuzzles.ComplexFlow
