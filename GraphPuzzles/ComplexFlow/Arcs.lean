module

public import GraphPuzzles.ComplexFlow.Polygon

@[expose] public section

/-!
# §3: arcs, excesses and deficits

For a polygon configuration we define the angle `H_i` subtended by arc `i` (`Y_i Z_i X_{i+1}
Y_{i+1}`), its excess `h_i = (H_i - 3a)/U`, and the deficits `A_i`, `B_i` of the two sides of chord
`i` (the side `Y_i X_i` and the side `Y_{i+1} Z_{i+1}`).  We prove `h_0 + h_1 + h_2 = 3` and
`eq:sum`: `A_i + B_i = M + 1 - h_i`.
-/

namespace GraphPuzzles.ComplexFlow

open Real

/-! ### Signs of arguments -/

theorem im_div_mul_norm_sq (q p : ℂ) : (q / p).im * ‖p‖ ^ 2 = cross p q := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cross]
  have : ‖p‖ ^ 2 = Complex.normSq p := (Complex.normSq_eq_norm_sq p).symm
  have hn : Complex.normSq p ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  rw [this, Complex.div_im, cross]
  field_simp

theorem arg_pos_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < Complex.arg z := by
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) (Ne.symm fun h0 => ?_)
  have := (Complex.arg_eq_zero_iff.1 h0).2
  linarith

theorem im_pos_of_arg {z : ℂ} (h0 : 0 < Complex.arg z) (h1 : Complex.arg z < π) : 0 < z.im := by
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.1 h0.le) (Ne.symm fun him => ?_)
  rcases lt_or_ge z.re 0 with hre | hre
  · rw [Complex.arg_eq_pi_iff.2 ⟨hre, him⟩] at h1; exact lt_irrefl _ h1
  · rw [Complex.arg_eq_zero_iff.2 ⟨hre, him⟩] at h0; exact lt_irrefl _ h0

/-- If the turn from `p` to `q` is in `(0, π)`, then `cross p q > 0`. -/
theorem cross_pos_of_arg {p q : ℂ} (hp : p ≠ 0) (h0 : 0 < Complex.arg (q / p))
    (h1 : Complex.arg (q / p) < π) : 0 < cross p q := by
  rw [← im_div_mul_norm_sq]
  have := im_pos_of_arg h0 h1
  have : 0 < ‖p‖ := norm_pos_iff.2 hp
  positivity

theorem arg_pos_of_cross {p q : ℂ} (hp : p ≠ 0) (h : 0 < cross p q) : 0 < Complex.arg (q / p) := by
  apply arg_pos_of_im_pos
  have h2 : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
  have := im_div_mul_norm_sq q p
  nlinarith

theorem arg_neg_of_cross {p q : ℂ} (hp : p ≠ 0) (h : cross p q < 0) : Complex.arg (q / p) < 0 := by
  apply Complex.arg_neg_iff.2
  have h2 : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
  have := im_div_mul_norm_sq q p
  nlinarith

theorem cross_sub_right (p q : ℂ) : cross p (p - q) = -cross p q := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

namespace PolyConf

variable {X Y Z : Fin 3 → ℂ} (P : PolyConf X Y Z)
include P

theorem X_ne (i : Fin 3) : X i ≠ 0 := (P.nX i).ne_zero_of_norm
theorem Y_ne (i : Fin 3) : Y i ≠ 0 := (P.nY i).ne_zero_of_norm
theorem Z_ne (i : Fin 3) : Z i ≠ 0 := (P.nZ i).ne_zero_of_norm

theorem bXY (i : Fin 3) : aa ≤ Complex.arg (Y i / X i) ∧ Complex.arg (Y i / X i) ≤ bet := by
  have := abs_arg_div_bounds (P.nX i) (P.nY i) (P.sXY i)
  rwa [abs_of_pos (P.pXY i)] at this

theorem bYZ (i : Fin 3) : aa ≤ Complex.arg (Z i / Y i) ∧ Complex.arg (Z i / Y i) ≤ bet := by
  have := abs_arg_div_bounds (P.nY i) (P.nZ i) (P.sYZ i)
  rwa [abs_of_pos (P.pYZ i)] at this

theorem bZX (i : Fin 3) :
    aa ≤ Complex.arg (X (i + 1) / Z i) ∧ Complex.arg (X (i + 1) / Z i) ≤ bet := by
  have := abs_arg_div_bounds (P.nZ i) (P.nX (i + 1)) (P.sZX i)
  rwa [abs_of_pos (P.pZX i)] at this

/-- The nine angles, written out. -/
theorem total_expand :
    Complex.arg (Y 0 / X 0) + Complex.arg (Z 0 / Y 0) + Complex.arg (X 1 / Z 0) +
    (Complex.arg (Y 1 / X 1) + Complex.arg (Z 1 / Y 1) + Complex.arg (X 2 / Z 1)) +
    (Complex.arg (Y 2 / X 2) + Complex.arg (Z 2 / Y 2) + Complex.arg (X 0 / Z 2)) = 2 * π := by
  have := P.total
  rw [Fin.sum_univ_three] at this
  simpa using this

/-- Each of the nine angles is at most `2π - 8a` (the others are at least `a`). -/
theorem upper (i : Fin 3) : Complex.arg (Y i / X i) ≤ 2 * π - 8 * aa ∧
    Complex.arg (Z i / Y i) ≤ 2 * π - 8 * aa ∧ Complex.arg (X (i + 1) / Z i) ≤ 2 * π - 8 * aa := by
  have t := P.total_expand
  have := P.bXY 0; have := P.bXY 1; have := P.bXY 2
  have := P.bYZ 0; have := P.bYZ 1; have := P.bYZ 2
  have := P.bZX 0; have := P.bZX 1; have := P.bZX 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd] at * <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The angle subtended at `O` by arc `i`, `H_i = ∠ Y_i O Y_{i+1}`. -/
noncomputable def H (X Y Z : Fin 3 → ℂ) (i : Fin 3) : ℝ :=
  Complex.arg (Z i / Y i) + Complex.arg (X (i + 1) / Z i) + Complex.arg (Y (i + 1) / X (i + 1))

omit P in
theorem H_expand (X Y Z : Fin 3 → ℂ) :
    H X Y Z 0 + H X Y Z 1 + H X Y Z 2 =
    Complex.arg (Y 0 / X 0) + Complex.arg (Z 0 / Y 0) + Complex.arg (X 1 / Z 0) +
    (Complex.arg (Y 1 / X 1) + Complex.arg (Z 1 / Y 1) + Complex.arg (X 2 / Z 1)) +
    (Complex.arg (Y 2 / X 2) + Complex.arg (Z 2 / Y 2) + Complex.arg (X 0 / Z 2)) := by
  simp only [H]
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (1 : Fin 3) + 1 = 2 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  rw [e1, e2, e3]
  ring

theorem H_sum : H X Y Z 0 + H X Y Z 1 + H X Y Z 2 = 2 * π := by
  rw [H_expand]; exact P.total_expand

theorem H_bounds (i : Fin 3) : 3 * aa ≤ H X Y Z i ∧ H X Y Z i ≤ 2 * π - 6 * aa := by
  have t := P.total_expand
  have := P.bXY 0; have := P.bXY 1; have := P.bXY 2
  have := P.bYZ 0; have := P.bYZ 1; have := P.bYZ 2
  have := P.bZX 0; have := P.bZX 1; have := P.bZX 2
  unfold H
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd] at * <;> constructor <;> linarith

/-- The excess `h_i`, with `H_i = 3a + U h_i`. -/
noncomputable def hh (X Y Z : Fin 3 → ℂ) (i : Fin 3) : ℝ := (H X Y Z i - 3 * aa) / UU

omit P in
theorem H_eq (i : Fin 3) : H X Y Z i = 3 * aa + UU * hh X Y Z i := by
  rw [hh, mul_div_cancel₀ _ UU_pos.ne']; ring

theorem hh_nonneg (i : Fin 3) : 0 ≤ hh X Y Z i :=
  div_nonneg (by linarith [(P.H_bounds i).1]) UU_pos.le

theorem hh_sum : hh X Y Z 0 + hh X Y Z 1 + hh X Y Z 2 = 3 := by
  have h := P.H_sum
  rw [H_eq 0, H_eq 1, H_eq 2] at h
  have e : UU = 2 * π / 3 - 3 * aa := rfl
  have hU : UU * (hh X Y Z 0 + hh X Y Z 1 + hh X Y Z 2) = UU * 3 := by
    linear_combination h - 3 * e
  exact mul_left_cancel₀ UU_pos.ne' hU

/-! ### `eq:sum` -/

/-- The angle `α` at `Y_i` of the side `Y_i X_i` of chord `i`. -/
noncomputable def alX (X Y : Fin 3 → ℂ) (i : Fin 3) : ℝ := |Complex.arg ((Y i - X i) / Y i)|

/-- The angle `α` at `Y_{i+1}` of the side `Y_{i+1} Z_{i+1}` of chord `i`. -/
noncomputable def alZ (Y Z : Fin 3 → ℂ) (i : Fin 3) : ℝ :=
  |Complex.arg ((Y (i + 1) - Z (i + 1)) / Y (i + 1))|

theorem alX_bounds (i : Fin 3) : aa ≤ alX X Y i ∧ alX X Y i ≤ bet := by
  apply abs_arg_div_bounds (P.nY i) (P.sXY i)
  rw [show Y i - X i - Y i = -X i by ring, norm_neg]; exact P.nX i

theorem alZ_bounds (i : Fin 3) : aa ≤ alZ Y Z i ∧ alZ Y Z i ≤ bet := by
  apply abs_arg_div_bounds (P.nY (i + 1))
  · rw [← norm_neg, neg_sub]; exact P.sYZ (i + 1)
  · rw [show Y (i + 1) - Z (i + 1) - Y (i + 1) = -Z (i + 1) by ring, norm_neg]
    exact P.nZ (i + 1)

/-- **`eq:sum`** (angle form): the two angles `α` of the sides of chord `i` add up to `H_i`. -/
theorem alpha_sum (i : Fin 3) : alX X Y i + alZ Y Z i = H X Y Z i := by
  set v := Y i - X i with hv
  have hv2 : Y (i + 1) - Z (i + 1) = v := (P.chord i).symm
  have hv0 : v ≠ 0 := (P.sXY i).ne_zero_of_norm
  have hYi := P.Y_ne i
  have hY1 := P.Y_ne (i + 1)
  -- signs
  have c1 : 0 < cross (Y i) v := by
    rw [hv, cross_sub_right, ← cross_anti]
    exact cross_pos_of_arg (P.X_ne i) (P.pXY i) (lt_of_le_of_lt (P.bXY i).2 bet_lt_pi)
  have c2 : cross (Y (i + 1)) v < 0 := by
    rw [← hv2, cross_sub_right]
    have := cross_pos_of_arg hY1 (P.pYZ (i + 1)) (lt_of_le_of_lt (P.bYZ (i + 1)).2 bet_lt_pi)
    linarith
  have a1 := arg_pos_of_cross hYi c1
  have a2 := arg_neg_of_cross hY1 c2
  have eX : alX X Y i = Complex.arg (v / Y i) := by rw [alX, abs_of_pos a1]
  have eZ : alZ Y Z i = -Complex.arg (v / Y (i + 1)) := by rw [alZ, hv2, abs_of_neg a2]
  -- equality modulo `2π`
  have hA : ((alX X Y i + alZ Y Z i : ℝ) : Real.Angle) = (H X Y Z i : ℝ) := by
    rw [eX, eZ, ← sub_eq_add_neg, Real.Angle.coe_sub,
      ← Complex.arg_div_coe_angle (div_ne_zero hv0 hYi) (div_ne_zero hv0 hY1), H,
      Real.Angle.coe_add, Real.Angle.coe_add,
      ← Complex.arg_mul_coe_angle (div_ne_zero (P.Z_ne i) hYi)
        (div_ne_zero (P.X_ne (i + 1)) (P.Z_ne i)),
      ← Complex.arg_mul_coe_angle (mul_ne_zero (div_ne_zero (P.Z_ne i) hYi)
        (div_ne_zero (P.X_ne (i + 1)) (P.Z_ne i))) (div_ne_zero hY1 (P.X_ne (i + 1)))]
    congr 2
    have := P.Z_ne i; have := P.X_ne (i + 1)
    field_simp
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
  have b1 := P.alX_bounds i
  have b2 := P.alZ_bounds i
  have b3 := P.H_bounds i
  have hb := bet_lt_pi
  have hp := pi_pos
  have ha := aa_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra hc; push Not at hc
    have : 2 * π * 1 ≤ 2 * π * k := by gcongr
    linarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra hc; push Not at hc
    have : 2 * π * k ≤ 2 * π * (-1) := by gcongr
    linarith
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk
  simp at hk
  linarith

/-- The deficit of the side `Y_i X_i`. -/
noncomputable def AX (X Y : Fin 3 → ℂ) (i : Fin 3) : ℝ := (gam - alX X Y i) / UU

/-- The deficit of the side `Y_{i+1} Z_{i+1}`. -/
noncomputable def BZ (Y Z : Fin 3 → ℂ) (i : Fin 3) : ℝ := (gam - alZ Y Z i) / UU

/-- **`eq:sum`**: `p_i + q_i = M + 1 - h_i`. -/
theorem deficit_sum (i : Fin 3) : AX X Y i + BZ Y Z i = MM + 1 - hh X Y Z i := by
  have h := P.alpha_sum i
  have hU := UU_pos
  have e1 : AX X Y i + BZ Y Z i = (2 * gam - (alX X Y i + alZ Y Z i)) / UU := by
    rw [AX, BZ]; ring
  have e2 : MM + 1 - hh X Y Z i = (MM * UU + UU - (H X Y Z i - 3 * aa)) / UU := by
    rw [hh]; field_simp
  rw [e1, e2, h, MM_eq]
  congr 1
  rw [gam, UU]; ring

end PolyConf

end GraphPuzzles.ComplexFlow
