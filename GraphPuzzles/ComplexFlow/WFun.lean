module

public import GraphPuzzles.ComplexFlow.Triangle

@[expose] public section

/-!
# §4: the function `W`

`W(x, z) = arccos ((x² + z² - 1)/(2xz))` is the least angle subtended at `O` by two points of
moduli `x, z ∈ [1, R]` at distance at least `1`.  We compute its partial derivative, prove the
bounds `-4/3 < x W_x < 1/5` used in Lemma 4.1 (replace), and prove `eq:cross`.
-/

namespace GraphPuzzles.ComplexFlow

open Real Set

/-- `W(x, z)`. -/
noncomputable def WW (x z : ℝ) : ℝ := tri x z 1

theorem WW_comm (x z : ℝ) : WW x z = WW z x := tri_comm x z 1

theorem cosRule_RR_RR : cosRule RR RR 1 = 11 / 14 := by
  rw [cosRule, RR_sq, show 2 * RR * RR = 2 * (RR * RR) by ring, RR_mul_self]; norm_num

theorem WW_RR : WW RR RR = aa := by rw [WW, tri, cosRule_RR_RR, aa]

theorem aa_le_WW {x z : ℝ} (hx : InR x) (hz : InR z) : aa ≤ WW x z := aa_le_tri hx hz InR_one

/-- A side of length at least `1` subtends at least `W`. -/
theorem WW_le_tri {x z ℓ : ℝ} (hx : 0 < x) (hz : 0 < z) (hℓ : 1 ≤ ℓ) : WW x z ≤ tri x z ℓ := by
  apply arccos_le_arccos
  unfold cosRule
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-! ### Cotangents -/

/-- `k(c) = c / √(1 - c²)`, the cotangent of `arccos c`. -/
noncomputable def kk (c : ℝ) : ℝ := c / √(1 - c ^ 2)

theorem kk_mono {c₁ c₂ : ℝ} (h1 : -1 < c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ < 1) : kk c₁ ≤ kk c₂ := by
  unfold kk
  have s1 : 0 < 1 - c₁ ^ 2 := by nlinarith
  have s2 : 0 < 1 - c₂ ^ 2 := by nlinarith
  have q1 := sqrt_pos.2 s1
  have q2 := sqrt_pos.2 s2
  rw [div_le_div_iff₀ q1 q2]
  rcases le_or_gt 0 c₁ with hc1 | hc1
  · -- both nonnegative: `√(1 - c₂²) ≤ √(1 - c₁²)`
    have : √(1 - c₂ ^ 2) ≤ √(1 - c₁ ^ 2) := sqrt_le_sqrt (by nlinarith)
    nlinarith
  rcases le_or_gt c₂ 0 with hc2 | hc2
  · -- both nonpositive: `√(1 - c₁²) ≤ √(1 - c₂²)`
    have : √(1 - c₁ ^ 2) ≤ √(1 - c₂ ^ 2) := sqrt_le_sqrt (by nlinarith)
    nlinarith
  · nlinarith [mul_pos q1 hc2, mul_pos q2 (neg_pos.2 hc1)]

theorem kk_lt_of {c : ℝ} (h1 : -1 < c) (h2 : c ≤ 11 / 14) : kk c < 4 / 3 := by
  unfold kk
  have s1 : 0 < 1 - c ^ 2 := by nlinarith
  have q1 := sqrt_pos.2 s1
  rw [div_lt_iff₀ q1]
  rcases le_or_gt c 0 with hc | hc
  · nlinarith
  · have hsq := sq_sqrt s1.le
    nlinarith [sq_nonneg (√(1 - c ^ 2) - 3 / 4 * c)]

theorem lt_kk_of {c : ℝ} (h1 : -1 / 6 ≤ c) (h2 : c < 1) : -1 / 5 < kk c := by
  unfold kk
  have s1 : 0 < 1 - c ^ 2 := by nlinarith
  have q1 := sqrt_pos.2 s1
  rw [lt_div_iff₀ q1]
  rcases le_or_gt 0 c with hc | hc
  · nlinarith
  · have hsq := sq_sqrt s1.le
    nlinarith [sq_nonneg (√(1 - c ^ 2) + 5 * c)]

/-! ### The partial derivative of `W` -/

/-- `∂C/∂x` for `C = cosRule x z 1`. -/
noncomputable def Cx (x z : ℝ) : ℝ := (x ^ 2 - z ^ 2 + 1) / (2 * x ^ 2 * z)

/-- `W_x(x, z)`. -/
noncomputable def wx (x z : ℝ) : ℝ := -(Cx x z) / √(1 - cosRule x z 1 ^ 2)

theorem hasDerivAt_C {x z : ℝ} (hx : x ≠ 0) (hz : z ≠ 0) :
    HasDerivAt (fun x => cosRule x z 1) (Cx x z) x := by
  have hn : HasDerivAt (fun y : ℝ => y ^ 2 + (z ^ 2 - 1 ^ 2)) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (z ^ 2 - 1 ^ 2)
  have hd : HasDerivAt (fun y : ℝ => 2 * y * z) (2 * z) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).mul_const z
  have h := hn.div hd (by positivity)
  have e : (fun x => cosRule x z 1) = fun y => (y ^ 2 + (z ^ 2 - 1 ^ 2)) / (2 * y * z) := by
    funext y; rw [cosRule]; ring_nf
  rw [e]
  refine h.congr_deriv ?_
  unfold Cx
  field_simp
  ring

theorem cosRule_sq_lt_one {x z : ℝ} (hx : InR x) (hz : InR z) : cosRule x z 1 ^ 2 < 1 := by
  have h1 := cosRule_ge hx hz InR_one
  have h2 := cosRule_le hx hz InR_one
  nlinarith

theorem hasDerivAt_WW {x z : ℝ} (hx : InR x) (hz : InR z) :
    HasDerivAt (fun x => WW x z) (wx x z) x := by
  have hC := hasDerivAt_C hx.pos.ne' hz.pos.ne'
  have h1 : cosRule x z 1 ≠ -1 := by have := cosRule_ge hx hz InR_one; intro h; linarith
  have h2 : cosRule x z 1 ≠ 1 := by have := cosRule_le hx hz InR_one; intro h; linarith
  have h := (hasDerivAt_arccos h1 h2).comp x hC
  refine h.congr_deriv ?_
  rw [wx]; ring

/-- `x W_x = -k(cos ζ)`, where `ζ` is the angle opposite `z` in the triangle with sides
`x, z, 1`. -/
theorem x_mul_wx {x z : ℝ} (hx : InR x) (hz : InR z) :
    x * wx x z = -kk (cosRule x 1 z) := by
  have hx0 := hx.pos
  have hz0 := hz.pos
  have hs : 1 - cosRule x z 1 ^ 2 = (1 - cosRule x 1 z ^ 2) / z ^ 2 := by
    unfold cosRule; field_simp; ring
  have hpos : 0 ≤ 1 - cosRule x 1 z ^ 2 := by
    have h1 := cosRule_ge hx InR_one hz
    have h2 := cosRule_le hx InR_one hz
    nlinarith
  rw [wx, kk, hs, sqrt_div' _ (by positivity), sqrt_sq hz0.le]
  have : 0 < √(1 - cosRule x 1 z ^ 2) := by
    apply sqrt_pos.2
    have h1 := cosRule_ge hx InR_one hz
    have h2 := cosRule_le hx InR_one hz
    nlinarith
  rw [Cx, cosRule]
  field_simp
  ring_nf

theorem x_mul_wx_bounds {x z : ℝ} (hx : InR x) (hz : InR z) :
    -4 / 3 < x * wx x z ∧ x * wx x z < 1 / 5 := by
  rw [x_mul_wx hx hz]
  have h1 := cosRule_ge hx InR_one hz
  have h2 := cosRule_le hx InR_one hz
  constructor
  · have := kk_lt_of (c := cosRule x 1 z) (by linarith) h2; linarith
  · have := lt_kk_of (c := cosRule x 1 z) h1 (by linarith); linarith

theorem abs_wx_lt {x z : ℝ} (hx : InR x) (hz : InR z) : |wx x z| < 4 / 3 := by
  have h := x_mul_wx_bounds hx hz
  have hx1 := hx.1
  rw [abs_lt]
  constructor
  · by_contra hc; push Not at hc
    nlinarith
  · by_contra hc; push Not at hc
    nlinarith

/-! ### Monotonicity of `W ± c log x` -/

theorem continuousOn_WW {z : ℝ} (hz : InR z) : ContinuousOn (fun x => WW x z) (Icc 1 RR) :=
  fun _ hx => (hasDerivAt_WW hx hz).continuousAt.continuousWithinAt

theorem WW_add_log_strictMono {z : ℝ} (hz : InR z) :
    StrictMonoOn (fun x => WW x z + 4 / 3 * log x) (Icc 1 RR) := by
  have hd : ∀ x ∈ Icc 1 RR, HasDerivAt (fun x => WW x z + 4 / 3 * log x)
      (wx x z + 4 / 3 * x⁻¹) x := fun x hx =>
    (hasDerivAt_WW hx hz).add ((hasDerivAt_log (InR.pos hx).ne').const_mul _)
  apply strictMonoOn_of_deriv_pos (convex_Icc 1 RR)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx' : InR x := ⟨hx.1.le, hx.2.le⟩
    rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hb := (x_mul_wx_bounds hx' hz).1
    have hx0 := hx'.pos
    have : 0 < x * (wx x z + 4 / 3 * x⁻¹) := by
      rw [mul_add, show x * (4 / 3 * x⁻¹) = 4 / 3 by field_simp]; linarith
    exact (pos_iff_pos_of_mul_pos this).1 hx0

theorem WW_sub_log_strictAnti {z : ℝ} (hz : InR z) :
    StrictAntiOn (fun x => WW x z - 1 / 5 * log x) (Icc 1 RR) := by
  have hd : ∀ x ∈ Icc 1 RR, HasDerivAt (fun x => WW x z - 1 / 5 * log x)
      (wx x z - 1 / 5 * x⁻¹) x := fun x hx =>
    (hasDerivAt_WW hx hz).sub ((hasDerivAt_log (InR.pos hx).ne').const_mul _)
  apply strictAntiOn_of_deriv_neg (convex_Icc 1 RR)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx' : InR x := ⟨hx.1.le, hx.2.le⟩
    rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hb := (x_mul_wx_bounds hx' hz).2
    have hx0 := hx'.pos
    have : x * (wx x z - 1 / 5 * x⁻¹) < 0 := by
      rw [mul_sub, show x * (1 / 5 * x⁻¹) = 1 / 5 by field_simp]; linarith
    by_contra hc; push Not at hc
    nlinarith

/-! ### `eq:cross` -/

theorem hasDerivAt_WW_right {x z : ℝ} (hx : InR x) (hz : InR z) :
    HasDerivAt (fun z => WW x z) (wx z x) z := by
  have := hasDerivAt_WW hz hx
  have e : (fun z => WW x z) = fun z => WW z x := funext fun z => WW_comm x z
  rw [e]; exact this

/-- **`eq:cross`**: `W(x, z) ≥ W(x, R) + W(R, z) - a`. -/
theorem WW_cross {x z : ℝ} (hx : InR x) (hz : InR z) : WW x RR + WW RR z - aa ≤ WW x z := by
  have hd : ∀ z ∈ Icc 1 RR, HasDerivAt (fun z => WW x z - WW RR z) (wx z x - wx z RR) z :=
    fun z hz => (hasDerivAt_WW_right hx hz).sub (hasDerivAt_WW_right InR_RR hz)
  have hanti : AntitoneOn (fun z => WW x z - WW RR z) (Icc 1 RR) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 RR)
    · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun z hz => (hd z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      have hz' : InR z := ⟨hz.1.le, hz.2.le⟩
      rw [(hd z ⟨hz.1.le, hz.2.le⟩).deriv]
      have e1 := x_mul_wx hz' hx
      have e2 := x_mul_wx hz' InR_RR
      have hm : kk (cosRule z 1 RR) ≤ kk (cosRule z 1 x) := by
        apply kk_mono
        · have := cosRule_ge hz' InR_one InR_RR; linarith
        · unfold cosRule
          apply div_le_div_of_nonneg_right _ (by linarith [hz'.pos])
          nlinarith [hx.1, hx.2]
        · have := cosRule_le hz' InR_one hx; linarith
      have hz0 := hz'.pos
      have : z * (wx z x - wx z RR) ≤ 0 := by rw [mul_sub, e1, e2]; linarith
      by_contra hc; push Not at hc
      nlinarith
  have := hanti ⟨hz.1, hz.2⟩ ⟨one_lt_RR.le, le_rfl⟩ hz.2
  simp only at this
  rw [WW_RR] at this
  linarith

end GraphPuzzles.ComplexFlow
