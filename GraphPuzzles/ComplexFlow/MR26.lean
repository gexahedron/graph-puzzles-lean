module

public import GraphPuzzles.ComplexFlow.Triangle

@[expose] public section

/-!
# Lemma 2 of Mattiolo–Rajník, for `λ = R`

Let two triangles with all sides in `[1, R]` share a side of length `c`, let `φ` be an angle of
the first triangle at this side and `ψ` an angle of the second one at this side.  Then
`φ - ψ ≤ 3 arcsin (R/2) - π/2`.

We follow the proof of [MR26, Lemma 2].  For fixed `c`, the angle `φ` is largest when its other
adjacent side is `1` and the opposite side is `R`, and `ψ` is smallest when its other adjacent side
is `R` and the opposite side is `1` (both by the cosine rule).  The two extreme angles are the
angles at the side `c` of one triangle with sides `c, 1, R`.  The ellipse argument of [MR26] for
the maximisation over `c` is replaced by the exact formula
`cos (φ - ψ) = ((1 + R²) - (R² - 1)²/c²) / (2R)`, which increases with `c`; at `c = 1` it equals
`R/3 = cos (3 arcsin (R/2) - π/2)`.
-/

namespace GraphPuzzles.ComplexFlow

open Real

/-- `θ* = arccos (R/3)`; it equals `3 arcsin (R/2) - π/2` (`thetaStar_eq`). -/
noncomputable def thetaStar : ℝ := arccos (RR / 3)

theorem thetaStar_nonneg : 0 ≤ thetaStar := arccos_nonneg _

theorem thetaStar_le_pi : thetaStar ≤ π := arccos_le_pi _

theorem cos_thetaStar : cos thetaStar = RR / 3 :=
  cos_arccos (by linarith [RR_pos]) (by linarith [RR_lt_two])

/-- `θ* < π/3`, i.e. `3 arcsin (R/2) - 90° < 60°`. -/
theorem thetaStar_lt : thetaStar < π / 3 := by
  apply arccos_lt_of_cos_lt (by positivity) (by linarith [pi_pos]) (by linarith [RR_lt_two])
  rw [cos_pi_div_three]
  linarith [RR_gt]

theorem thetaStar_eq : thetaStar = 3 * arcsin (RR / 2) - π / 2 := by
  have h1 : -1 ≤ RR / 2 := by linarith [RR_pos]
  have h2 : RR / 2 ≤ 1 := by linarith [RR_lt_two]
  set s := arcsin (RR / 2) with hs
  have hss : sin s = RR / 2 := sin_arcsin h1 h2
  have hs6 : π / 6 ≤ s := by
    rw [hs, ← arcsin_sin (x := π / 6) (by linarith [pi_pos]) (by linarith [pi_pos])]
    apply arcsin_le_arcsin
    rw [sin_pi_div_six]; linarith [RR_gt]
  have hs2 : s ≤ π / 2 := arcsin_le_pi_div_two _
  rw [thetaStar]
  have hc : cos (3 * s - π / 2) = RR / 3 := by
    rw [cos_sub_pi_div_two, sin_three_mul, hss]
    have := RR_sq
    have e : RR ^ 3 = RR * (7 / 3) := by rw [pow_succ, this, mul_comm]
    nlinarith [e]
  rw [← hc, arccos_cos (by linarith) (by linarith)]

/-! ### The extreme angles for a fixed common side -/

/-- `cos φ ≥ (c² + 1 - R²)/(2c)`. -/
theorem cosRule_ge_phi {c x y : ℝ} (hc : InR c) (hx : InR x) (hy : InR y) :
    (c ^ 2 + 1 - RR ^ 2) / (2 * c) ≤ cosRule c x y := by
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  have hyR : y ^ 2 ≤ RR ^ 2 := pow_le_pow_left₀ (by linarith) hy2 2
  have hcR : c ^ 2 ≤ RR ^ 2 := pow_le_pow_left₀ (by linarith) hc2 2
  unfold cosRule
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (x - 1) * (x + RR ^ 2 - c ^ 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- `cos ψ ≤ (c² + R² - 1)/(2cR)`. -/
theorem cosRule_le_psi {c x y : ℝ} (hc : InR c) (hx : InR x) (hy : InR y) :
    cosRule c x y ≤ (c ^ 2 + RR ^ 2 - 1) / (2 * c * RR) := by
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  have hR0 := RR_pos
  have hcR : c ^ 2 ≤ RR ^ 2 := pow_le_pow_left₀ (by linarith) hc2 2
  have hR2 := RR_sq
  have hRg := RR_gt
  unfold cosRule
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (RR - x) * (RR * x + 1 - c ^ 2) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have h2 : 1 ≤ y ^ 2 := by nlinarith
  have h3 : 0 ≤ c * ((RR - x) * (RR * x + 1 - c ^ 2) + RR * (y ^ 2 - 1)) := by
    apply mul_nonneg hc0.le
    have : 0 ≤ RR * (y ^ 2 - 1) := mul_nonneg hR0.le (by linarith)
    linarith
  nlinarith [h3]

/-- The discriminant `16 Δ²` of a triangle with sides `c, 1, R`. -/
theorem disc_pos {c : ℝ} (hc : InR c) :
    0 < -c ^ 4 + 2 * c ^ 2 * (1 + RR ^ 2) - (RR ^ 2 - 1) ^ 2 := by
  obtain ⟨hc1, hc2⟩ := hc
  have hR2 := RR_sq
  have hcR : c ^ 2 ≤ 7 / 3 := by rw [← hR2]; exact pow_le_pow_left₀ (by linarith) hc2 2
  have hc1' : 1 ≤ c ^ 2 := by nlinarith
  rw [hR2]
  nlinarith

/-- **[MR26, Lemma 2]** for `λ = R`. -/
theorem mr26 {c x y x' y' : ℝ} (hc : InR c) (hx : InR x) (hy : InR y) (hx' : InR x')
    (hy' : InR y') : tri c x y - tri c x' y' ≤ thetaStar := by
  have hc0 : 0 < c := hc.pos
  have hR0 := RR_pos
  have hR2 := RR_sq
  set Cφ := (c ^ 2 + 1 - RR ^ 2) / (2 * c) with hCφ
  set Cψ := (c ^ 2 + RR ^ 2 - 1) / (2 * c * RR) with hCψ
  set D := -c ^ 4 + 2 * c ^ 2 * (1 + RR ^ 2) - (RR ^ 2 - 1) ^ 2 with hD
  have hDpos : 0 < D := disc_pos hc
  have e1 : 1 - Cφ ^ 2 = D / (2 * c) ^ 2 := by rw [hCφ, hD]; field_simp; ring
  have e2 : 1 - Cψ ^ 2 = D / (2 * c * RR) ^ 2 := by rw [hCψ, hD]; field_simp; ring
  have hφ1 : -1 ≤ Cφ := by
    have : 0 ≤ 1 - Cφ ^ 2 := by rw [e1]; positivity
    nlinarith
  have hφ2 : Cφ ≤ 1 := by
    have : 0 ≤ 1 - Cφ ^ 2 := by rw [e1]; positivity
    nlinarith
  have hψ1 : -1 ≤ Cψ := by
    have : 0 ≤ 1 - Cψ ^ 2 := by rw [e2]; positivity
    nlinarith
  have hψ2 : Cψ ≤ 1 := by
    have : 0 ≤ 1 - Cψ ^ 2 := by rw [e2]; positivity
    nlinarith
  set φm := arccos Cφ
  set ψm := arccos Cψ
  have hφ : tri c x y ≤ φm := arccos_le_arccos (cosRule_ge_phi hc hx hy)
  have hψ : ψm ≤ tri c x' y' := arccos_le_arccos (cosRule_le_psi hc hx' hy')
  -- the exact value of `cos (φm - ψm)`
  have hsφ : sin φm = √D / (2 * c) := by
    rw [sin_arccos, e1, sqrt_div hDpos.le, sqrt_sq (by positivity)]
  have hsψ : sin ψm = √D / (2 * c * RR) := by
    rw [sin_arccos, e2, sqrt_div hDpos.le, sqrt_sq (by positivity)]
  have hcos : cos (φm - ψm) = ((1 + RR ^ 2) - (RR ^ 2 - 1) ^ 2 / c ^ 2) / (2 * RR) := by
    rw [cos_sub, cos_arccos hφ1 hφ2, cos_arccos hψ1 hψ2, hsφ, hsψ]
    have : √D * √D = D := mul_self_sqrt hDpos.le
    rw [hCφ, hCψ]
    field_simp
    rw [show √D ^ 2 = D by rw [sq, this], hD]
    ring
  have hge : RR / 3 ≤ cos (φm - ψm) := by
    rw [hcos, le_div_iff₀ (by positivity)]
    have hc1 : 1 ≤ c ^ 2 := by nlinarith [hc.1]
    have : (RR ^ 2 - 1) ^ 2 / c ^ 2 ≤ (RR ^ 2 - 1) ^ 2 := div_le_self (by positivity) hc1
    rw [hR2] at this ⊢
    nlinarith
  -- conclude
  have key : φm - ψm ≤ thetaStar := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ thetaStar := thetaStar_nonneg
    have hle : φm - ψm ≤ π := by
      have := arccos_le_pi Cφ; have := arccos_nonneg Cψ; linarith
    have := cos_lt_cos_of_nonneg_of_le_pi h0 hle hcon
    rw [cos_thetaStar] at this
    linarith
  linarith

end GraphPuzzles.ComplexFlow
