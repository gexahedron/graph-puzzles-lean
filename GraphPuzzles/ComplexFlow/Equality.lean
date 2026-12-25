module

public import GraphPuzzles.ComplexFlow.ArcBound

@[expose] public section

/-!
# The cases of equality (§5)

If every arc of a polygon configuration has `h_i = 1` and the deficits are `(M, 0)` on every
arc, or `(0, M)` on every arc, then the polygon is determined up to a rotation: writing
`ω = e^{2πi/3}`, we get `Y_{i+1} = ω Y_i`, `|Y_i| = R`, and

* case 1: `X_i = Y_i (2 - 4ω)/7`, `Z_i = Y_i (8 + 5ω)/7`;
* case 2: `X_i = Y_i (3 - 5ω)/7`, `Z_i = Y_i (6 + 4ω)/7`.

In the paper's notation, `(2 - 4ω)/7 = √(4/3)/R · e^{-ib}` and `(8 + 5ω)/7 = e^{ia}`.
-/

namespace GraphPuzzles.ComplexFlow

open Real Set

/-- `ω = e^{2πi/3}`. -/
noncomputable def om : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem om_sq : om ^ 2 + om + 1 = 0 := by
  apply Complex.ext <;> simp [om, pow_two] <;> ring_nf
  simp
  norm_num

theorem om_cube : om ^ 3 = 1 := by linear_combination (om - 1) * om_sq

theorem om_ne : om ≠ 0 := by
  intro h; have := om_sq; rw [h] at this; norm_num at this

theorem norm_om : ‖om‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [om]
  rw [show -1 / 2 * (-1 / 2) + √3 / 2 * (√3 / 2) = (1 : ℝ) by
    rw [show √3 / 2 * (√3 / 2) = (√3 ^ 2) / 4 by ring, sqrt3_sq]; norm_num]
  simp

theorem om_eq_cexp : Complex.exp (((2 * π / 3 : ℝ) : ℂ) * Complex.I) = om := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have h2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [h1, h2]
  apply Complex.ext <;> simp [om]

/-- A complex number with given modulus and argument. -/
theorem eq_polar {w : ℂ} {ρ θ : ℝ} (h1 : ‖w‖ = ρ) (h2 : Complex.arg w = θ) :
    w = ρ * (Real.cos θ + Real.sin θ * Complex.I) := by
  conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I w]
  rw [h1, h2, Complex.ofReal_cos, Complex.ofReal_sin]

theorem sqrt_four_thirds : √(4 / 3 : ℝ) * √3 = 2 := by
  rw [← Real.sqrt_mul (by norm_num)]
  rw [show (4 / 3 : ℝ) * 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem mr_alM : mr alM = √(4 / 3) := by rw [mr, mD_alM]

/-- `cos a + i sin a = (8 + 5ω)/7`. -/
theorem polar_aa : ((Real.cos aa : ℂ) + Real.sin aa * Complex.I) = (8 + 5 * om) / 7 := by
  rw [cos_aa, sin_aa]
  apply Complex.ext <;> simp [om] <;> ring

/-- `1 / (cos a + i sin a) = (3 - 5ω)/7`. -/
theorem polar_aa_inv : ((Real.cos aa : ℂ) + Real.sin aa * Complex.I) * ((3 - 5 * om) / 7) = 1 := by
  rw [polar_aa]
  linear_combination (-25 / 49 : ℂ) * om_sq

/-- `√(4/3)/R · (cos b + i sin b) = (6 + 4ω)/7`. -/
theorem polar_bb :
    ((√(4 / 3) / RR : ℝ) : ℂ) * ((Real.cos bb : ℂ) + Real.sin bb * Complex.I) = (6 + 4 * om) / 7 := by
  rw [cos_bb, sin_bb]
  have hR := RR_pos
  have h3 := sqrt3_pos
  have hs : √(4 / 3 : ℝ) = 2 / √3 := by
    field_simp; linarith [sqrt_four_thirds]
  have e1 : √(4 / 3 : ℝ) / RR * (2 / (√3 * RR)) = 4 / 7 := by
    rw [hs]; field_simp
    nlinarith [sqrt3_sq, RR_sq]
  have e2 : √(4 / 3 : ℝ) / RR * (1 / RR) = √3 * (2 / 7) := by
    rw [hs]; field_simp
    nlinarith [sqrt3_sq, RR_sq]
  rw [show ((√(4 / 3) / RR : ℝ) : ℂ) * (((2 / (√3 * RR) : ℝ) : ℂ) + ((1 / RR : ℝ) : ℂ) *
      Complex.I) = ((√(4 / 3) / RR * (2 / (√3 * RR)) : ℝ) : ℂ) +
      ((√(4 / 3) / RR * (1 / RR) : ℝ) : ℂ) * Complex.I by push_cast; ring, e1, e2]
  apply Complex.ext <;> simp [om] <;> ring

/-- `R/√(4/3) · (cos b + i sin b) · (2 - 4ω)/7 = 1`. -/
theorem polar_bb_inv :
    ((RR / √(4 / 3) : ℝ) : ℂ) * ((Real.cos bb : ℂ) + Real.sin bb * Complex.I) *
      ((2 - 4 * om) / 7) = 1 := by
  have hs : (0 : ℝ) < √(4 / 3) := Real.sqrt_pos.2 (by norm_num)
  have hR := RR_pos
  have e : ((RR / √(4 / 3) : ℝ) : ℂ) = ((RR / √(4 / 3)) ^ 2 : ℝ) * ((√(4 / 3) / RR : ℝ) : ℂ) := by
    push_cast; field_simp
  have e2 : (RR / √(4 / 3)) ^ 2 = 7 / 4 := by
    rw [div_pow, RR_sq, Real.sq_sqrt (by norm_num)]; norm_num
  rw [e, mul_assoc (((RR / √(4 / 3)) ^ 2 : ℝ) : ℂ), polar_bb, e2]
  push_cast
  linear_combination (-4 / 7 : ℂ) * om_sq

namespace PolyConf

variable {X Y Z : Fin 3 → ℂ} (P : PolyConf X Y Z)
include P

omit P in
theorem H_of_hh {i : Fin 3} (h : hh X Y Z i = 1) : H X Y Z i = 2 * π / 3 := by
  have := UU_pos
  rw [hh, div_eq_one_iff_eq this.ne'] at h
  rw [UU_def] at h
  linarith

/-- Equality in `eq:single` on arc `i` (both deficits nonnegative). -/
theorem arc_eq (i : Fin 3) (hh1 : hh X Y Z i = 1) {d₁ d₂ : ℝ} (h₁ : BZ Y Z (i - 1) = d₁)
    (h₂ : AX X Y (i + 1) = d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hg : gg d₁ + gg d₂ = 1) :
    (Complex.arg (Z i / Y i) = mT (gam - UU * d₁) ∧ ‖Z i‖ = mr (gam - UU * d₁) ∧ ‖Y i‖ = RR) ∧
    (Complex.arg (Y (i + 1) / X (i + 1)) = mT (gam - UU * d₂) ∧
      ‖X (i + 1)‖ = mr (gam - UU * d₂) ∧ ‖Y (i + 1)‖ = RR) := by
  have hU := UU_pos
  have e₁ : tri ‖Y i‖ ‖Z i - Y i‖ ‖Z i‖ = gam - UU * d₁ := by
    rw [← P.al_first, ← h₁, BZ]; field_simp; ring
  have e₂ : tri ‖Y (i + 1)‖ ‖Y (i + 1) - X (i + 1)‖ ‖X (i + 1)‖ = gam - UU * d₂ := by
    rw [← P.al_last, ← h₂, AX]; field_simp; ring
  have hH := H_of_hh hh1
  rw [P.H_split] at hH
  have hq₁ : (gam - (gam - UU * d₁)) / UU = d₁ := by field_simp; ring
  have hq₂ : (gam - (gam - UU * d₂)) / UU = d₂ := by field_simp; ring
  have h := arc_single_eq (P.outer_first i) (P.outer_last i) (P.mid i)
    (by rw [e₁]; nlinarith) (by rw [e₂]; nlinarith)
    (by rw [e₁, e₂, hq₁, hq₂, hg, UU_def]; linarith)
  rw [e₁, e₂, ← P.t_first, ← P.t_last] at h
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.2⟩, ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩⟩

/-- `Y_{i+1} = ω Y_i` once `h_i = 1` and `|Y_{i+1}| = |Y_i|`. -/
theorem Y_succ (i : Fin 3) (hh1 : hh X Y Z i = 1) (hn : ‖Y (i + 1)‖ = ‖Y i‖) :
    Y (i + 1) = om * Y i := by
  have hH := H_of_hh hh1
  have hY := P.Y_ne i
  have hY1 := P.Y_ne (i + 1)
  have hX1 := P.X_ne (i + 1)
  have hZ := P.Z_ne i
  have hprod : Y (i + 1) / Y i = (Z i / Y i) * (X (i + 1) / Z i) * (Y (i + 1) / X (i + 1)) := by
    field_simp
  have hpol : ∀ w : ℂ, w = ‖w‖ * Complex.exp (Complex.arg w * Complex.I) :=
    fun w => (Complex.norm_mul_exp_arg_mul_I w).symm
  have key : Y (i + 1) / Y i = om := by
    rw [hprod, hpol (Z i / Y i), hpol (X (i + 1) / Z i), hpol (Y (i + 1) / X (i + 1))]
    have hn' : ‖Z i / Y i‖ * ‖X (i + 1) / Z i‖ * ‖Y (i + 1) / X (i + 1)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, ← hprod, norm_div, hn, div_self (norm_ne_zero_iff.2 hY)]
    have hexp : Complex.exp (Complex.arg (Z i / Y i) * Complex.I) *
        Complex.exp (Complex.arg (X (i + 1) / Z i) * Complex.I) *
        Complex.exp (Complex.arg (Y (i + 1) / X (i + 1)) * Complex.I) = om := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← om_eq_cexp, ← hH, H]
      push_cast; ring_nf
    calc _ = ((‖Z i / Y i‖ * ‖X (i + 1) / Z i‖ * ‖Y (i + 1) / X (i + 1)‖ : ℝ) : ℂ) *
          (Complex.exp (Complex.arg (Z i / Y i) * Complex.I) *
          Complex.exp (Complex.arg (X (i + 1) / Z i) * Complex.I) *
          Complex.exp (Complex.arg (Y (i + 1) / X (i + 1)) * Complex.I)) := by push_cast; ring
      _ = om := by rw [hn', hexp]; simp
  rw [← key]; field_simp

/-- The rigid conclusion in case 1. -/
theorem case_one (hh1 : ∀ i, hh X Y Z i = 1) (hc : ∀ i, AX X Y i = MM ∧ BZ Y Z i = 0) :
    ‖Y 0‖ = RR ∧ ∀ i, Y (i + 1) = om * Y i ∧ X i = Y i * ((2 - 4 * om) / 7) ∧
      Z i = Y i * ((8 + 5 * om) / 7) := by
  have hM := MM_gt
  have E : ∀ i : Fin 3, _ := fun i => P.arc_eq i (hh1 i) (hc (i - 1)).2 (hc (i + 1)).1 le_rfl
    (by linarith) (by rw [gg_zero, gg_MM]; ring)
  simp only [mul_zero, sub_zero, gam_sub_MM, mT_gam, mr_gam, mT_alM, mr_alM] at E
  have hYn : ∀ i, ‖Y i‖ = RR := fun i => (E i).1.2.2
  refine ⟨hYn 0, fun i => ⟨P.Y_succ i (hh1 i) (by rw [hYn, hYn]), ?_, ?_⟩⟩
  · -- `X_i`, from arc `i - 1`
    obtain ⟨-, hA, hXn, -⟩ := E (i - 1)
    rw [sub_add_cancel] at hA hXn
    have hw := eq_polar (show ‖Y i / X i‖ = RR / √(4 / 3) by rw [norm_div, hYn, hXn]) hA
    have hX := P.X_ne i
    have := polar_bb_inv
    rw [← hw] at this
    field_simp at this
    linear_combination (-1 / 7 : ℂ) * this
  · obtain ⟨⟨hA, hZn, -⟩, -⟩ := E i
    have hw := eq_polar (show ‖Z i / Y i‖ = 1 by rw [norm_div, hYn, hZn, div_self RR_pos.ne'])
      hA
    rw [Complex.ofReal_one, one_mul, polar_aa] at hw
    have hY := P.Y_ne i
    field_simp at hw
    linear_combination (1 / 7 : ℂ) * hw

/-- The rigid conclusion in case 2. -/
theorem case_two (hh1 : ∀ i, hh X Y Z i = 1) (hc : ∀ i, AX X Y i = 0 ∧ BZ Y Z i = MM) :
    ‖Y 0‖ = RR ∧ ∀ i, Y (i + 1) = om * Y i ∧ X i = Y i * ((3 - 5 * om) / 7) ∧
      Z i = Y i * ((6 + 4 * om) / 7) := by
  have hM := MM_gt
  have E : ∀ i : Fin 3, _ := fun i => P.arc_eq i (hh1 i) (hc (i - 1)).2 (hc (i + 1)).1
    (by linarith) le_rfl (by rw [gg_zero, gg_MM]; ring)
  simp only [mul_zero, sub_zero, gam_sub_MM, mT_gam, mr_gam, mT_alM, mr_alM] at E
  have hYn : ∀ i, ‖Y i‖ = RR := fun i => (E i).1.2.2
  refine ⟨hYn 0, fun i => ⟨P.Y_succ i (hh1 i) (by rw [hYn, hYn]), ?_, ?_⟩⟩
  · obtain ⟨-, hA, hXn, -⟩ := E (i - 1)
    rw [sub_add_cancel] at hA hXn
    have hw := eq_polar (show ‖Y i / X i‖ = 1 by rw [norm_div, hYn, hXn, div_self RR_pos.ne'])
      hA
    rw [Complex.ofReal_one, one_mul] at hw
    have hX := P.X_ne i
    have := polar_aa_inv
    rw [← hw] at this
    field_simp at this
    linear_combination (-1 / 7 : ℂ) * this
  · obtain ⟨⟨hA, hZn, -⟩, -⟩ := E i
    have hw := eq_polar (show ‖Z i / Y i‖ = √(4 / 3) / RR by rw [norm_div, hYn, hZn]) hA
    rw [polar_bb] at hw
    have hY := P.Y_ne i
    field_simp at hw
    linear_combination (1 / 7 : ℂ) * hw

end PolyConf

end GraphPuzzles.ComplexFlow
