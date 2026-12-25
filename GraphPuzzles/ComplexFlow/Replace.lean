module

public import GraphPuzzles.ComplexFlow.ModelNum

@[expose] public section

/-!
# §4: outer sides and Lemma 4.1 (replace)

An outer side of an arc is a triangle `O Y X` with `|OY| = y`, `|OX| = x`, `|XY| = ℓ` in
`[1, R]`, whose angle `t = ∠YOX` is one of the nine polygon angles, hence `t ≤ 2π - 8a`.
Its angle at `Y` is `α = ∠OYX`.  In terms of `tri`, `t = tri y x ℓ` and `α = tri y ℓ x`.
-/

namespace GraphPuzzles.ComplexFlow

open Real Set

/-- An outer side. -/
structure Outer (y x ℓ : ℝ) : Prop where
  hy : InR y
  hx : InR x
  hl : InR ℓ
  ht : tri y x ℓ ≤ 2 * π - 8 * aa

namespace Outer

variable {y x ℓ : ℝ} (S : Outer y x ℓ)
include S

theorem t_ge : aa ≤ tri y x ℓ := aa_le_tri S.hy S.hx S.hl
theorem al_ge : aa ≤ tri y ℓ x := aa_le_tri S.hy S.hl S.hx
theorem al_le : tri y ℓ x ≤ bet := tri_le_bet S.hy S.hl S.hx

theorem t_lt : tri y x ℓ < π / 2 := by
  have := S.ht; have := aa_gt; have := pi_lt'; linarith

theorem t_pos : 0 < tri y x ℓ := by have := S.t_ge; have := aa_pos; linarith
theorem al_pos : 0 < tri y ℓ x := by have := S.al_ge; have := aa_pos; linarith
theorem al_lt_pi : tri y ℓ x < π := lt_of_le_of_lt S.al_le bet_lt_pi

theorem sin_t_pos : 0 < sin (tri y x ℓ) :=
  sin_pos_of_pos_of_lt_pi S.t_pos (by linarith [S.t_lt, pi_pos])

theorem sin_al_pos : 0 < sin (tri y ℓ x) := sin_pos_of_pos_of_lt_pi S.al_pos S.al_lt_pi

/-- Projection on `OY`: `ℓ cos α = y - x cos t`. -/
theorem proj : ℓ * cos (tri y ℓ x) = y - x * cos (tri y x ℓ) := by
  rw [cos_tri S.hy S.hl S.hx, cos_tri S.hy S.hx S.hl, cosRule, cosRule]
  have := S.hy.pos; have := S.hx.pos; have := S.hl.pos
  field_simp
  ring

omit S in
theorem sin_tri_eq {a b c : ℝ} :
    sin (tri a b c) = √(1 - cosRule a b c ^ 2) := by rw [tri, sin_arccos]

/-- Perpendicular to `OY`: `ℓ sin α = x sin t`. -/
theorem perp : ℓ * sin (tri y ℓ x) = x * sin (tri y x ℓ) := by
  have h1 := S.sin_al_pos
  have h2 := S.sin_t_pos
  have hl := S.hl.pos
  have hx := S.hx.pos
  have hy := S.hy.pos
  have hsq : (ℓ * sin (tri y ℓ x)) ^ 2 = (x * sin (tri y x ℓ)) ^ 2 := by
    rw [mul_pow, mul_pow, sin_sq, sin_sq, cos_tri S.hy S.hl S.hx, cos_tri S.hy S.hx S.hl,
      cosRule, cosRule]
    field_simp
    ring
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- The sine rule: `x sin (α + t) = y sin α`. -/
theorem sine : x * sin (tri y ℓ x + tri y x ℓ) = y * sin (tri y ℓ x) := by
  rw [sin_add]
  linear_combination (sin (tri y ℓ x)) * S.proj - (cos (tri y ℓ x)) * S.perp

theorem sin_add_pos : 0 < sin (tri y ℓ x + tri y x ℓ) := by
  have h := S.sine
  have : 0 < y * sin (tri y ℓ x) := mul_pos S.hy.pos S.sin_al_pos
  rw [← h] at this
  exact (pos_iff_pos_of_mul_pos this).1 S.hx.pos

/-- `sin α ≤ x sin t`. -/
theorem lower : sin (tri y ℓ x) ≤ x * sin (tri y x ℓ) := by
  rw [← S.perp]
  have := S.sin_al_pos
  nlinarith [S.hl.1]

/-- `x sin (α + t) ≤ R sin α`. -/
theorem upper : x * sin (tri y ℓ x + tri y x ℓ) ≤ RR * sin (tri y ℓ x) := by
  rw [S.sine]
  have := S.sin_al_pos
  nlinarith [S.hy.2]

/-- Every outer side has `α ≥ c`, i.e. deficit at most `N`. -/
theorem cc_le_al : cc ≤ tri y ℓ x := by
  have hproj := S.proj
  have hsa := S.sin_add_pos
  have hup := S.upper
  have hst0 := S.sin_t_pos
  have hal0 := S.al_pos
  have ht0 := S.t_pos
  have htl := S.t_lt
  have htt := S.ht
  have hyR := S.hy.2
  have hl1 := S.hl.1
  have hx1 := S.hx.1
  set α := tri y ℓ x with hα
  set t := tri y x ℓ with ht
  by_contra hc; push Not at hc
  have hc1 := cc_gt; have hc2 := cc_lt; have ha1 := aa_gt; have ha2 := aa_lt
  have hp1 := pi_gt'; have hp2 := pi_lt'
  have hR := RR_pos
  have hcos : RR / 2 < cos α := by
    rw [← cos_cc]; exact cos_lt_cos_of_nonneg_of_le_pi hal0.le (by linarith) hc
  have hcosp : 0 < cos α := by linarith
  -- `cos t < R/2`, so `t > c`
  have hxt : x * cos t < RR / 2 := by
    have : cos α ≤ ℓ * cos α := by nlinarith
    linarith
  have hct : cos t < RR / 2 := by
    rcases le_or_gt (cos t) 0 with h | h
    · linarith
    · nlinarith
  have htc : cc < t := by
    by_contra h; push Not at h
    have := cos_le_cos_of_nonneg_of_le_pi ht0.le (by linarith) h
    rw [cos_cc] at this; linarith
  -- `sin c sin (α + t) > sin α sin (c + t)`
  have hid : sin cc * sin (α + t) - sin α * sin (cc + t) = sin t * sin (cc - α) := by
    rw [sin_add, sin_add, sin_sub]; ring
  have hs1 : 0 < sin t * sin (cc - α) :=
    mul_pos hst0 (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  -- `sin (c + t) > sin 2c = R sin c`
  have hs2 : RR * sin cc < sin (cc + t) := by
    have e1 : sin (2 * cc) = RR * sin cc := by rw [sin_two_mul, cos_cc]; ring
    have e2 : sin (cc + t) - sin (2 * cc) =
        2 * sin ((cc + t - 2 * cc) / 2) * cos ((cc + t + 2 * cc) / 2) := sin_sub_sin _ _
    have p1 : 0 < sin ((cc + t - 2 * cc) / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have p2 : 0 < cos ((cc + t + 2 * cc) / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have := mul_pos (mul_pos two_pos p1) p2
    linarith
  have hsc := sin_cc_pos
  have hsct : 0 < sin (cc + t) := lt_trans (mul_pos hR hsc) hs2
  -- `x sin (α+t) sin (c+t) ≤ R sin α sin (c+t) < R sin c sin (α+t) < sin (c+t) sin (α+t)`
  have k1 : x * sin (α + t) * sin (cc + t) ≤ RR * sin α * sin (cc + t) :=
    mul_le_mul_of_nonneg_right hup hsct.le
  have k2 : RR * (sin α * sin (cc + t)) < RR * (sin cc * sin (α + t)) :=
    mul_lt_mul_of_pos_left (by linarith) hR
  have k3 : RR * sin cc * sin (α + t) < sin (cc + t) * sin (α + t) :=
    mul_lt_mul_of_pos_right hs2 hsa
  have : x * (sin (α + t) * sin (cc + t)) < 1 * (sin (α + t) * sin (cc + t)) := by
    nlinarith
  have := lt_of_mul_lt_mul_right this (mul_pos hsa hsct).le
  linarith

omit S in
theorem al_le_gam_of {p : ℝ} (hp : 0 ≤ p) (h : p = (gam - tri y ℓ x) / UU) : tri y ℓ x ≤ gam := by
  have := UU_pos
  rw [h, le_div_iff₀ this] at hp
  linarith

/-! ### `t ≥ T` and the logarithmic bounds -/

/-- `sin (α + t) ≤ R sin t`, the order of the two sine-rule bounds. -/
theorem sin_order : sin (tri y ℓ x + tri y x ℓ) ≤ RR * sin (tri y x ℓ) := by
  have h1 := S.lower
  have h2 := S.upper
  have hs := S.sin_al_pos
  have hst := S.sin_t_pos
  have hsa := S.sin_add_pos
  have : sin (tri y ℓ x) * sin (tri y ℓ x + tri y x ℓ) ≤
      sin (tri y ℓ x) * (RR * sin (tri y x ℓ)) := by nlinarith
  exact le_of_mul_le_mul_left this hs

theorem mT_le_t : mT (tri y ℓ x) ≤ tri y x ℓ :=
  mT_le_of S.al_pos S.al_lt_pi S.t_pos (by linarith [S.t_lt, pi_pos]) S.sin_order

end Outer

/-- `log sin s - (4/3) s` is antitone on `[a, π/2]`. -/
theorem log_sin_sub_anti : AntitoneOn (fun s => log (sin s) - 4 / 3 * s) (Icc aa (π / 2)) := by
  have hsin : ∀ s ∈ Icc aa (π / 2), 0 < sin s := fun s hs =>
    sin_pos_of_pos_of_lt_pi (by linarith [aa_pos, hs.1]) (by linarith [hs.2, pi_pos])
  have hd : ∀ s ∈ Icc aa (π / 2), HasDerivAt (fun s => log (sin s) - 4 / 3 * s)
      (cos s / sin s - 4 / 3) s := by
    intro s hs
    have := ((hasDerivAt_sin s).log (hsin s hs).ne').sub ((hasDerivAt_id s).const_mul (4 / 3))
    exact this.congr_deriv (by ring)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun s hs => (hd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    rw [(hd s ⟨hs.1.le, hs.2.le⟩).deriv]
    have h1 := hsin s ⟨hs.1.le, hs.2.le⟩
    -- `cos s sin a ≤ cos a sin s`
    have h2 : cos s * sin aa ≤ cos aa * sin s := by
      have := sin_nonneg_of_nonneg_of_le_pi (x := s - aa) (by linarith [hs.1])
        (by linarith [hs.2, aa_pos, pi_pos])
      rw [sin_sub] at this; linarith
    rw [cos_aa, sin_aa] at h2
    have h3 := sqrt3_gt
    have : cos s / sin s ≤ 4 / 3 := by
      rw [div_le_iff₀ h1]
      nlinarith
    linarith

/-- `log sin (α + s) + (3/4) s` is monotone on `[0, 2π - 8a]` when `0 < α ≤ γ`. -/
theorem log_sin_add_mono {α : ℝ} (h0 : 0 < α) (h1 : α ≤ gam) :
    MonotoneOn (fun s => log (sin (α + s)) + 3 / 4 * s) (Icc 0 (2 * π - 8 * aa)) := by
  have hb : ∀ s ∈ Icc 0 (2 * π - 8 * aa), 0 < α + s ∧ α + s ≤ 5 * π / 2 - 17 * aa / 2 := by
    intro s hs; rw [gam] at h1; constructor <;> linarith [hs.1, hs.2]
  have hsin : ∀ s ∈ Icc 0 (2 * π - 8 * aa), 0 < sin (α + s) := by
    intro s hs
    have hb' := hb s hs
    have := aa_gt; have := pi_lt'
    exact sin_pos_of_pos_of_lt_pi hb'.1 (by linarith [hb'.2])
  have hd : ∀ s ∈ Icc 0 (2 * π - 8 * aa), HasDerivAt (fun s => log (sin (α + s)) + 3 / 4 * s)
      (cos (α + s) / sin (α + s) + 3 / 4) s := by
    intro s hs
    have h := (((hasDerivAt_id s).const_add α).sin.log (hsin s hs).ne').add
      ((hasDerivAt_id s).const_mul (3 / 4))
    exact h.congr_deriv (by simp only [id]; ring)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun s hs => (hd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    have hs' : s ∈ Icc 0 (2 * π - 8 * aa) := ⟨hs.1.le, hs.2.le⟩
    rw [(hd s hs').deriv]
    have h1 := hsin s hs'
    have h2 := four_cos_add_three_sin_pos (hb s hs').1 (hb s hs').2
    have : -(3 / 4) ≤ cos (α + s) / sin (α + s) := by
      rw [le_div_iff₀ h1]; linarith
    linarith

namespace Outer

variable {y x ℓ : ℝ} (S : Outer y x ℓ)
include S

/-- **Lemma 4.1 (replace).**  For an outer side with deficit `p ≥ 0` (that is, `α ≤ γ`) and
`1 ≤ z ≤ R`: `t + W(x, z) ≥ T + W(r, z)`; equality forces `t = T`, `x = r`, `ℓ = 1`, `y = R`. -/
theorem replace (hp : tri y ℓ x ≤ gam) {z : ℝ} (hz : InR z) :
    mT (tri y ℓ x) + WW (mr (tri y ℓ x)) z ≤ tri y x ℓ + WW x z ∧
    (mT (tri y ℓ x) + WW (mr (tri y ℓ x)) z = tri y x ℓ + WW x z →
      tri y x ℓ = mT (tri y ℓ x) ∧ x = mr (tri y ℓ x) ∧ ℓ = 1 ∧ y = RR) := by
  have hαc := S.cc_le_al
  have hsa := S.sin_al_pos
  have hst := S.sin_t_pos
  have hT0 := mT_pos S.al_pos S.al_lt_pi
  have hTt : mT (tri y ℓ x) ≤ tri y x ℓ := S.mT_le_t
  have hlow := S.lower
  have hup := S.upper
  have hperp := S.perp
  have hsine := S.sine
  have hal0 := S.al_pos
  have halpi := S.al_lt_pi
  have hta := S.t_ge
  have htl := S.t_lt
  have ht0 := S.t_pos
  have htt := S.ht
  have hsat := S.sin_add_pos
  have hx := S.hx
  set α := tri y ℓ x with hα
  set t := tri y x ℓ with ht
  set T := mT α with hT
  set r := mr α with hr
  have hrR : InR r := mr_InR hαc hp
  have hsT : 0 < sin T := sin_pos_of_pos_of_lt_pi hT0 (by linarith [mT_lt α, pi_pos])
  have hrs : r * sin T = sin α := mr_mul_sin_mT α
  have hsaT : sin (α + T) = RR * sin T := sin_add_mT α
  have hR := RR_pos
  have hx0 := hx.pos
  have hr0 := hrR.pos
  rcases eq_or_lt_of_le hTt with heq | hlt
  · -- `t = T`: the two bounds coincide
    rw [← heq] at hlow hup
    have hx1 : r ≤ x := by
      have : r * sin T ≤ x * sin T := by rw [hrs]; exact hlow
      exact le_of_mul_le_mul_right this hsT
    have hx2 : x ≤ r := by
      rw [hsaT, ← hrs] at hup
      have : x * sin T * RR ≤ r * sin T * RR := by nlinarith
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_right this hR) hsT
    have hxr : x = r := le_antisymm hx2 hx1
    refine ⟨by rw [← heq, hxr], fun _ => ⟨heq.symm, hxr, ?_, ?_⟩⟩
    · have h := hperp
      rw [← heq, hxr, hrs] at h
      have : (ℓ - 1) * sin α = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · linarith
    · have h := hsine
      rw [← heq, hxr, hsaT] at h
      have : (y - RR) * sin α = 0 := by linear_combination -h + RR * hrs
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · linarith
  · -- `t > T`: strict inequality
    have hstrict : T + WW r z < t + WW x z := by
      -- the logarithmic bounds
      have hTa : aa ≤ T := by rw [hT, mT_eq_WW hal0.le halpi.le]; exact aa_le_WW hrR InR_RR
      have hl1 : log (sin t) - 4 / 3 * t ≤ log (sin T) - 4 / 3 * T :=
        log_sin_sub_anti ⟨hTa, by linarith [mT_lt α]⟩ ⟨hta, htl.le⟩ hlt.le
      have hl2 : log (sin (α + T)) + 3 / 4 * T ≤ log (sin (α + t)) + 3 / 4 * t :=
        log_sin_add_mono hal0 hp ⟨hT0.le, by linarith⟩ ⟨ht0.le, htt⟩ hlt.le
      -- `log x - log r ≥ -(4/3)(t - T)`
      have hL1 : log r - log x ≤ 4 / 3 * (t - T) := by
        have e1 : log r = log (sin α) - log (sin T) := by
          rw [← log_div hsa.ne' hsT.ne', ← hrs]; field_simp
        have e2 : log (sin α) - log (sin t) ≤ log x := by
          rw [← log_div hsa.ne' hst.ne']
          apply log_le_log (div_pos hsa hst)
          rw [div_le_iff₀ hst]; exact hlow
        linarith
      -- `log x - log r ≤ (3/4)(t - T)`
      have hL2 : log x - log r ≤ 3 / 4 * (t - T) := by
        have e1 : log r = log RR + log (sin α) - log (sin (α + T)) := by
          rw [← log_mul hR.ne' hsa.ne', ← log_div (mul_pos hR hsa).ne' (by rw [hsaT]; positivity),
            hsaT, ← hrs]
          congr 1; field_simp
        have e2 : log x ≤ log RR + log (sin α) - log (sin (α + t)) := by
          rw [← log_mul hR.ne' hsa.ne', ← log_div (mul_pos hR hsa).ne' hsat.ne']
          apply log_le_log hx0
          rw [le_div_iff₀ hsat]; exact hup
        linarith
      rcases le_or_gt r x with hrx | hrx
      · have hm := (WW_add_log_strictMono hz).monotoneOn ⟨hrR.1, hrR.2⟩ ⟨hx.1, hx.2⟩ hrx
        rcases eq_or_lt_of_le hrx with h | h
        · rw [h]; linarith
        · have hm' := WW_add_log_strictMono hz ⟨hrR.1, hrR.2⟩ ⟨hx.1, hx.2⟩ h
          linarith
      · have hm := WW_sub_log_strictAnti hz ⟨hx.1, hx.2⟩ ⟨hrR.1, hrR.2⟩ hrx
        linarith
    exact ⟨hstrict.le, fun h => absurd h hstrict.ne⟩

/-- `eq:half` for `p ≥ 0`: `t + W(x, R) ≥ 2T`. -/
theorem half_nonneg (hp : tri y ℓ x ≤ gam) :
    2 * mT (tri y ℓ x) ≤ tri y x ℓ + WW x RR := by
  have h := (S.replace hp InR_RR).1
  rw [← mT_eq_WW S.al_pos.le S.al_lt_pi.le] at h
  linarith

end Outer

end GraphPuzzles.ComplexFlow
