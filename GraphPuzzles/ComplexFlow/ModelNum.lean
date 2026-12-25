module

public import GraphPuzzles.ComplexFlow.Model
public import GraphPuzzles.ComplexFlow.Numerics

@[expose] public section

/-!
# §4: the numerical bounds (display `eq:numerics`)

Each bound reduces, after bounding `a`, `c`, `R` and `π` by rationals, to a value of `sin` or
`cos` at a rational point of `[0, π/2]` (or slightly beyond), which `Numerics.lean` bounds by a
Taylor polynomial.
-/

namespace GraphPuzzles.ComplexFlow

open Real Finset

/-- `cos x ≥ cos q` for `0 ≤ x ≤ q ≤ π`. -/
theorem cos_ge_of_le {x q : ℝ} (hx : 0 ≤ x) (hxq : x ≤ q) (hq : q ≤ π) : cos q ≤ cos x :=
  cos_le_cos_of_nonneg_of_le_pi hx hq hxq

/-- `T(γ - 3U/2) > 0.6929`, the paper's `T(3/2) > 39.70°`. -/
theorem mT_three_halves : (6929 : ℝ) / 10000 < mT (gam - UU * (3 / 2)) := by
  have ha1 := aa_gt; have ha2 := aa_lt; have hp1 := pi_gt'; have hp2 := pi_lt'
  have e : gam - UU * (3 / 2) = 4 * aa - π / 2 := by rw [gam, UU]; ring
  rw [e]
  apply lt_mT_of (by linarith) (by linarith) (by norm_num) (by linarith)
  -- `sin (4a - π/2 + τ) = cos (4a - π + τ)`
  have e2 : sin (4 * aa - π / 2 + 6929 / 10000) = cos (4 * aa - π + 6929 / 10000) := by
    rw [show 4 * aa - π / 2 + 6929 / 10000 = (4 * aa - π + 6929 / 10000) + π / 2 by ring,
      sin_add_pi_div_two]
  rw [e2]
  have h1 := cos_ge_of_le (x := 4 * aa - π + 6929 / 10000) (q := 2190928 / 10000000)
    (by linarith) (by linarith) (by linarith)
  have h2 := cos_ge_of_taylor (2190928 / 10000000 : ℝ) 10 (by norm_num) (by norm_num)
  have h3 := sin_le_of_taylor (6929 / 10000 : ℝ) 10 (by norm_num) (by norm_num)
  have hR := RR_lt
  have hs : 0 ≤ sin (6929 / 10000 : ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num)
    (by linarith)
  have h4 : RR * sin (6929 / 10000 : ℝ) ≤ 15275252317 / 10000000000 * sin (6929 / 10000) :=
    mul_le_mul_of_nonneg_right hR.le hs
  have h5 : (15275252317 : ℝ) / 10000000000 * (sinT 10 (6929 / 10000) +
      (6929 / 10000) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2) <
      cosT 10 (2190928 / 10000000) - (2190928 / 10000000) ^ (2 * 10) /
        ((2 * 10).factorial : ℝ) * 2 := by
    norm_num [cosT, sinT, sum_range_succ, Nat.factorial]
  nlinarith

/-- `T(γ - U (M - 1)) > 0.71`, the paper's `T(M-1) > 40.68°`. -/
theorem mT_M_sub_one : (71 : ℝ) / 100 < mT (gam - UU * (MM - 1)) := by
  have ha1 := aa_gt; have ha2 := aa_lt; have hp1 := pi_gt'; have hp2 := pi_lt'
  have hM := MM_eq
  have e : gam - UU * (MM - 1) = 5 * π / 6 - 5 * aa / 2 := by
    rw [mul_sub, mul_comm UU MM, hM, gam, UU]; ring
  rw [e]
  apply lt_mT_of (by linarith) (by linarith) (by norm_num) (by linarith)
  have e2 : sin (5 * π / 6 - 5 * aa / 2 + 71 / 100) = cos (π / 3 - 5 * aa / 2 + 71 / 100) := by
    rw [show 5 * π / 6 - 5 * aa / 2 + 71 / 100 = (π / 3 - 5 * aa / 2 + 71 / 100) + π / 2 by ring,
      sin_add_pi_div_two]
  rw [e2]
  have h1 := cos_ge_of_le (x := π / 3 - 5 * aa / 2 + 71 / 100) (q := 8983175 / 100000000)
    (by linarith) (by linarith) (by linarith)
  have h2 := cos_ge_of_taylor (8983175 / 100000000 : ℝ) 10 (by norm_num) (by norm_num)
  have h3 := sin_le_of_taylor (71 / 100 : ℝ) 10 (by norm_num) (by norm_num)
  have hR := RR_lt
  have hs : 0 ≤ sin (71 / 100 : ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have h4 : RR * sin (71 / 100 : ℝ) ≤ 15275252317 / 10000000000 * sin (71 / 100) :=
    mul_le_mul_of_nonneg_right hR.le hs
  have h5 : (15275252317 : ℝ) / 10000000000 * (sinT 10 (71 / 100) +
      (71 / 100) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2) <
      cosT 10 (8983175 / 100000000) - (8983175 / 100000000) ^ (2 * 10) /
        ((2 * 10).factorial : ℝ) * 2 := by
    norm_num [cosT, sinT, sum_range_succ, Nat.factorial]
  nlinarith

/-- `r(γ - U) < 1.44`. -/
theorem mr_one_lt : mr (gam - UU * 1) < 144 / 100 := by
  have ha1 := aa_gt; have ha2 := aa_lt; have hp1 := pi_gt'; have hp2 := pi_lt'
  have e : gam - UU * 1 = 5 * aa / 2 - π / 6 := by rw [gam, UU]; ring
  rw [e, mr, sqrt_lt' (by norm_num), mD, RR_sq]
  have h1 := cos_ge_of_le (x := 5 * aa / 2 - π / 6) (q := 11437672 / 10000000)
    (by linarith) (by linarith) (by linarith)
  have h2 := cos_ge_of_taylor (11437672 / 10000000 : ℝ) 10 (by norm_num) (by norm_num)
  have h5 : (4137 : ℝ) / 10000 < cosT 10 (11437672 / 10000000) -
      (11437672 / 10000000) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2 := by
    norm_num [cosT, sum_range_succ, Nat.factorial]
  have hR := RR_gt
  nlinarith

/-- `r(γ - 10U/3) < 1.23`. -/
theorem mr_ten_thirds_lt : mr (gam - UU * (10 / 3)) < 123 / 100 := by
  have ha1 := aa_gt; have ha2 := aa_lt; have hp1 := pi_gt'; have hp2 := pi_lt'
  have e : gam - UU * (10 / 3) = 19 * aa / 2 - 31 * π / 18 := by rw [gam, UU]; ring
  rw [e, mr, sqrt_lt' (by norm_num), mD, RR_sq]
  have h1 := cos_ge_of_le (x := 19 * aa / 2 - 31 * π / 18) (q := 9254697 / 10000000)
    (by linarith) (by linarith) (by linarith)
  have h2 := cos_ge_of_taylor (9254697 / 10000000 : ℝ) 10 (by norm_num) (by norm_num)
  have h5 : (6014 : ℝ) / 10000 < cosT 10 (9254697 / 10000000) -
      (9254697 / 10000000) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2 := by
    norm_num [cosT, sum_range_succ, Nat.factorial]
  have hR := RR_gt
  nlinarith

/-- `sin (2π/3 - c) > R sin (a + 0.35 U)`, the paper's `sin 79.796° > R sin 40.10°`. -/
theorem sin_arcsin_bound : RR * sin (aa + 35 / 100 * UU) < sin (2 * π / 3 - cc) := by
  have ha1 := aa_gt; have ha2 := aa_lt; have hp1 := pi_gt'; have hp2 := pi_lt'
  have hc1 := cc_gt; have hc2 := cc_lt
  have e : aa + 35 / 100 * UU = 7 * π / 30 - aa / 20 := by rw [UU]; ring
  rw [e]
  have h1 : sin (13927209 / 10000000) ≤ sin (2 * π / 3 - cc) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h2 : sin (7 * π / 30 - aa / 20) ≤ sin (699691 / 1000000) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h3 := sin_ge_of_taylor (13927209 / 10000000 : ℝ) 10 (by norm_num) (by norm_num)
  have h4 := sin_le_of_taylor (699691 / 1000000 : ℝ) 10 (by norm_num) (by norm_num)
  have hR := RR_lt
  have hR0 := RR_pos
  have hs : 0 ≤ sin (7 * π / 30 - aa / 20) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h5 : (15275252317 : ℝ) / 10000000000 * (sinT 10 (699691 / 1000000) +
      (699691 / 1000000) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2) <
      sinT 10 (13927209 / 10000000) - (13927209 / 10000000) ^ (2 * 10) /
        ((2 * 10).factorial : ℝ) * 2 := by
    norm_num [cosT, sinT, sum_range_succ, Nat.factorial]
  have h6 : RR * sin (7 * π / 30 - aa / 20) ≤ 15275252317 / 10000000000 * sin (699691 / 1000000) := by
    have := mul_le_mul_of_nonneg_right hR.le hs
    have hs2 : 0 ≤ sin (699691 / 1000000 : ℝ) := by linarith
    nlinarith
  nlinarith

/-- `cos (a + 0.9 U) > C(1.44, 1.23)`, the paper's `cos 43.05°`. -/
theorem cos_box_one : (25865 : ℝ) / 35424 < cos (aa + 9 / 10 * UU) := by
  have ha1 := aa_gt; have ha2 := aa_lt; have hp1 := pi_gt'; have hp2 := pi_lt'
  have e : aa + 9 / 10 * UU = 3 * π / 5 - 17 * aa / 10 := by rw [UU]; ring
  rw [e]
  have h1 := cos_ge_of_le (x := 3 * π / 5 - 17 * aa / 10) (q := 7511469 / 10000000)
    (by linarith) (by linarith) (by linarith)
  have h2 := cos_ge_of_taylor (7511469 / 10000000 : ℝ) 10 (by norm_num) (by norm_num)
  have h5 : (25865 : ℝ) / 35424 < cosT 10 (7511469 / 10000000) -
      (7511469 / 10000000) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2 := by
    norm_num [cosT, sum_range_succ, Nat.factorial]
  linarith

/-- `cos (a + 1.5 U) > C(1.23, 1.23)`, the paper's `cos 47°`. -/
theorem cos_box_two : (20258 : ℝ) / 30258 < cos (aa + 3 / 2 * UU) := by
  have ha1 := aa_gt; have ha2 := aa_lt; have hp1 := pi_gt'; have hp2 := pi_lt'
  have e : aa + 3 / 2 * UU = π - 7 * aa / 2 := by rw [UU]; ring
  rw [e]
  have h1 := cos_ge_of_le (x := π - 7 * aa / 2) (q := 8072805 / 10000000)
    (by linarith) (by linarith) (by linarith)
  have h2 := cos_ge_of_taylor (8072805 / 10000000 : ℝ) 10 (by norm_num) (by norm_num)
  have h5 : (20258 : ℝ) / 30258 < cosT 10 (8072805 / 10000000) -
      (8072805 / 10000000) ^ (2 * 10) / ((2 * 10).factorial : ℝ) * 2 := by
    norm_num [cosT, sum_range_succ, Nat.factorial]
  linarith

/-- `4 cos θ + 3 sin θ > 0` for `0 < θ ≤ 5π/2 - 17a/2`: the paper's `cot 54° < 3/4`. -/
theorem four_cos_add_three_sin_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 5 * π / 2 - 17 * aa / 2) :
    0 < 4 * cos θ + 3 * sin θ := by
  have ha1 := aa_gt; have ha2 := aa_lt; have hp1 := pi_gt'; have hp2 := pi_lt'
  have hθ : θ ≤ 21849378 / 10000000 := by linarith
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rcases le_or_gt θ (π / 2) with h | h
  · have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h
    linarith
  · have hc : cos (21849378 / 10000000) ≤ cos θ := cos_ge_of_le (by linarith) hθ (by linarith)
    have hs' : sin (21849378 / 10000000) ≤ sin θ := by
      rw [← sin_pi_sub, ← sin_pi_sub θ]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 := cos_ge_of_taylor (21849378 / 10000000 : ℝ) 12 (by norm_num) (by norm_num)
    have h3 := sin_ge_of_taylor (21849378 / 10000000 : ℝ) 12 (by norm_num) (by norm_num)
    have h5 : 0 < 4 * (cosT 12 (21849378 / 10000000) - (21849378 / 10000000) ^ (2 * 12) /
        ((2 * 12).factorial : ℝ) * 2) + 3 * (sinT 12 (21849378 / 10000000) -
        (21849378 / 10000000) ^ (2 * 12) / ((2 * 12).factorial : ℝ) * 2) := by
      norm_num [cosT, sinT, sum_range_succ, Nat.factorial]
    linarith

end GraphPuzzles.ComplexFlow
