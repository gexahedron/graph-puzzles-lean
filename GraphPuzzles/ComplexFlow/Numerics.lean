module

public import GraphPuzzles.ComplexFlow.Imports

@[expose] public section

/-!
# Rigorous Taylor bounds for sine and cosine

The numerical comparisons of the paper (display `eq:numerics`) reduce to values of `sin` and
`cos` at rational points.  We bound them by Taylor polynomials with the remainder estimate of
`Complex.exp_bound'`.
-/

namespace GraphPuzzles.ComplexFlow

open Real Finset

/-- Taylor polynomial of `cos` with `k` terms. -/
noncomputable def cosT (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range k, (-1) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)

/-- Taylor polynomial of `sin` with `k` terms. -/
noncomputable def sinT (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range k, (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

theorem exp_I_partial_sum (x : ℝ) (k : ℕ) :
    (∑ m ∈ range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
      ((cosT k x : ℝ) : ℂ) + ((sinT k x : ℝ) : ℂ) * Complex.I := by
  induction k with
  | zero => simp [cosT, sinT]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h2, sum_range_succ, sum_range_succ, ih]
    simp only [cosT, sinT, sum_range_succ]
    push_cast
    have hI : ∀ j : ℕ, ((x : ℂ) * Complex.I) ^ (2 * j) = (-1) ^ j * (x : ℂ) ^ (2 * j) := by
      intro j
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
      ring
    have hI' : ∀ j : ℕ, ((x : ℂ) * Complex.I) ^ (2 * j + 1) =
        (-1) ^ j * (x : ℂ) ^ (2 * j + 1) * Complex.I := by
      intro j
      rw [pow_succ, hI]
      ring
    rw [hI, hI']
    ring

theorem abs_cos_sub_cosT_le (x : ℝ) (k : ℕ) (hx : |x| / (2 * k + 1) ≤ 1 / 2) :
    |cos x - cosT k x| ≤ |x| ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * k) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    simpa using hx)
  rw [exp_I_partial_sum] at hb
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  have hre : cos x - cosT k x =
      (Complex.exp ((x : ℂ) * Complex.I) - (((cosT k x : ℝ) : ℂ) +
        ((sinT k x : ℝ) : ℂ) * Complex.I)).re := by
    simp [Complex.exp_ofReal_mul_I_re]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans hb

theorem abs_sin_sub_sinT_le (x : ℝ) (k : ℕ) (hx : |x| / (2 * k + 1) ≤ 1 / 2) :
    |sin x - sinT k x| ≤ |x| ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * k) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    simpa using hx)
  rw [exp_I_partial_sum] at hb
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  have him : sin x - sinT k x =
      (Complex.exp ((x : ℂ) * Complex.I) - (((cosT k x : ℝ) : ℂ) +
        ((sinT k x : ℝ) : ℂ) * Complex.I)).im := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [him]
  exact (Complex.abs_im_le_norm _).trans hb

/-- Lower bound for `cos` at a nonnegative point. -/
theorem cos_ge_of_taylor (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx : x / (2 * k + 1) ≤ 1 / 2) :
    cosT k x - x ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 ≤ cos x := by
  have := abs_cos_sub_cosT_le x k (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at this
  linarith [neg_abs_le (cos x - cosT k x)]

theorem cos_le_of_taylor (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx : x / (2 * k + 1) ≤ 1 / 2) :
    cos x ≤ cosT k x + x ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by
  have := abs_cos_sub_cosT_le x k (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at this
  linarith [le_abs_self (cos x - cosT k x)]

theorem sin_ge_of_taylor (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx : x / (2 * k + 1) ≤ 1 / 2) :
    sinT k x - x ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 ≤ sin x := by
  have := abs_sin_sub_sinT_le x k (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at this
  linarith [neg_abs_le (sin x - sinT k x)]

theorem sin_le_of_taylor (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx : x / (2 * k + 1) ≤ 1 / 2) :
    sin x ≤ sinT k x + x ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by
  have := abs_sin_sub_sinT_le x k (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at this
  linarith [le_abs_self (sin x - sinT k x)]

example : (11 : ℝ) / 14 < cos (66694634 / 100000000) := by
  refine lt_of_lt_of_le ?_ (cos_ge_of_taylor _ 8 (by norm_num) (by norm_num))
  norm_num [cosT, sum_range_succ, Nat.factorial]

end GraphPuzzles.ComplexFlow
