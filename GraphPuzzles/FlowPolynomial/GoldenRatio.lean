module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The golden ratio and the evaluation points `2 - φ`, `3 - φ`

We use the defining formula `phi = (1 + √5)/2`.  With `t = φ - 1 = φ⁻¹`, `a = 2 - φ = φ⁻²` and `b = 3 - φ`:
`a - 1 = -t`, `a - 2 = -φ`, `b - 1 = t²`, `b - 2 = -t`, `(a - 1)(a - 2) = 1`.

`evR P x` is the value at a real number `x` of an integer polynomial `P`.
-/

namespace GraphPuzzles.FlowPolynomial

open Polynomial

/-- The golden ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The first evaluation point `2 - φ`. -/
noncomputable def aG : ℝ := 2 - phi

/-- The second evaluation point `3 - φ`. -/
noncomputable def bG : ℝ := 3 - phi

/-- The value of an integer polynomial at a real number. -/
noncomputable def evR (P : Polynomial ℤ) (x : ℝ) : ℝ := aeval x P

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem two_lt_sqrt5 : 2 < Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt5_lt_three : Real.sqrt 5 < 3 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  linear_combination (1 / 4 : ℝ) * sqrt5_sq

theorem one_lt_phi : 1 < phi := by unfold phi; linarith [two_lt_sqrt5]

theorem phi_lt_two : phi < 2 := by unfold phi; linarith [sqrt5_lt_three]

theorem phi_pos : 0 < phi := by linarith [one_lt_phi]

theorem aG_pos : 0 < aG := by unfold aG; linarith [phi_lt_two]

theorem aG_lt_one : aG < 1 := by unfold aG; linarith [one_lt_phi]

/-- `(a - 1)(a - 2) = 1`. -/
theorem aG_sub_one_mul : (aG - 1) * (aG - 2) = 1 := by
  unfold aG; linear_combination phi_sq

/-- `(b - 1)(b - 2) = -t³`, written as `φ³ (b - 1)(b - 2) = -1`. -/
theorem phi_cube_bG : phi ^ 3 * ((bG - 1) * (bG - 2)) = -1 := by
  unfold bG
  linear_combination (phi ^ 3 - 2 * phi ^ 2 + phi - 1) * phi_sq

/-- `φ (a - 1) = -1`. -/
theorem phi_mul_aG_sub_one : phi * (aG - 1) = -1 := by
  unfold aG; linear_combination -phi_sq

/-- `φ² (b - 2) = -φ`. -/
theorem phi_sq_mul_bG_sub_two : phi ^ 2 * (bG - 2) = -phi := by
  unfold bG; linear_combination -phi * phi_sq

/-- `b - 1 = (a - 1)²`. -/
theorem bG_sub_one : bG - 1 = (aG - 1) ^ 2 := by
  unfold aG bG; linear_combination -phi_sq

theorem evR_mul (P Q : Polynomial ℤ) (x : ℝ) : evR (P * Q) x = evR P x * evR Q x := by
  simp [evR]

theorem evR_sub (P Q : Polynomial ℤ) (x : ℝ) : evR (P - Q) x = evR P x - evR Q x := by
  simp [evR]

theorem evR_X_sub (c : ℤ) (x : ℝ) : evR (X - C c) x = x - c := by
  simp [evR]

theorem evR_X_sub_one (x : ℝ) : evR (X - 1) x = x - 1 := by
  simp [evR]

theorem evR_X_sub_ofNat (n : ℕ) [n.AtLeastTwo] (x : ℝ) :
    evR (X - (OfNat.ofNat n : Polynomial ℤ)) x = x - OfNat.ofNat n := by
  simp [evR, map_ofNat]

theorem evR_X_sub_two (x : ℝ) : evR (X - 2) x = x - 2 := by
  have : (2 : Polynomial ℤ) = C 2 := by simp
  rw [this, evR_X_sub]; norm_num

theorem evR_one (x : ℝ) : evR 1 x = 1 := by simp [evR]

theorem evR_zero (x : ℝ) : evR 0 x = 0 := by simp [evR]

end GraphPuzzles.FlowPolynomial
