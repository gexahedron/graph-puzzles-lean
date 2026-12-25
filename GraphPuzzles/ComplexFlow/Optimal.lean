module

public import GraphPuzzles.ComplexFlow.Bridge
public import GraphPuzzles.ComplexFlow.Equality

@[expose] public section

/-!
# The optimal flow

The polygon of §5 with `Y_0 = 7` and `ω = e^{2πi/3}`: `Y_i = 7ω^i`, `X_i = Y_i (2 - 4ω)/7`,
`Z_i = Y_i (8 + 5ω)/7`.  Its edge function `f7 = polyFlow oX oY oZ` has values in `ℤ[ω]` of norms
`√21, √28, 7`; the optimal flow is `fopt = (R/7) f7`, with lengths `1, √(4/3), R`.  In the paper's
normalisation `Y_0 = 7/√21`, `X_0 = (4 - 2√3 i)/√21`, `Z_0 = (11 + 5√3 i)/(2√21)`.

The polygon of case 2 gives `f7'`; it is the conjugate of `f7` pulled back by the reversal `ρ` of
the nine-cycle, times `1 + ω = e^{iπ/3}` (`f7'_eq`).
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph ComplexConjugate

/-! ### Arithmetic in `ℤ[ω]` -/

theorem conj_om : conj om = -1 - om := by
  apply Complex.ext <;> simp [om]
  norm_num

theorem normSq_ab (a b : ℝ) : Complex.normSq ((a : ℂ) + (b : ℂ) * om) = a ^ 2 - a * b + b ^ 2 := by
  rw [Complex.normSq_apply]
  simp [om]
  ring_nf
  rw [sqrt3_sq]
  ring

/-! ### The two polygons and their edge functions -/

/-- `Y_i = 7 ω^i`. -/
noncomputable def oY : Fin 3 → ℂ := ![7, 7 * om, 7 * om ^ 2]
/-- Case 1: `X_i = Y_i (2 - 4ω)/7`. -/
noncomputable def oX (i : Fin 3) : ℂ := oY i * ((2 - 4 * om) / 7)
/-- Case 1: `Z_i = Y_i (8 + 5ω)/7`. -/
noncomputable def oZ (i : Fin 3) : ℂ := oY i * ((8 + 5 * om) / 7)
/-- Case 2: `X_i = Y_i (3 - 5ω)/7`. -/
noncomputable def oX' (i : Fin 3) : ℂ := oY i * ((3 - 5 * om) / 7)
/-- Case 2: `Z_i = Y_i (6 + 4ω)/7`. -/
noncomputable def oZ' (i : Fin 3) : ℂ := oY i * ((6 + 4 * om) / 7)

/-- The optimal flow, scaled so that `Y_0 = 7`. -/
noncomputable def f7 : Fin 15 → ℂ := polyFlow oX oY oZ
/-- The flow of case 2, scaled so that `Y_0 = 7`. -/
noncomputable def f7' : Fin 15 → ℂ := polyFlow oX' oY oZ'

/-- **The optimal flow** `f₀` on `petersen`, with lengths `1, √(4/3), √(7/3)`. -/
noncomputable def fopt (e : Fin 15) : ℂ := ((RR / 7 : ℝ) : ℂ) * f7 e

/-- Coordinates of `f7` in the basis `1, ω`. -/
def A1 : Fin 15 → ℤ := ![5, 2, 7, 8, 4, -1, 3, -5, -1, 4, 5, 7, 0, 6, 4]
/-- Coordinates of `f7` in the basis `1, ω`. -/
def B1 : Fin 15 → ℤ := ![4, -4, 0, 5, -1, -5, 8, -4, -5, 6, -3, 7, -7, 2, -1]
/-- Coordinates of `f7'` in the basis `1, ω`. -/
def A2 : Fin 15 → ℤ := ![5, 3, 7, 6, 1, -4, 2, -4, 1, 5, 4, 7, 0, 8, 5]
/-- Coordinates of `f7'` in the basis `1, ω`. -/
def B2 : Fin 15 → ℤ := ![1, -5, 0, 4, -4, -5, 6, -5, -4, 8, -2, 7, -7, 3, 1]

theorem f7_val (e : Fin 15) : f7 e = (A1 e : ℂ) + (B1 e : ℂ) * om := by
  fin_cases e <;> simp [f7, polyFlow, oX, oY, oZ, A1, B1] <;>
  first
  | linear_combination (0 : ℂ) * om_sq
  | linear_combination (-5 * om - 3 : ℂ) * om_sq
  | linear_combination (4 : ℂ) * om_sq
  | linear_combination (1 - 4 * om : ℂ) * om_sq
  | linear_combination (-4 : ℂ) * om_sq
  | linear_combination (-5 : ℂ) * om_sq
  | linear_combination (-7 : ℂ) * om_sq
  | linear_combination (4 * om - 6 : ℂ) * om_sq

theorem f7'_val (e : Fin 15) : f7' e = (A2 e : ℂ) + (B2 e : ℂ) * om := by
  fin_cases e <;> simp [f7', polyFlow, oX', oY, oZ', A2, B2] <;>
  first
  | linear_combination (0 : ℂ) * om_sq
  | linear_combination (-4 * om - 2 : ℂ) * om_sq
  | linear_combination (5 : ℂ) * om_sq
  | linear_combination (4 - 5 * om : ℂ) * om_sq
  | linear_combination (-5 : ℂ) * om_sq
  | linear_combination (-4 : ℂ) * om_sq
  | linear_combination (-7 : ℂ) * om_sq
  | linear_combination (5 * om - 8 : ℂ) * om_sq

/-! ### Flow property and lengths -/

theorem isVFlow_polyFlow {X Y Z : Fin 3 → ℂ} (hc : ∀ i, Y i - X i = Y (i + 1) - Z (i + 1))
    (hs : X 0 + X 1 + X 2 = Z 0 + Z 1 + Z 2) : IsVFlow petersen (polyFlow X Y Z) := by
  have c0 : Y 0 - X 0 = Y 1 - Z 1 := hc 0
  have c1 : Y 1 - X 1 = Y 2 - Z 2 := hc 1
  have c2 : Y 2 - X 2 = Y 0 - Z 0 := hc 2
  intro v
  rw [inflow_petersen]
  fin_cases v <;> simp [dartOf, eor, eix, nb, polyFlow] <;>
  first
  | linear_combination c0
  | linear_combination -c0
  | linear_combination c1
  | linear_combination -c1
  | linear_combination c2
  | linear_combination -c2
  | linear_combination hs
  | linear_combination -hs

theorem oY_succ (i : Fin 3) : oY (i + 1) = om * oY i := by
  fin_cases i <;> simp [oY]
  · ring
  · ring
  · linear_combination (-7 : ℂ) * om_cube

theorem isVFlow_f7 : IsVFlow petersen f7 := by
  apply isVFlow_polyFlow
  · intro i
    simp only [oX, oZ, oY_succ]
    linear_combination (5 / 7 * oY i) * om_sq
  · simp [oX, oZ, oY]
    linear_combination (-6 - 9 * om) * om_sq

theorem isVFlow_f7' : IsVFlow petersen f7' := by
  apply isVFlow_polyFlow
  · intro i
    simp only [oX', oZ', oY_succ]
    linear_combination (4 / 7 * oY i) * om_sq
  · simp [oX', oZ', oY]
    linear_combination (-3 - 9 * om) * om_sq

theorem isVFlow_smul {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) (c : ℂ) :
    IsVFlow petersen (fun e => c * f e) := fun v => by
  have := inflowV_map (AddMonoidHom.mulLeft c) petersen f v
  simp only [AddMonoidHom.coe_mulLeft] at this
  rw [this, hf v, mul_zero]

theorem isVFlow_fopt : IsVFlow petersen fopt := isVFlow_smul isVFlow_f7 _

/-- Squared lengths of `f7`, in `{21, 28, 49}`. -/
def n1 (e : Fin 15) : ℤ := A1 e ^ 2 - A1 e * B1 e + B1 e ^ 2

theorem n1_vals : ∀ e, n1 e = 21 ∨ n1 e = 28 ∨ n1 e = 49 := by decide

theorem norm_f7_sq (e : Fin 15) : ‖f7 e‖ ^ 2 = (n1 e : ℝ) := by
  rw [Complex.sq_norm, f7_val, n1]
  have := normSq_ab (A1 e) (B1 e)
  push_cast at this ⊢
  exact this

theorem norm_fopt_sq (e : Fin 15) : ‖fopt e‖ ^ 2 = (n1 e : ℝ) / 21 := by
  rw [fopt, norm_mul, mul_pow, norm_f7_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    RR_sq]
  ring

theorem fopt_InR (e : Fin 15) : InR ‖fopt e‖ := by
  have h := norm_fopt_sq e
  have h0 := norm_nonneg (fopt e)
  have hR := RR_pos
  have hR2 := RR_sq
  rcases n1_vals e with h' | h' | h' <;> rw [h'] at h <;> push_cast at h <;>
    constructor <;> nlinarith

theorem fopt_ne (e : Fin 15) : fopt e ≠ 0 := (fopt_InR e).ne_zero_of_norm

theorem norm_fopt_two : ‖fopt 2‖ = RR := by
  have h := norm_fopt_sq 2
  rw [show n1 2 = 49 by decide] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h, RR]
  norm_num

theorem norm_fopt_zero : ‖fopt 0‖ = 1 := by
  have h := norm_fopt_sq 0
  rw [show n1 0 = 21 by decide] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h]
  norm_num

/-! ### The reversal `ρ` and the flow of case 2 -/

/-- The reversal of the nine-cycle: it fixes `s` and maps `(u_i, v_i, w_i)` to
`(u_{-i}, w_{-i-1}, v_{-i-1})`. -/
def rhoA : Fin 10 → Fin 10 := ![0, 1, 6, 8, 5, 4, 2, 9, 3, 7]

theorem rhoA_aut : IsAut rhoA := IsAut_of_autB (by decide)

/-- `f7' = e^{iπ/3} · conj (f7 ∘ ρ)`. -/
theorem f7'_eq (e : Fin 15) :
    f7' e = (1 + om) * conj (dartOf f7 (rhoA (pE e 0)) (rhoA (pE e 1))) := by
  fin_cases e <;> simp [f7'_val, f7_val, dartOf, rhoA, pE, petersen, eor, eix, A1, B1, A2, B2,
    conj_om, map_ofNat] <;>
  first
  | linear_combination (0 : ℂ) * om_sq
  | linear_combination (4 : ℂ) * om_sq
  | linear_combination (8 : ℂ) * om_sq
  | linear_combination (7 : ℂ) * om_sq
  | linear_combination (2 : ℂ) * om_sq
  | linear_combination (5 : ℂ) * om_sq
  | linear_combination (1 : ℂ) * om_sq
  | linear_combination (-4 : ℂ) * om_sq
  | linear_combination (6 : ℂ) * om_sq
  | linear_combination (-3 : ℂ) * om_sq

end GraphPuzzles.ComplexFlow
