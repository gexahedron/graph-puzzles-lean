module

public import GraphPuzzles.GoldenIdentity.Claims
public import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section

/-!
# The golden identity modulo 5

AK18 work with the value `q = e^{2πi/5}`, where `Q = q + q⁻¹ + 2 = φ + 1`; modulo the prime above
`5` this is `Q ≡ 4` (and `φ ≡ 3`).  We extract the integer shadow of Tutte's golden identity:
for a planar graph of maximum degree `≤ 3` with `m = |E| - n₂`,
`F_G(0) ≡ 3^m F_G(4)² (mod 5)`.

Route: `R(Y) = (-Y)^m F(3 - Y) - F(2 - Y)² ∈ ℤ[Y]` vanishes at `φ` (golden lane), so the monic
`Y² - Y - 1` divides `R` (the remainder `aY + b` vanishes at the irrational `φ`), and evaluating
at `Y = 3` gives `5 ∣ (-3)^m F(0) - F(-1)²`.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial

set_option linter.unusedSectionVars false

/-- An integer polynomial vanishing at `φ` is divisible by `Y² - Y - 1`. -/
theorem dvd_of_aeval_phi {R : ℤ[X]} (h : aeval phi R = 0) : (X ^ 2 - X - 1 : ℤ[X]) ∣ R := by
  have hM : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hphi : aeval phi (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    have := phi_sq
    linarith
  set r := R %ₘ (X ^ 2 - X - 1) with hr
  have hrdeg : r.degree ≤ 1 := by
    have hne : (X ^ 2 - X - 1 : ℤ[X]) ≠ 1 := by
      intro h1
      have := congrArg natDegree h1
      rw [hdeg, natDegree_one] at this
      exact absurd this (by norm_num)
    have := natDegree_modByMonic_lt R hM hne
    rw [hdeg] at this
    have h1 : r.natDegree ≤ 1 := by rw [hr]; omega
    exact degree_le_of_natDegree_le h1
  have hreq := eq_X_add_C_of_degree_le_one hrdeg
  have hr0 : aeval phi r = 0 := by
    have := modByMonic_add_div R (X ^ 2 - X - 1 : ℤ[X])
    rw [← hr] at this
    have h2 := congrArg (aeval phi) this
    rw [map_add, map_mul, hphi, zero_mul, add_zero, h] at h2
    exact h2
  rw [hreq] at hr0
  simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] at hr0
  have ha : r.coeff 1 = 0 := by
    by_contra ha
    have hirr : Irrational phi := Real.goldenRatio_irrational
    apply hirr.ne_rat (-(r.coeff 0 : ℚ) / (r.coeff 1 : ℚ))
    have ha' : ((r.coeff 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ha
    push_cast
    rw [eq_div_iff ha']
    linarith
  have hb : r.coeff 0 = 0 := by
    rw [ha] at hr0
    simpa using hr0
  have hr' : r = 0 := by rw [hreq, ha, hb]; simp
  exact (modByMonic_eq_zero_iff_dvd hM).mp hr'

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The golden identity modulo 5**: `F_G(0) ≡ 3^(|E| - n₂) F_G(4)²` for planar graphs of maximum
degree at most three. -/
theorem golden_mod_five (G : LoopMultigraph V E) (hdeg : ∀ v, G.degree v ≤ 3)
    (hG : Planarity.IsPlanar G) :
    (((flowPoly G).eval 0 : ℤ) : ZMod 5) =
      3 ^ (Fintype.card E - GoldenIdentity.nTwo G) * (((flowPoly G).eval 4 : ℤ) : ZMod 5) ^ 2 := by
  set m := Fintype.card E - GoldenIdentity.nTwo G
  set F := flowPoly G
  have hgold := GoldenIdentity.Claims.golden_identity_subcubic G hdeg hG phi phi_sq
  set R : ℤ[X] := (-X) ^ m * F.comp (3 - X) - (F.comp (2 - X)) ^ 2 with hR
  have hR0 : aeval phi R = 0 := by
    rw [hR]
    simp only [map_sub, map_mul, map_pow, map_neg, aeval_X, aeval_comp, map_ofNat]
    unfold evR at hgold
    rw [hgold, sub_self]
  obtain ⟨S, hS⟩ := dvd_of_aeval_phi hR0
  have h3 := congrArg (eval 3) hS
  simp only [hR, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_comp, eval_ofNat,
    eval_one] at h3
  norm_num at h3
  -- `(-3)^m F(0) - F(-1)^2 = 5 S(3)`
  have h5 : (((-3 : ℤ) ^ m * F.eval 0 - (F.eval (-1)) ^ 2 : ℤ) : ZMod 5) = 0 := by
    rw [h3]
    push_cast
    rw [show (5 : ZMod 5) = 0 from rfl, zero_mul]
  have h41 : ((F.eval 4 : ℤ) : ZMod 5) = ((F.eval (-1) : ℤ) : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := sub_dvd_eval_sub (4 : ℤ) (-1) F
    norm_num at this
    obtain ⟨k, hk⟩ := this
    exact ⟨-k, by push_cast; linarith⟩
  push_cast at h5
  rw [h41]
  have h33 : (3 : ZMod 5) ^ m * (-3) ^ m = 1 := by
    rw [← mul_pow, show (3 : ZMod 5) * -3 = 1 from rfl, one_pow]
  calc ((F.eval 0 : ℤ) : ZMod 5) = (3 : ZMod 5) ^ m * ((-3) ^ m * ((F.eval 0 : ℤ) : ZMod 5)) := by
        rw [← mul_assoc, h33, one_mul]
    _ = _ := by rw [sub_eq_zero.mp h5]

end GraphPuzzles.AK18
