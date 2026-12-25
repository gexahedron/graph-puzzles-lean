module

public import GraphPuzzles.FlowPolynomial.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# Galois conjugation in `ℚ(√5)` on values of integer polynomials

The non-trivial automorphism of `ℚ(√5)` sends `φ` to `ψ = 1 - φ = -φ⁻¹`.  For an integer
polynomial `Q` we only need: `Q(φ) = 0 ↔ Q(ψ) = 0` (`aeval_phi_eq_zero_iff`).  Proof: the
remainder of `Q` modulo the monic polynomial `X² - X - 1` is `c + dX` with `c, d ∈ ℤ`, both `φ`
and `ψ` are roots of `X² - X - 1`, and `c + dφ = 0` forces `c = d = 0` because `√5` is
irrational.

Applied to `Q(X) = (-X)^m F(3 - X) - F(2 - X)²`, whose value at `ψ` is
`φ^{-m} (F(φ + 2) - φ^m F(φ + 1)²)`, this gives the equivalence of the two forms of the
(conjugate) golden identity used in Corollary conjugate-eq (`golden_conj_iff`).
-/

namespace GraphPuzzles.FlowPolynomial

open Polynomial

/-- The Galois conjugate `ψ = 1 - φ = (1 - √5)/2` of the golden ratio. -/
noncomputable def psi : ℝ := 1 - phi

theorem psi_sq : psi ^ 2 = psi + 1 := by
  unfold psi; linear_combination phi_sq

/-- `φ` is irrational in the form `c + dφ = 0 → c = d = 0` for integers `c, d`. -/
theorem int_eq_zero_of_add_mul_phi {c d : ℤ} (h : (c : ℝ) + d * phi = 0) : c = 0 ∧ d = 0 := by
  have hirr : Irrational (Real.sqrt 5) := by
    simpa using (Nat.prime_five.irrational_sqrt)
  have hd : d = 0 := by
    by_contra hd
    apply hirr.ne_rational (-(2 * c + d)) d
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    unfold phi at h
    field_simp
    push_cast
    linear_combination 2 * h
  subst hd
  refine ⟨?_, rfl⟩
  simpa using h

/-- The minimal polynomial `X² - X - 1` of `φ` and `ψ`. -/
noncomputable def goldenMin : ℤ[X] := X ^ 2 - X - 1

theorem goldenMin_monic : goldenMin.Monic := by unfold goldenMin; monicity!

theorem goldenMin_natDegree : goldenMin.natDegree = 2 := by unfold goldenMin; compute_degree!

theorem aeval_goldenMin_of_sq {x : ℝ} (hx : x ^ 2 = x + 1) : aeval x goldenMin = 0 := by
  simp [goldenMin, hx]

/-- The value of `Q` at a root of `X² - X - 1` through the remainder `c + dX`. -/
theorem aeval_eq_rem (Q : ℤ[X]) {x : ℝ} (hx : x ^ 2 = x + 1) :
    aeval x Q = ((Q %ₘ goldenMin).coeff 0 : ℝ) + ((Q %ₘ goldenMin).coeff 1 : ℝ) * x := by
  have hdeg : (Q %ₘ goldenMin).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt Q goldenMin_monic (by
      intro h; have := congrArg natDegree h; rw [goldenMin_natDegree] at this; simp at this)
    rw [goldenMin_natDegree] at this
    omega
  conv_lhs => rw [← modByMonic_add_div Q goldenMin, eq_X_add_C_of_natDegree_le_one hdeg]
  simp [aeval_goldenMin_of_sq hx]
  ring

/-- **Galois conjugation**: an integer polynomial vanishes at `φ` iff it vanishes at
`ψ = 1 - φ`. -/
theorem aeval_phi_eq_zero_iff (Q : ℤ[X]) : aeval phi Q = 0 ↔ aeval psi Q = 0 := by
  rw [aeval_eq_rem Q phi_sq, aeval_eq_rem Q psi_sq]
  set c := (Q %ₘ goldenMin).coeff 0
  set d := (Q %ₘ goldenMin).coeff 1
  constructor
  · intro h
    obtain ⟨hc, hd⟩ := int_eq_zero_of_add_mul_phi h
    rw [hc, hd]; simp
  · intro h
    have h' : ((c + d : ℤ) : ℝ) + ((-d : ℤ) : ℝ) * phi = 0 := by
      unfold psi at h; push_cast; linear_combination h
    obtain ⟨h1, h2⟩ := int_eq_zero_of_add_mul_phi h'
    have hd : d = 0 := by omega
    have hc : c = 0 := by omega
    rw [hc, hd]; simp

theorem phi_mul_phi_sub_one : phi * (phi - 1) = 1 := by linear_combination phi_sq

/-- **The two forms of the golden identity are Galois conjugate**: for every integer polynomial
`P` and every `m`, `(-φ)^m P(3 - φ) = P(2 - φ)²` iff `P(φ + 2) = φ^m P(φ + 1)²`. -/
theorem golden_conj_iff (P : ℤ[X]) (m : ℕ) :
    (-phi) ^ m * evR P bG = evR P aG ^ 2 ↔ evR P (phi + 2) = phi ^ m * evR P (phi + 1) ^ 2 := by
  set Q : ℤ[X] := (-X) ^ m * P.comp (3 - X) - (P.comp (2 - X)) ^ 2 with hQ
  have hφ : aeval phi Q = (-phi) ^ m * evR P bG - evR P aG ^ 2 := by
    simp only [Q, evR, map_sub, map_mul, map_pow, map_neg, aeval_X, aeval_comp, map_ofNat, aG, bG]
  have hψ : aeval psi Q = (phi - 1) ^ m * evR P (phi + 2) - evR P (phi + 1) ^ 2 := by
    have e1 : (3 : ℝ) - psi = phi + 2 := by unfold psi; ring
    have e2 : (2 : ℝ) - psi = phi + 1 := by unfold psi; ring
    have e3 : -psi = phi - 1 := by unfold psi; ring
    simp only [Q, evR, map_sub, map_mul, map_pow, map_neg, aeval_X, aeval_comp, map_ofNat]
    rw [e1, e2, e3]
  have hpm : phi ^ m * (phi - 1) ^ m = 1 := by rw [← mul_pow, phi_mul_phi_sub_one, one_pow]
  have hpos : 0 < phi ^ m := pow_pos phi_pos m
  rw [← sub_eq_zero, ← hφ, aeval_phi_eq_zero_iff, hψ, sub_eq_zero]
  constructor
  · intro h
    calc evR P (phi + 2) = phi ^ m * ((phi - 1) ^ m * evR P (phi + 2)) := by
          rw [← mul_assoc, hpm, one_mul]
      _ = phi ^ m * evR P (phi + 1) ^ 2 := by rw [h]
  · intro h
    rw [h, ← mul_assoc, mul_comm ((phi - 1) ^ m), hpm, one_mul]

end GraphPuzzles.FlowPolynomial
