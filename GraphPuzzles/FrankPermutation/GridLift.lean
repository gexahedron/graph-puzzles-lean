module

public import GraphPuzzles.FrankPermutation.MatchingStatementsGrid
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Lemma 8.2 of *Graph Puzzles IV.9*: the functions `φ`, `ψ` and the sets `ℛ`, `𝒮`

A `Lift γ δ o Φ p` is the paper's function `φ`: `δ ^ Φ i` and `γ ^ i` take `o` to the same label, the
increments of `Φ` are odd and lie between `3` and `n - 1`, and `Φ (i + n) = Φ i + (2p + 1) n`. It is
used for `φ` and for `-ψ`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Grid

variable {n : ℕ}

/-- The sum of `F` from `0` to `i`, for `i` of any sign. -/
def cumZ (F : ℤ → ℤ) (i : ℤ) : ℤ :=
  ∑ k ∈ Finset.range i.toNat, F k - ∑ k ∈ Finset.range (-i).toNat, F (-k - 1)

theorem cumZ_zero (F : ℤ → ℤ) : cumZ F 0 = 0 := by simp [cumZ]

theorem cumZ_succ (F : ℤ → ℤ) (i : ℤ) : cumZ F (i + 1) = cumZ F i + F i := by
  unfold cumZ
  rcases le_or_gt 0 i with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
    have e2 : (-((k : ℤ) + 1)).toNat = 0 := by omega
    have e3 : (-(k : ℤ)).toNat = 0 := by omega
    have e4 : (k : ℤ).toNat = k := by omega
    rw [e1, e2, e3, e4, Finset.sum_range_succ]
    simp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = -(k : ℤ) - 1 := ⟨(-i - 1).toNat, by omega⟩
    subst hk
    have e1 : (-(k : ℤ) - 1 + 1).toNat = 0 := by omega
    have e2 : (-(-(k : ℤ) - 1 + 1)).toNat = k := by omega
    have e3 : (-(k : ℤ) - 1).toNat = 0 := by omega
    have e4 : (-(-(k : ℤ) - 1)).toNat = k + 1 := by omega
    rw [e1, e2, e3, e4, Finset.sum_range_succ]
    simp

/-- The paper's function `φ` for the permutations `γ`, `δ` and the label `o`. -/
structure Lift (γ δ : Equiv.Perm (Fin n)) (o : Fin n) (Φ : ℤ → ℤ) (p : ℕ) : Prop where
  one_le : 1 ≤ p
  zero : Φ 0 = 0
  lower : ∀ i, Φ i + 3 ≤ Φ (i + 1)
  upper : ∀ i, Φ (i + 1) < Φ i + n
  parity : ∀ i, (Φ i - i) % 2 = 0
  label : ∀ i, (δ ^ Φ i) o = (γ ^ i) o
  period : ∀ i k, Φ (i + n * k) = Φ i + (2 * p + 1) * (n * k)

theorem Lift.strict {γ δ : Equiv.Perm (Fin n)} {o : Fin n} {Φ : ℤ → ℤ} {p : ℕ}
    (h : Lift γ δ o Φ p) : StrictMono Φ :=
  strictMono_int_of_lt_succ fun i ↦ by have := h.lower i; omega

/-- The same function for the inverse permutations. -/
theorem Lift.neg {γ δ : Equiv.Perm (Fin n)} {o : Fin n} {Φ : ℤ → ℤ} {p : ℕ}
    (h : Lift γ δ o Φ p) : Lift γ⁻¹ δ⁻¹ o (fun i ↦ -Φ (-i)) p where
  one_le := h.one_le
  zero := by simp [h.zero]
  lower i := by
    have := h.lower (-(i + 1))
    rw [show -(i + 1) + 1 = -i by ring] at this
    omega
  upper i := by
    have := h.upper (-(i + 1))
    rw [show -(i + 1) + 1 = -i by ring] at this
    omega
  parity i := by have := h.parity (-i); omega
  label i := by
    have := h.label (-i)
    simpa [inv_zpow'] using this
  period i k := by
    have := h.period (-i) (-k)
    rw [show -(i + n * k) = -i + n * -k by ring, this]
    ring

theorem exists_lift {γ δ : Equiv.Perm (Fin n)} (hn : n % 2 = 1) (hγ : IsCyc γ) (hδ : IsCyc δ)
    (h : ∀ x, OddDist δ x (γ x)) (h1 : ∀ x, γ x ≠ δ x) (o : Fin n) :
    ∃ Φ p, Lift γ δ o Φ p := by
  choose F hF using h
  have hF3 : ∀ x, 3 ≤ F x := by
    intro x
    obtain ⟨-, h2, h3⟩ := hF x
    by_contra hc
    have : F x = 1 := by omega
    rw [this, pow_one] at h3
    exact h1 x h3.symm
  set Φ := cumZ fun i ↦ (F ((γ ^ i) o) : ℤ) with hΦ
  have h0 : Φ 0 = 0 := cumZ_zero _
  have hs : ∀ i, Φ (i + 1) = Φ i + F ((γ ^ i) o) := cumZ_succ _
  have hpar : ∀ i, (Φ i - i) % 2 = 0 := by
    intro i
    induction i using Int.induction_on with
    | zero => simp [h0]
    | succ i ih => have := hs i; have := (hF ((γ ^ (i : ℤ)) o)).2.1; omega
    | pred i ih =>
      have := hs (-i - 1)
      have := (hF ((γ ^ (-(i : ℤ) - 1)) o)).2.1
      rw [show -(i : ℤ) - 1 + 1 = -i by ring] at *
      omega
  have hstep : ∀ i, (δ ^ Φ (i + 1)) o = (γ ^ (i + 1)) o ↔ (δ ^ Φ i) o = (γ ^ i) o := by
    intro i
    have e := (hF ((γ ^ i) o)).2.2
    have e1 : (γ ^ (i + 1)) o = γ ((γ ^ i) o) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    have e2 : (δ ^ Φ (i + 1)) o = (δ ^ F ((γ ^ i) o)) ((δ ^ Φ i) o) := by
      rw [hs, add_comm, zpow_add, zpow_natCast, Equiv.Perm.mul_apply]
    rw [e1, e2, ← e]
    exact (Equiv.injective _).eq_iff
  have hlab : ∀ i, (δ ^ Φ i) o = (γ ^ i) o := by
    intro i
    induction i using Int.induction_on with
    | zero => simp [h0]
    | succ i ih => exact (hstep _).2 ih
    | pred i ih =>
      refine (hstep _).1 ?_
      rw [show -(i : ℤ) - 1 + 1 = -i by ring]
      exact ih
  have hshift : ∀ i, Φ (i + n) = Φ i + Φ n := by
    have hlb : ∀ i : ℤ, (γ ^ (i + n)) o = (γ ^ i) o := fun i ↦ (hγ o _ _).2 ⟨1, by ring⟩
    intro i
    induction i using Int.induction_on with
    | zero => simp [h0]
    | succ i ih =>
      rw [show (i : ℤ) + 1 + n = i + n + 1 by ring, hs, hs, hlb, ih]; ring
    | pred i ih =>
      have a := hs (-(i : ℤ) - 1 + n)
      have b := hs (-(i : ℤ) - 1)
      rw [hlb, show -(i : ℤ) - 1 + n + 1 = -i + n by ring] at a
      rw [show -(i : ℤ) - 1 + 1 = -i by ring] at b
      omega
  have hdvd : (n : ℤ) ∣ Φ n := by
    have := (hδ o (Φ n) 0).1 (by
      rw [hlab, zpow_zero, ← zpow_zero γ]
      exact (hγ o _ _).2 ⟨1, by ring⟩)
    simpa using this
  obtain ⟨d, hd⟩ := hdvd
  have hge : ∀ k : ℕ, 3 * (k : ℤ) ≤ Φ k := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih => have := hs k; have := hF3 ((γ ^ (k : ℤ)) o); push_cast; omega
  have hd3 : 3 ≤ d := by
    have := hge n
    rw [hd] at this
    have hn0 : (0 : ℤ) < n := by omega
    nlinarith
  have hdo : d % 2 = 1 := by
    have h2 := hpar n
    rcases Int.emod_two_eq_zero_or_one d with h | h
    · obtain ⟨e, he⟩ := Int.dvd_of_emod_eq_zero h
      rw [hd, he, show (n : ℤ) * (2 * e) = 2 * (n * e) by ring] at h2
      omega
    · exact h
  obtain ⟨p, hp⟩ : ∃ p : ℕ, d = 2 * p + 1 := ⟨(d / 2).toNat, by omega⟩
  refine ⟨Φ, p, by omega, h0, fun i ↦ ?_, fun i ↦ ?_, hpar, hlab, fun i k ↦ ?_⟩
  · have := hs i; have := hF3 ((γ ^ i) o); omega
  · have := hs i; have := (hF ((γ ^ i) o)).1; omega
  · rw [← hp]
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show i + n * ((k : ℤ) + 1) = i + n * k + n by ring, hshift, ih, hd]; ring
    | pred k ih =>
      have := hshift (i + n * (-(k : ℤ) - 1))
      rw [show i + n * (-(k : ℤ) - 1) + n = i + n * -(k : ℤ) by ring, ih, hd] at this
      linear_combination -this

/-- The enumeration `R i = (i - ψ (φ i)) / 2n` with `χ = -ψ`. -/
theorem exists_enum {α β : Equiv.Perm (Fin n)} {o : Fin n} {φ χ : ℤ → ℤ} {p q m : ℕ}
    (hn : n % 2 = 1) (hα : IsCyc α) (hφ : Lift α β o φ p) (hχ : Lift β α⁻¹ o χ q)
    (hm : 2 * (m : ℤ) = (2 * p + 1) * (2 * q + 1) + 1) :
    ∃ R : ℤ → ℤ, (∀ i, 2 * n * R i = i + χ (φ i)) ∧ StrictMono R ∧
      ∀ i k, R (i + n * k) = R i + m * k := by
  have hn0 : (0 : ℤ) < n := by omega
  have hdiv : ∀ i, ∃ r : ℤ, 2 * n * r = i + χ (φ i) := by
    intro i
    have h1 : (α ^ i) o = (α ^ (-χ (φ i))) o := by
      rw [← hφ.label, ← hχ.label, inv_zpow']
    obtain ⟨c, hc⟩ := (hα o _ _).1 h1
    have h2 := hφ.parity i
    have h3 := hχ.parity (φ i)
    have h4 : i + χ (φ i) = n * c := by rw [← hc]; ring
    rcases Int.emod_two_eq_zero_or_one c with h | h
    · obtain ⟨e, he⟩ := Int.dvd_of_emod_eq_zero h
      exact ⟨e, by rw [h4, he]; ring⟩
    · exfalso
      have h5 : ((n : ℤ) * c) % 2 = 1 := by
        rw [Int.mul_emod, h, show (n : ℤ) % 2 = 1 by omega]; rfl
      omega
  choose R hR using hdiv
  refine ⟨R, hR, strictMono_int_of_lt_succ fun i ↦ ?_, fun i k ↦ ?_⟩
  · have h1 := hχ.strict (hφ.strict (lt_add_one i))
    have h2 := hR i
    have h3 := hR (i + 1)
    by_contra hc
    nlinarith
  · have h1 := hR (i + n * k)
    rw [hφ.period, show φ i + (2 * p + 1) * (n * k) = φ i + n * ((2 * p + 1) * k) by ring,
      hχ.period] at h1
    have h2 := hR i
    have h3 : (2 * n : ℤ) * (R (i + n * k) - (R i + m * k)) = 0 := by
      linear_combination h1 - h2 - n * k * hm
    rcases mul_eq_zero.1 h3 with h | h <;> omega

end Grid
end FrankPermutation
end GraphPuzzles
