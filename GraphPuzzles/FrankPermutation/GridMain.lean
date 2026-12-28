module

public import GraphPuzzles.FrankPermutation.GridLift

@[expose] public section

/-!
# Lemma 8.2 of *Graph Puzzles IV.9*: existence of the grid
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Grid

variable {n : ℕ}

/-- The length of the step from a label to the next one is well defined, and the lengths of one
rim have sum `m`. -/
theorem exists_len {γ : Equiv.Perm (Fin n)} (hn : 1 ≤ n) (hγ : IsCyc γ) (o : Fin n) {R : ℤ → ℤ}
    {m b : ℕ} (hs : StrictMono R) (hp : ∀ i k, R (i + n * k) = R i + m * k)
    (hb : ∀ i, R (i + 1) ≤ R i + b) :
    ∃ l : Fin n → ℕ, (∀ i, R (i + 1) = R i + l ((γ ^ i) o)) ∧ (∀ x, 1 ≤ l x) ∧ (∀ x, l x ≤ b) ∧
      ∑ x, l x = m := by
  have hinj : Function.Injective fun k : Fin n ↦ (γ ^ ((k : ℕ) : ℤ)) o := by
    intro a c h
    obtain ⟨e, he⟩ := (hγ o _ _).1 h
    have h1 := a.2
    have h2 := c.2
    have h3 : e = 0 := by
      have hn0 : (0 : ℤ) < n := by omega
      have h4 : (n : ℤ) * e < n * 1 := by omega
      have h5 : (n : ℤ) * (-1) < n * e := by omega
      have := lt_of_mul_lt_mul_left h4 hn0.le
      have := lt_of_mul_lt_mul_left h5 hn0.le
      omega
    rw [h3] at he
    ext
    omega
  have hbij := Finite.injective_iff_bijective.1 hinj
  choose f hf using hbij.2
  have hl : ∀ i, R (i + 1) = R i + ((R ((f ((γ ^ i) o) : ℕ) + 1) - R (f ((γ ^ i) o) : ℕ)).toNat : ℤ)
      := by
    intro i
    obtain ⟨e, he⟩ := (hγ o _ _).1 (hf ((γ ^ i) o))
    have h1 := hs (lt_add_one ((f ((γ ^ i) o) : ℕ) : ℤ))
    have h2 := hp i e
    have h3 := hp (i + 1) e
    rw [show i + n * e = ((f ((γ ^ i) o) : ℕ) : ℤ) by omega] at h2
    rw [show i + 1 + n * e = ((f ((γ ^ i) o) : ℕ) : ℤ) + 1 by omega] at h3
    omega
  refine ⟨fun x ↦ (R ((f x : ℕ) + 1) - R (f x : ℕ)).toNat, hl, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · have := hs (lt_add_one ((f x : ℕ) : ℤ))
    show 1 ≤ (R ((f x : ℕ) + 1) - R (f x : ℕ)).toNat
    omega
  · have := hb (f x : ℕ)
    show (R ((f x : ℕ) + 1) - R (f x : ℕ)).toNat ≤ b
    omega
  · rw [← (Equiv.ofBijective _ hbij).sum_comp]
    set l : Fin n → ℕ := fun x ↦ (R ((f x : ℕ) + 1) - R (f x : ℕ)).toNat
    show ∑ k : Fin n, l ((γ ^ ((k : ℕ) : ℤ)) o) = m
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ l ((γ ^ (k : ℤ)) o)) n]
    have key : ∀ k : ℕ, ((∑ i ∈ Finset.range k, l ((γ ^ (i : ℤ)) o) : ℕ) : ℤ) = R k - R 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.cast_add, ih]
        have : R ((k : ℤ) + 1) = R k + l ((γ ^ (k : ℤ)) o) := hl k
        push_cast
        omega
    have h1 := key n
    have h2 := hp 0 1
    rw [mul_one, zero_add] at h2
    omega

/-- **Lemma 8.2** (`bm:lem:grid`): existence of the grid. -/
theorem gridStatement : GridStatement := by
  intro n α β hn h3 hα hβ hc hN
  have o : Fin n := ⟨0, by omega⟩
  have hn0 : (0 : ℤ) < n := by omega
  have hαi : IsCyc α⁻¹ := by
    intro o i j
    rw [inv_zpow', inv_zpow', hα o, ← dvd_neg]
    ring_nf
  obtain ⟨φ, p, hφ⟩ := exists_lift hn hα hβ (fun x ↦ (hN x).1) (fun x ↦ (hc x).1) o
  obtain ⟨χ, q, hχ⟩ := exists_lift hn hβ hαi (fun x ↦ (hN x).2) (fun x h ↦ (hc (α⁻¹ x)).2 (by
    simpa using h)) o
  have hp1 := hφ.one_le
  have hq1 := hχ.one_le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * p * q + p + q + 1 := ⟨_, rfl⟩
  have hmZ : (m : ℤ) = 2 * p * q + p + q + 1 := by rw [hm]; push_cast; ring
  obtain ⟨R, hR, hRs, hRp⟩ := exists_enum hn hα hφ hχ (m := m) (by rw [hmZ]; ring)
  obtain ⟨S, hS', hSs, hSp⟩ := exists_enum hn hβ hχ hφ.neg (m := m) (by rw [hmZ]; ring)
  have hS : ∀ j, 2 * n * S j = j - φ (-χ j) := fun j ↦ by rw [hS']; ring
  -- the equations (`bm:eq:lift`)
  have hSφ : ∀ i, S (φ i) = (2 * p + 1) * R i := by
    intro i
    have h1 := hS (φ i)
    rw [show -χ (φ i) = i + n * (-2 * R i) by linear_combination hR i, hφ.period] at h1
    have h2 : (2 * n : ℤ) * (S (φ i) - (2 * p + 1) * R i) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h | h <;> omega
  have hRχ : ∀ j, R (-χ j) = -((2 * q + 1) * S j) := by
    intro j
    have h1 := hR (-χ j)
    rw [show φ (-χ j) = j + n * (-2 * S j) by linear_combination hS j, hχ.period] at h1
    have h2 : (2 * n : ℤ) * (R (-χ j) + (2 * q + 1) * S j) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h | h <;> omega
  -- the bounds for the lengths
  have hRb : ∀ i, R (i + 1) ≤ R i + q := by
    intro i
    have h1 := hSs (hφ.upper i)
    have h2 := hSp (φ i) 1
    rw [mul_one, mul_one] at h2
    rw [h2, hSφ, hSφ, hmZ] at h1
    by_contra hcon
    have h4 : R i + q + 1 ≤ R (i + 1) := by omega
    nlinarith
  have hSb : ∀ j, S (j + 1) ≤ S j + p := by
    intro j
    have h1 : R (-χ j) < R (-χ (j + 1) + n * 1) := hRs (by have := hχ.upper j; omega)
    rw [hRp, hRχ, hRχ, hmZ] at h1
    by_contra hcon
    have h4 : S j + p + 1 ≤ S (j + 1) := by omega
    nlinarith
  obtain ⟨hl, hl1, hl2, hl3, hl4⟩ := exists_len (by omega) hα o hRs hRp hRb
  obtain ⟨vl, vl1, vl2, vl3, vl4⟩ := exists_len (by omega) hβ o hSs hSp hSb
  -- the two projections
  have hfwd : ∀ i y : ℤ, S (φ i + n * (2 * y)) = (2 * p + 1) * R i + m * (2 * y) := by
    intro i y
    rw [hSp, hSφ]
  have hbwd : ∀ j x : ℤ, R (-χ j + n * (2 * x)) = -((2 * q + 1) * S j) + m * (2 * x) := by
    intro j x
    rw [hRp, hRχ]
  refine ⟨⟨α, β, hl, vl, p, q⟩, rfl, rfl, hn,
    ⟨hp1, hq1, hα, hβ, hl2, hl3, vl2, vl3, hl4.trans hm, vl4.trans hm⟩, fun o' ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℤ, (α ^ i₀) o = o' := by
    have hinj : Function.Injective fun k : Fin n ↦ (α ^ ((k : ℕ) : ℤ)) o := by
      intro a c h
      have h1 := (hα o _ _).1 h
      have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by
        have := a.2; have := c.2; rw [abs_lt]; constructor <;> omega)
      ext
      omega
    obtain ⟨k, hk⟩ := (Finite.injective_iff_bijective.1 hinj).2 o'
    exact ⟨_, hk⟩
  have hj₀ : (β ^ φ i₀) o = o' := (hφ.label i₀).trans hi₀
  have hαt : ∀ i : ℤ, (α ^ i) o' = (α ^ (i + i₀)) o := fun i ↦ by
    rw [zpow_add, Equiv.Perm.mul_apply, hi₀]
  have hβt : ∀ j : ℤ, (β ^ j) o' = (β ^ (j + φ i₀)) o := fun j ↦ by
    rw [zpow_add, Equiv.Perm.mul_apply, hj₀]
  have hSi := hSφ i₀
  have hmm : (2 : ℤ) * m = (2 * p + 1) * (2 * q + 1) + 1 := by rw [hmZ]; ring
  refine ⟨fun i ↦ R (i + i₀) - R i₀, fun j ↦ S (j + φ i₀) - S (φ i₀), ?_⟩
  have hsol : ∀ x y i : ℤ, R (i + i₀) - R i₀ = x - (2 * q + 1) * y →
      S (φ (i + i₀) + n * (2 * y)) - S (φ i₀) = (2 * p + 1) * x + y := by
    intro x y i h
    rw [hfwd, hSi]
    linear_combination (2 * p + 1 : ℤ) * h + y * hmm
  constructor
  · simp
  · simp
  · intro i
    show R (i + 1 + i₀) - R i₀ = R (i + i₀) - R i₀ + hl ((α ^ i) o')
    rw [hαt, show i + 1 + i₀ = i + i₀ + 1 by ring, hl1]; ring
  · intro j
    show S (j + 1 + φ i₀) - S (φ i₀) = S (j + φ i₀) - S (φ i₀) + vl ((β ^ j) o')
    rw [hβt, show j + 1 + φ i₀ = j + φ i₀ + 1 by ring, vl1]; ring
  · intro i
    show R (i + n + i₀) - R i₀ = R (i + i₀) - R i₀ + (2 * p * q + p + q + 1 : ℕ)
    rw [← hm, show i + n + i₀ = i + i₀ + n * 1 by ring, hRp]; ring
  · intro j
    show S (j + n + φ i₀) - S (φ i₀) = S (j + φ i₀) - S (φ i₀) + (2 * p * q + p + q + 1 : ℕ)
    rw [← hm, show j + n + φ i₀ = j + φ i₀ + n * 1 by ring, hSp]; ring
  · intro x y
    show (∃ i, R (i + i₀) - R i₀ = x - (2 * q + 1) * y) ↔
      ∃ j, S (j + φ i₀) - S (φ i₀) = (2 * p + 1) * x + y
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨φ (i + i₀) + n * (2 * y) - φ i₀, by rw [sub_add_cancel]; exact hsol x y i hi⟩
    · rintro ⟨j, hj⟩
      have h1 : R i₀ = -((2 * q + 1) * S (φ i₀)) + m * (2 * R i₀) := by
        rw [hSi]; linear_combination -R i₀ * hmm
      refine ⟨-χ (j + φ i₀) + n * (2 * (x + R i₀)) - i₀, ?_⟩
      rw [sub_add_cancel, hbwd]
      linear_combination -(2 * q + 1 : ℤ) * hj - h1 + x * hmm
  · intro x y i j hi hj
    have h1 := hsol x y i hi
    have h2 : j + φ i₀ = φ (i + i₀) + n * (2 * y) := by
      apply hSs.injective
      have hj' : S (j + φ i₀) - S (φ i₀) = (2 * p + 1) * x + y := hj
      omega
    refine ⟨?_, ?_⟩
    · show (α ^ i) o' = (β ^ j) o'
      rw [hαt, hβt, h2, ← hφ.label]
      exact (hβ o _ _).2 ⟨-(2 * y), by ring⟩
    · have h3 := hφ.parity (i + i₀)
      have h4 := hφ.parity i₀
      rw [show (n : ℤ) * (2 * y) = 2 * (n * y) by ring] at h2
      rw [Int.even_iff]
      omega

end Grid
end FrankPermutation
end GraphPuzzles
