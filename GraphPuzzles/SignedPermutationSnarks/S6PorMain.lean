module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# The cost of a portion: (Z3) and (Z4)

The cost of a portion is the number of changes in the sequence `π, ζ(x₁), …, ζ(x_ℓ), π'`. We
describe the Boolean sequences with at most two changes and apply this to a portion.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Por

/-! ## Changes in a Boolean sequence -/

/-- The number of changes among the terms `a 0, …, a n`. -/
def changes (a : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if a i ≠ a (i + 1) then 1 else 0

theorem changes_succ (a : ℕ → Bool) (n : ℕ) :
    changes a (n + 1) = changes a n + if a n ≠ a (n + 1) then 1 else 0 :=
  Finset.sum_range_succ _ _

/-- The parity of the number of changes. -/
theorem changes_parity (a : ℕ → Bool) (n : ℕ) :
    changes a n % 2 = if a 0 = a n then 0 else 1 := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    rw [changes_succ]
    cases h0 : a 0 <;> cases h1 : a n <;> cases h2 : a (n + 1) <;>
      simp [h0, h1] at ih ⊢ <;> omega

/-- No change: the sequence is constant. -/
theorem changes_zero (a : ℕ → Bool) (n : ℕ) (h : changes a n = 0) :
    ∀ i, i ≤ n → a i = a 0 := by
  induction n with
  | zero => intro i hi; rw [Nat.le_zero.mp hi]
  | succ n ih =>
    rw [changes_succ] at h
    have h1 := ih (by omega)
    have h2 : a n = a (n + 1) := by
      by_contra hne
      simp [hne] at h
    intro i hi
    rcases Nat.lt_or_ge n i with h3 | h3
    · obtain rfl : i = n + 1 := by omega
      rw [← h2]; exact h1 n le_rfl
    · exact h1 i h3

/-- One change. -/
theorem changes_one (a : ℕ → Bool) (n : ℕ) (h : changes a n = 1) :
    ∃ k, k < n ∧ ∀ i, i ≤ n → (a i = a 0 ↔ i ≤ k) := by
  induction n with
  | zero => simp [changes] at h
  | succ n ih =>
    rw [changes_succ] at h
    by_cases h2 : a n = a (n + 1)
    · obtain ⟨k, hk, H⟩ := ih (by simpa [h2] using h)
      refine ⟨k, by omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_ge n i with h3 | h3
      · obtain rfl : i = n + 1 := by omega
        rw [← h2, H n le_rfl]; omega
      · exact H i h3
    · have H := changes_zero a n (by simpa [h2] using h)
      refine ⟨n, by omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_ge n i with h3 | h3
      · obtain rfl : i = n + 1 := by omega
        rw [← H n le_rfl]
        exact ⟨fun h4 ↦ absurd h4.symm h2, fun h4 ↦ by omega⟩
      · exact ⟨fun _ ↦ h3, fun _ ↦ H i h3⟩

/-- Two changes. -/
theorem changes_two (a : ℕ → Bool) (n : ℕ) (h : changes a n = 2) :
    ∃ k k', k < k' ∧ k' < n ∧ ∀ i, i ≤ n → (a i ≠ a 0 ↔ k < i ∧ i ≤ k') := by
  induction n with
  | zero => simp [changes] at h
  | succ n ih =>
    rw [changes_succ] at h
    by_cases h2 : a n = a (n + 1)
    · obtain ⟨k, k', hk, hk', H⟩ := ih (by simpa [h2] using h)
      refine ⟨k, k', hk, by omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_ge n i with h3 | h3
      · obtain rfl : i = n + 1 := by omega
        rw [← h2, H n le_rfl]; omega
      · exact H i h3
    · obtain ⟨k, hk, H⟩ := changes_one a n (by simpa [h2] using h)
      refine ⟨k, n, hk, by omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_ge n i with h3 | h3
      · obtain rfl : i = n + 1 := by omega
        have h4 : ¬ a n = a 0 := by rw [H n le_rfl]; omega
        have h5 : a (n + 1) = a 0 := by
          revert h2 h4
          cases a n <;> cases a (n + 1) <;> cases a 0 <;> simp
        simp [h5]
      · rw [Ne, H i h3]; omega

/-! ## The sequence of a portion -/

variable {ι : Type} [DecidableEq ι]

/-- The sequence `π, ζ(x₁), …, ζ(x_ℓ), π'` of the portion at the ranks `p, …, q - 1`. -/
def seq (R : S6Row ι) (ζ : ι → Bool) (p q i : ℕ) : Bool :=
  if i = 0 then R.pref p else if p + i ≤ q then R.valAt ζ (p + i - 1) else R.pref q

/-- The cost of a portion is the number of changes in its sequence. -/
theorem cost_eq (R : S6Row ι) (ζ : ι → Bool) (p q : ℕ) (h : R.IsPortion p q) :
    R.cost ζ p q = changes (seq R ζ p q) (q - p + 1) := by
  obtain ⟨hpq, -, hord, hi, hf⟩ := h
  have hoq : R.ord q = false := by
    simp only [S6Row.isFin, Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact hf.2
  have hiq : R.isInit q = false := by simp [S6Row.isInit, hoq]
  have hpin : R.isInner p = false := by
    simp only [S6Row.isInit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hi
    rcases hi.2 with h0 | h0 <;> simp [S6Row.isInner, h0]
  have hqin : R.isInner q = false := by simp [S6Row.isInner, hoq]
  have e : Finset.Icc p q = Finset.Ico p (q + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [S6Row.cost, changes, e, Finset.sum_Ico_eq_sum_range,
    show q + 1 - p = q - p + 1 by omega]
  refine Finset.sum_congr rfl fun i hir ↦ ?_
  have hir := Finset.mem_range.mp hir
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have h1 : p + 1 ≤ q := hpq
    simp [S6Row.gapCost, hpin, S6Row.isTip, S6Row.tipRank, hi, seq, h1]
  · have h0' : i ≠ 0 := by omega
    rcases Nat.lt_or_ge (p + i) q with h1 | h1
    · have hin : R.isInner (p + i) = true := by
        simp [S6Row.isInner, hord (p + i) (by omega) h1, hord (p + i - 1) (by omega) (by omega)]
        omega
      have h2 : p + (i + 1) ≤ q := by omega
      simp [S6Row.gapCost, hin, seq, h0', h1.le, h2]
    · obtain rfl : q = p + i := by omega
      simp [S6Row.gapCost, hqin, S6Row.isTip, S6Row.tipRank, hiq, hf, seq, h0', ne_comm]

/-- **(Z3), (Z4).** -/
theorem s6PortionStatement : S6PortionStatement := by
  intro ι _ R ζ p q h hpq
  rw [cost_eq R ζ p q h]
  have hs0 : seq R ζ p q 0 = R.pref p := by simp [seq]
  have hsn : seq R ζ p q (q - p + 1) = R.pref q := by
    have : ¬ p + (q - p + 1) ≤ q := by omega
    simp [seq, this]
  have hsj : ∀ j i, p ≤ j → j < q → R.l[j]? = some i → seq R ζ p q (j + 1 - p) = ζ i := by
    intro j i h1 h2 h3
    have h4 : ¬ j + 1 - p = 0 := by omega
    have h5 : p + (j + 1 - p) ≤ q := by omega
    have h6 : p + (j + 1 - p) - 1 = j := by omega
    simp only [seq, h4, h5, h6, ↓reduceIte, S6Row.valAt, h3, Option.map_some, Option.getD_some]
  have hpar := changes_parity (seq R ζ p q) (q - p + 1)
  rw [hs0, hsn] at hpar
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · simp only [hne, ↓reduceIte] at hpar
    refine ⟨by omega, fun h1 ↦ ?_⟩
    obtain ⟨k, hk, H⟩ := changes_one _ _ h1
    refine ⟨p + k, by omega, by omega, fun j i h2 h3 h4 ↦ ?_⟩
    have h5 := H (j + 1 - p) (by omega)
    rw [hs0, hsj j i h2 h3 h4] at h5
    split_ifs with h6
    · exact h5.mpr (by omega)
    · have h7 : ζ i ≠ R.pref p := fun h8 ↦ h6 (by have := h5.mp h8; omega)
      revert h7 hne
      cases ζ i <;> cases R.pref p <;> cases R.pref q <;> simp
  · simp only [heq, ↓reduceIte] at hpar
    refine ⟨fun h1 j i h2 h3 h4 ↦ ?_, fun h1 ↦ by omega, fun h1 ↦ ?_⟩
    · have h5 := changes_zero _ _ h1 (j + 1 - p) (by omega)
      rwa [hs0, hsj j i h2 h3 h4] at h5
    · obtain ⟨k, k', hk, hk', H⟩ := changes_two _ _ h1
      refine ⟨p + k, p + k', by omega, by omega, by omega, fun j i h2 h3 h4 ↦ ?_⟩
      have h5 := H (j + 1 - p) (by omega)
      rw [hs0, hsj j i h2 h3 h4] at h5
      rw [h5]; omega

end S6Por
end SignedPermutationSnarks
end GraphPuzzles
