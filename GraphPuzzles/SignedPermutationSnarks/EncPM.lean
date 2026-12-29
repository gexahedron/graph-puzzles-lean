module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Lemma 4.1: currents from a perfect matching
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Enc

variable {ι : Type} [DecidableEq ι]

/-- The end `j` of a row of length `m` is selected by the bits `c`, `c'`. -/
def EndSel (m : ℕ) (c c' : Bool) (j : ℕ) : Prop := (j = 0 ∧ c = true) ∨ (j = m - 1 ∧ c' = true)

/-- The bits `c_0, …, c_m` along one row. `g j j'` says that the matching maps the row vertex
`j` to the row vertex `j'`. -/
theorem row_bits (m : ℕ) (hm : 2 ≤ m) (c c' : Bool) (g : ℕ → ℕ → Prop)
    (hfun : ∀ j a b, g j a → g j b → a = b)
    (hg : ∀ j, j < m → ¬ EndSel m c c' j → ∀ j', g j j' →
      (j' = j + 1 ∨ j = j' + 1) ∧ j' < m ∧ ¬ EndSel m c c' j' ∧ g j' j) :
    ∃ s : ℕ → Bool, s 0 = c ∧ s m = c' ∧ ∀ j, j < m →
      ¬ (s j = true ∧ s (j + 1) = true) ∧
      ((s j = true ∨ s (j + 1) = true) ↔ (EndSel m c c' j ∨ ∃ j', g j j')) := by
  classical
  let s : ℕ → Bool := fun j ↦ if j = 0 then c else if j = m then c' else
    decide (¬ EndSel m c c' (j - 1) ∧ g (j - 1) j)
  have s0 : s 0 = c := by simp [s]
  have sm : s m = c' := by
    have : m ≠ 0 := by omega
    simp [s, this]
  have sj : ∀ j, j + 1 < m → (s (j + 1) = true ↔ ¬ EndSel m c c' j ∧ g j (j + 1)) := by
    intro j hj
    have : j + 1 ≠ m := by omega
    simp [s, this]
  refine ⟨s, s0, sm, fun j hj ↦ ?_⟩
  have left : s j = true ↔ (j = 0 ∧ c = true) ∨
      (∃ i, j = i + 1 ∧ ¬ EndSel m c c' j ∧ g j i) := by
    rcases j with _ | i
    · simp [s0]
    · rw [sj i hj]
      constructor
      · rintro ⟨h1, h2⟩
        have := hg i (by omega) h1 _ h2
        exact .inr ⟨i, rfl, this.2.2.1, this.2.2.2⟩
      · rintro (h | ⟨i', h, h1, h2⟩)
        · omega
        · obtain rfl : i = i' := by omega
          have := hg _ hj h1 _ h2
          exact ⟨this.2.2.1, this.2.2.2⟩
  have right : s (j + 1) = true ↔ (j = m - 1 ∧ c' = true) ∨
      (¬ EndSel m c c' j ∧ g j (j + 1)) := by
    by_cases h : j + 1 = m
    · rw [h, sm]
      constructor
      · intro h'; exact .inl ⟨by omega, h'⟩
      · rintro (h' | ⟨h1, h2⟩)
        · exact h'.2
        · have := hg j hj h1 _ h2
          omega
    · rw [sj j (by omega)]
      constructor
      · exact .inr
      · rintro (h' | h')
        · omega
        · exact h'
  rw [left, right]
  constructor
  · rintro ⟨h1 | ⟨i, hi, h1, h1'⟩, h2 | ⟨h2, h2'⟩⟩
    · omega
    · exact h2 (.inl h1)
    · exact h1 (.inr h2)
    · have := hfun _ _ _ h1' h2'
      omega
  · constructor
    · rintro ((h | ⟨i, -, -, h⟩) | (h | ⟨-, h⟩))
      · exact .inl (.inl h)
      · exact .inr ⟨_, h⟩
      · exact .inl (.inr h)
      · exact .inr ⟨_, h⟩
    · intro h
      by_cases hs : EndSel m c c' j
      · rcases hs with h | h
        · exact .inl (.inl h)
        · exact .inr (.inl h)
      · obtain ⟨j', h'⟩ := h.resolve_left hs
        rcases (hg j hj hs j' h').1 with rfl | hj'
        · exact .inr (.inr ⟨hs, h'⟩)
        · exact .inl (.inr ⟨j', hj', hs, h'⟩)

/-! ### Neighbours in the matching graph -/

theorem rkA_inj (T : Strip ι) {i i' : ι} (hi : i ∈ T.α) (h : T.rkA i = T.rkA i') : i = i' :=
  (List.idxOf_inj hi).mp h

theorem rkB_inj (T : Strip ι) {i i' : ι} (hi : i ∈ T.α) (h : T.rkB i = T.rkB i') : i = i' :=
  (List.idxOf_inj (T.perm.mem_iff.mp hi)).mp h

theorem madj_u (T : Strip ι) (t : ι → Bool) {j : ℕ} {b : MV ι} (h : T.MAdj t (.u j) b) :
    (∃ j', b = .u j' ∧ (j' = j + 1 ∨ j = j' + 1)) ∨
      ∃ i ∈ T.α, T.rkA i = j ∧ ((t i = false ∧ b = .v (T.rkB i)) ∨ (t i = true ∧ b = .w i)) := by
  generalize ha : MV.u j = a at h
  rcases h with h | h <;> cases h <;> cases ha
  · exact .inl ⟨_, rfl, .inl rfl⟩
  · rename_i i hi ht; exact .inr ⟨i, hi, rfl, .inl ⟨ht, rfl⟩⟩
  · rename_i i hi ht; exact .inr ⟨i, hi, rfl, .inr ⟨ht, rfl⟩⟩
  · exact .inl ⟨_, rfl, .inr rfl⟩

theorem madj_v (T : Strip ι) (t : ι → Bool) {j : ℕ} {b : MV ι} (h : T.MAdj t (.v j) b) :
    (∃ j', b = .v j' ∧ (j' = j + 1 ∨ j = j' + 1)) ∨
      ∃ i ∈ T.α, T.rkB i = j ∧ ((t i = false ∧ b = .u (T.rkA i)) ∨ (t i = true ∧ b = .w i)) := by
  generalize ha : MV.v j = a at h
  rcases h with h | h <;> cases h <;> cases ha
  · exact .inl ⟨_, rfl, .inl rfl⟩
  · exact .inl ⟨_, rfl, .inr rfl⟩
  · rename_i i hi ht; exact .inr ⟨i, hi, rfl, .inl ⟨ht, rfl⟩⟩
  · rename_i i hi ht; exact .inr ⟨i, hi, rfl, .inr ⟨ht, rfl⟩⟩

theorem madj_w (T : Strip ι) (t : ι → Bool) {i : ι} {b : MV ι} (h : T.MAdj t (.w i) b) :
    b = .u (T.rkA i) ∨ b = .v (T.rkB i) := by
  generalize ha : MV.w i = a at h
  rcases h with h | h <;> cases h <;> cases ha
  · exact .inr rfl
  · exact .inl rfl

/-! ### Arithmetic in `𝔽₅` -/

theorem hh_ne (j : ℕ) (c : Bool) : hh j c ≠ 0 := by
  unfold hh
  rcases neg_one_pow_eq_or (ZMod 5) j with h | h <;> rw [h] <;> cases c <;> decide

/-- Equation (4.2). -/
theorem hh_incr (j : ℕ) (a b : Bool) (h : ¬ (a = true ∧ b = true)) :
    hh (j + 1) b - hh j a = (-1) ^ (j + a.toNat + b.toNat) := by
  unfold hh
  rw [pow_succ _ j, pow_add _ (j + a.toNat), pow_add _ j a.toNat]
  rcases neg_one_pow_eq_or (ZMod 5) j with h' | h' <;> rw [h'] <;> cases a <;> cases b <;>
    first | (exact absurd ⟨rfl, rfl⟩ h) | decide

theorem pow_even {a b : ℕ} (h : Even (a + b)) : (-1 : ZMod 5) ^ a = (-1) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · rw [ha.neg_one_pow, ((Nat.even_add.mp h).mp ha).neg_one_pow]
  · have hb : Odd b := by
      rw [← Nat.not_even_iff_odd] at ha ⊢
      exact fun hb ↦ ha ((Nat.even_add.mp h).mpr hb)
    rw [ha.neg_one_pow, hb.neg_one_pow]

theorem pow_odd {a b : ℕ} (h : Odd (a + b)) : (-1 : ZMod 5) ^ a = -(-1) ^ b := by
  have : Even (a + (b + 1)) := by rw [← add_assoc]; exact h.add_one
  rw [pow_even this, pow_succ]; ring

theorem sg_ne {a b : ℤˣ} (h : a ≠ b) : sg a = -sg b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · exact absurd rfl h
  · decide
  · decide
  · exact absurd rfl h

theorem sg_ne_zero (a : ℤˣ) : sg a ≠ 0 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> decide

end Enc
end SignedPermutationSnarks
end GraphPuzzles
