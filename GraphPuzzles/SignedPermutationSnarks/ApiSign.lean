module

public import GraphPuzzles.SignedPermutationSnarks.Defs
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Basic lemmas: signs, the function `h_j(c)`, jumps
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## `sg` -/

@[simp] theorem sg_one : sg 1 = 1 := by simp [sg]

@[simp] theorem sg_neg_one : sg (-1) = -1 := by simp [sg]

theorem sg_mul (a b : ℤˣ) : sg (a * b) = sg a * sg b := by simp [sg]

theorem sg_neg (u : ℤˣ) : sg (-u) = -sg u := by simp [sg]

theorem sg_pow (u : ℤˣ) (n : ℕ) : sg (u ^ n) = sg u ^ n := by simp [sg]

theorem unit_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

theorem sg_cases (u : ℤˣ) : sg u = 1 ∨ sg u = -1 := by
  rcases unit_cases u with rfl | rfl <;> simp

@[simp] theorem sg_mul_self (u : ℤˣ) : sg u * sg u = 1 := by
  rcases unit_cases u with rfl | rfl <;> simp

theorem sg_mul_sg_mul (u : ℤˣ) (a : ZMod 5) : sg u * (sg u * a) = a := by
  rw [← mul_assoc, sg_mul_self, one_mul]

@[simp] theorem sg_ne_zero (u : ℤˣ) : sg u ≠ 0 := by
  rcases unit_cases u with rfl | rfl <;> decide

theorem sg_injective : Function.Injective sg := by
  intro a b h
  rcases unit_cases a with rfl | rfl <;> rcases unit_cases b with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem sg_inj {a b : ℤˣ} : sg a = sg b ↔ a = b := sg_injective.eq_iff

theorem sg_mul_ne_zero {u : ℤˣ} {a : ZMod 5} (h : a ≠ 0) : sg u * a ≠ 0 := by
  rcases sg_cases u with e | e <;> rw [e] <;> revert a <;> decide

theorem sg_mul_eq_zero {u : ℤˣ} {a : ZMod 5} : sg u * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra h'
    exact sg_mul_ne_zero h' h
  · rintro rfl
    simp

/-- Solve `a = ε b` for `b`. -/
theorem eq_sg_mul_comm {u : ℤˣ} {a b : ZMod 5} : a = sg u * b ↔ b = sg u * a := by
  constructor <;> rintro rfl <;> rw [sg_mul_sg_mul]

theorem unit_ne_iff (u v : ℤˣ) : u ≠ v ↔ u = -v := by
  rcases unit_cases u with rfl | rfl <;> rcases unit_cases v with rfl | rfl <;> decide

theorem unit_ne_one_iff (u : ℤˣ) : u ≠ 1 ↔ u = -1 := unit_ne_iff u 1

theorem unit_ne_neg_one_iff (u : ℤˣ) : u ≠ -1 ↔ u = 1 := by
  rw [unit_ne_iff, neg_neg]

theorem unit_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases unit_cases u with rfl | rfl <;> decide

theorem unit_ne_neg_self (u : ℤˣ) : u ≠ -u := by
  rcases unit_cases u with rfl | rfl <;> decide

/-! ## `hh` -/

theorem hh_even_false {j : ℕ} (h : Even j) : hh j false = 2 := by
  rw [hh, h.neg_one_pow]; decide

theorem hh_odd_false {j : ℕ} (h : Odd j) : hh j false = 3 := by
  rw [hh, h.neg_one_pow]; decide

theorem hh_even_true {j : ℕ} (h : Even j) : hh j true = 4 := by
  rw [hh, h.neg_one_pow]; decide

theorem hh_odd_true {j : ℕ} (h : Odd j) : hh j true = 1 := by
  rw [hh, h.neg_one_pow]; decide

@[simp] theorem hh_zero_false : hh 0 false = 2 := hh_even_false Even.zero

@[simp] theorem hh_zero_true : hh 0 true = 4 := hh_even_true Even.zero

theorem hh_ne_zero (j : ℕ) (c : Bool) : hh j c ≠ 0 := by
  rcases Nat.even_or_odd j with h | h <;> cases c <;>
    simp only [hh_even_false, hh_even_true, hh_odd_false, hh_odd_true, h] <;> decide

theorem hh_succ (j : ℕ) (c : Bool) : hh (j + 1) c = -hh j c := by
  simp only [hh, pow_succ]; ring

theorem hh_congr {j j' : ℕ} (h : j % 2 = j' % 2) (c : Bool) : hh j c = hh j' c := by
  rw [hh, hh, neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- Equation (4.2) of the paper. -/
theorem hh_step (j : ℕ) {c c' : Bool} (h : ¬ (c = true ∧ c' = true)) :
    hh (j + 1) c' - hh j c = (-1) ^ (j + c.toNat + c'.toNat) := by
  rcases Nat.even_or_odd j with e | e <;> cases c <;> cases c' <;>
    simp only [hh, pow_add, e.neg_one_pow] <;> first | decide | simp at h

/-- Equation (4.2) with the right-hand side written as the image of a sign. -/
theorem hh_step_sg (j : ℕ) {c c' : Bool} (h : ¬ (c = true ∧ c' = true)) :
    hh (j + 1) c' - hh j c = sg ((-1) ^ (j + c.toNat + c'.toNat)) := by
  rw [hh_step j h, sg_pow, sg_neg_one]

theorem hh_step_ne {j : ℕ} {c c' : Bool} (h : ¬ (c = true ∧ c' = true)) :
    hh (j + 1) c' ≠ hh j c := by
  rw [← sub_ne_zero, hh_step_sg j h]
  exact sg_ne_zero _

/-! ## Powers of `-1` -/

theorem neg_one_pow_eq_iff (m n : ℕ) :
    ((-1 : ZMod 5) ^ m = (-1) ^ n) ↔ (Even m ↔ Even n) := by
  rcases Nat.even_or_odd m with h | h <;> rcases Nat.even_or_odd n with h' | h' <;>
    simp only [h.neg_one_pow, h'.neg_one_pow, h, h', Nat.not_even_iff_odd.mpr] <;> decide

/-! ## Jumps -/

theorem isJump_iff (τ : ℤˣ) (a a' b b' : ZMod 5) :
    IsJump τ a a' b b' ↔ a ≠ 0 ∧ a' ≠ 0 ∧ b ≠ 0 ∧ b' ≠ 0 ∧ a' ≠ a ∧ b' - b = sg τ * (a' - a) :=
  Iff.rfl

theorem IsJump.ne_right {τ : ℤˣ} {a a' b b' : ZMod 5} (h : IsJump τ a a' b b') : b' ≠ b := by
  obtain ⟨-, -, -, -, h1, h2⟩ := h
  rw [← sub_ne_zero, h2]
  exact sg_mul_ne_zero (sub_ne_zero.mpr h1)

theorem IsJump.swap {τ : ℤˣ} {a a' b b' : ZMod 5} (h : IsJump τ a a' b b') :
    IsJump τ b b' a a' :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.ne_right, by rw [h.2.2.2.2.2, sg_mul_sg_mul]⟩

theorem IsJump.symm {τ : ℤˣ} {a a' b b' : ZMod 5} (h : IsJump τ a a' b b') :
    IsJump τ a' a b' b :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm, by
    rw [← neg_sub b' b, h.2.2.2.2.2]; ring⟩

end SignedPermutationSnarks
end GraphPuzzles
