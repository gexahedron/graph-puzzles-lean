module

public import GraphPuzzles.Core.Tactics
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Logic.Relation
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Two involutions: the orbit of a fixed point

For two involutions `a`, `b` of a finite type without a common fixed point, the orbit of a point
fixed by one of them contains exactly one other such point.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Ext

variable {X : Type*}

/-- Reachability by the two maps. -/
def Reach (a b : Equiv.Perm X) : X → X → Prop :=
  Relation.ReflTransGen fun v w ↦ w = a v ∨ w = b v

theorem Reach.swap {a b : Equiv.Perm X} {x y : X} (h : Reach a b x y) : Reach b a x y :=
  Relation.ReflTransGen.mono (fun _ _ h ↦ Or.symm h) _ _ h

section

variable {a b : Equiv.Perm X} (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)
include ha hb

theorem b_zpow {x : X} (hx : b x = x) (k : ℤ) : b (((a * b) ^ k) x) = ((a * b) ^ (-k)) x := by
  have ha' : a⁻¹ = a := by ext y; rw [Equiv.Perm.inv_eq_iff_eq]; exact (ha y).symm
  have hb' : b⁻¹ = b := by ext y; rw [Equiv.Perm.inv_eq_iff_eq]; exact (hb y).symm
  have h : SemiconjBy b (a * b) (a * b)⁻¹ := by
    rw [mul_inv_rev, ha', hb', SemiconjBy, mul_assoc]
  have h2 := congrArg (fun p : Equiv.Perm X ↦ p x) (h.zpow_right k).eq
  rw [zpow_neg, ← inv_zpow]
  simpa only [Equiv.Perm.mul_apply, hx] using h2

theorem a_zpow {x : X} (hx : b x = x) (k : ℤ) : a (((a * b) ^ k) x) = ((a * b) ^ (1 - k)) x := by
  have h := b_zpow ha hb hx (k)
  have h2 : ((a * b) ^ (1 - k)) x = a (b (((a * b) ^ (-k)) x)) := by
    rw [sub_eq_add_neg, zpow_add, zpow_one]; rfl
  rw [h2, ← h, hb]

theorem reach_zpow {x y : X} (hx : b x = x) (h : Reach a b x y) : ∃ k : ℤ, y = ((a * b) ^ k) x := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ h ih =>
    obtain ⟨k, rfl⟩ := ih
    rcases h with rfl | rfl
    · exact ⟨1 - k, a_zpow ha hb hx k⟩
    · exact ⟨-k, b_zpow ha hb hx k⟩

omit ha hb in
theorem reach_pow (x : X) (k : ℕ) : Reach a b x (((a * b) ^ k) x) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (ih.tail (Or.inr rfl)).tail (Or.inl rfl)

theorem exists_other_of_b [Finite X] (hab : ∀ x, ¬(a x = x ∧ b x = x)) {x : X} (hx : b x = x) :
    ∃ y, y ≠ x ∧ (a y = y ∨ b y = y) ∧ Reach a b x y ∧
      ∀ z, Reach a b x z → (a z = z ∨ b z = z) → z = x ∨ z = y := by
  set g := a * b with hg
  set m := Function.minimalPeriod (g • ·) x with hm
  have per : ∀ k : ℤ, (g ^ k) x = x ↔ (m : ℤ) ∣ k := fun k ↦
    MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := g) (b := x) (n := k)
  have eqv : ∀ k l : ℤ, (g ^ k) x = (g ^ l) x ↔ (m : ℤ) ∣ k - l := by
    intro k l
    rw [← per, sub_eq_neg_add, zpow_add, zpow_neg, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  have fa : ∀ k : ℤ, a ((g ^ k) x) = (g ^ k) x ↔ (m : ℤ) ∣ 1 - k - k := fun k ↦ by
    rw [a_zpow ha hb hx, eqv]
  have fb : ∀ k : ℤ, b ((g ^ k) x) = (g ^ k) x ↔ (m : ℤ) ∣ -k - k := fun k ↦ by
    rw [b_zpow ha hb hx, eqv]
  have m0 : 0 < m := by
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite g)
    have := (per k).1 (by rw [zpow_natCast, h]; rfl)
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at this; simp at this; omega
    · exact h0
  have m1 : m ≠ 1 := fun h ↦ hab x ⟨by simpa using (fa 0).2 (by simp [h]), hx⟩
  have key : ∀ k : ℤ, ((m : ℤ) ∣ 1 - k - k ∨ (m : ℤ) ∣ -k - k) →
      (m : ℤ) ∣ k - 0 ∨ (m : ℤ) ∣ k - (((m + 1) / 2 : ℕ) : ℤ) := by
    intro k hk
    rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
    · have : (m + 1) / 2 = r := by omega
      rw [this, hr]
      rw [hr] at hk
      push_cast at hk ⊢
      rcases hk with ⟨q, hq⟩ | ⟨q, hq⟩
      · exfalso
        have : 1 = 2 * (k + r * q) := by linear_combination hq
        omega
      · have hkq : k = -(r * q) := by linarith
        rcases Int.even_or_odd' q with ⟨t, rfl | rfl⟩
        · exact Or.inl ⟨-t, by rw [hkq]; ring⟩
        · exact Or.inr ⟨-t - 1, by rw [hkq]; ring⟩
    · have : (m + 1) / 2 = r + 1 := by omega
      rw [this, hr]
      rw [hr] at hk
      push_cast at hk ⊢
      rcases hk with ⟨q, hq⟩ | ⟨q, hq⟩
      · right
        rcases Int.even_or_odd' q with ⟨t, rfl | rfl⟩
        · exfalso
          have : 1 = 2 * (k + (2 * r + 1) * t) := by linear_combination hq
          omega
        · exact ⟨-t - 1, by linarith⟩
      · left
        rcases Int.even_or_odd' q with ⟨t, rfl | rfl⟩
        · exact ⟨-t, by linarith⟩
        · exfalso
          have : 1 = 2 * (-k - (2 * r + 1) * t - r) := by linear_combination -hq
          omega
  refine ⟨(g ^ ((m + 1) / 2)) x, ?_, ?_, reach_pow x _, ?_⟩
  · intro h
    have := (per (((m + 1) / 2 : ℕ) : ℤ)).1 (by rw [zpow_natCast]; exact h)
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 this)
    omega
  · rw [← zpow_natCast, fa, fb]
    rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
    · right; exact ⟨-1, by omega⟩
    · left; exact ⟨-1, by omega⟩
  · intro z hz hfix
    obtain ⟨k, rfl⟩ := reach_zpow ha hb hx hz
    rw [← hg, fa, fb] at hfix
    rcases key k hfix with h | h
    · left; simpa using (eqv k 0).2 h
    · right; rw [← hg, ← zpow_natCast]; exact (eqv _ _).2 h

theorem exists_other [Finite X] (hab : ∀ x, ¬(a x = x ∧ b x = x)) {x : X}
    (hx : a x = x ∨ b x = x) :
    ∃ y, y ≠ x ∧ (a y = y ∨ b y = y) ∧ Reach a b x y ∧
      ∀ z, Reach a b x z → (a z = z ∨ b z = z) → z = x ∨ z = y := by
  rcases hx with hx | hx
  · obtain ⟨y, h1, h2, h3, h4⟩ := exists_other_of_b hb ha (fun x h ↦ hab x h.symm) hx
    exact ⟨y, h1, h2.symm, h3.swap, fun z hz h ↦ h4 z hz.swap h.symm⟩
  · exact exists_other_of_b ha hb hab hx

end

end GraphPuzzles.BergeFulkersonPermutation.Ext
