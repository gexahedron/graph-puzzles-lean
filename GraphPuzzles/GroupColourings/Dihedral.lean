module

public import GraphPuzzles.GroupColourings.Potential
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two involutions, and merging cycles by a transposition

Closed trails that alternate between two perfect matchings of a finite set are encoded by two
fixed-point-free involutions `r` and `π` and the permutation `s = π * r`: a closed trail is
the union of an `s`-cycle `O` and of `r O`, and these two cycles are disjoint
(`not_sameCycle_apply_self`).  Multiplying a permutation by the transposition of two points
on different cycles merges the two cycles and leaves every other cycle alone
(`sameCycle_swap_mul`).  These facts are used in the proof of Lemma q-exists of GP V.3.
-/

namespace GraphPuzzles.GroupColourings

open Equiv Equiv.Perm

set_option linter.unusedSectionVars false

variable {X : Type*} [Fintype X] [DecidableEq X]

section Merge

variable (p : Perm X) {x y : X}

theorem merge_outside (x y : X) {u : X} (hux : ¬ p.SameCycle x u) (huy : ¬ p.SameCycle y u) :
    ∀ n : ℕ, ((swap x y * p) ^ n) u = (p ^ n) u ∧ ¬ p.SameCycle x ((p ^ n) u) ∧
      ¬ p.SameCycle y ((p ^ n) u) := by
  intro n
  induction n with
  | zero => simpa using ⟨hux, huy⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h2' : ¬ p.SameCycle x (p ((p ^ n) u)) := by rwa [sameCycle_apply_right]
    have h3' : ¬ p.SameCycle y (p ((p ^ n) u)) := by rwa [sameCycle_apply_right]
    have hx : p ((p ^ n) u) ≠ x := fun h ↦ h2' (h ▸ SameCycle.refl _ _)
    have hy : p ((p ^ n) u) ≠ y := fun h ↦ h3' (h ▸ SameCycle.refl _ _)
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ', mul_apply, h1, pow_succ', mul_apply, mul_apply,
        swap_apply_of_ne_of_ne hx hy]
    · rwa [pow_succ', mul_apply]
    · rwa [pow_succ', mul_apply]

/-- Outside the two merged cycles, the cycles do not change. -/
theorem sameCycle_swap_mul_iff_of_outside (x y : X) {u v : X} (hux : ¬ p.SameCycle x u)
    (huy : ¬ p.SameCycle y u) : (swap x y * p).SameCycle u v ↔ p.SameCycle u v := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
    rw [(merge_outside p x y hux huy i).1]
    exact ⟨i, by simp⟩
  · intro h
    obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
    rw [← (merge_outside p x y hux huy i).1]
    exact ⟨i, by simp⟩

/-- The cycle of `x` is contained in the cycle of `x` after the merge. -/
theorem sameCycle_swap_mul_of_left (hxy : ¬ p.SameCycle x y) {z : X} (hz : p.SameCycle x z) :
    (swap x y * p).SameCycle x z := by
  classical
  have hex : ∃ n : ℕ, (p ^ n) x = z := by
    obtain ⟨i, -, h⟩ := hz.exists_pow_eq'; exact ⟨i, h⟩
  have key : ∀ i ≤ Nat.find hex, ((swap x y * p) ^ i) x = (p ^ i) x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [pow_succ', mul_apply, ih (by omega), mul_apply, ← mul_apply p, ← pow_succ']
      apply swap_apply_of_ne_of_ne
      · intro h
        have hlt : Nat.find hex - (i + 1) < Nat.find hex := by omega
        apply Nat.find_min hex hlt
        conv_rhs => rw [← Nat.find_spec hex]
        conv_rhs => rw [show Nat.find hex = (Nat.find hex - (i + 1)) + (i + 1) by omega,
          pow_add, mul_apply, h]
      · intro h
        exact hxy ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩
  refine ⟨(Nat.find hex : ℕ), ?_⟩
  simp only [zpow_natCast]
  rw [key _ le_rfl]
  exact Nat.find_spec hex

/-- After the merge, `x` and `y` lie on one cycle. -/
theorem sameCycle_swap_mul_left_right (hxy : ¬ p.SameCycle x y) :
    (swap x y * p).SameCycle x y := by
  have hpos : 0 < orderOf p := orderOf_pos p
  set w := (p ^ (orderOf p - 1)) x
  have hpw : p w = x := by
    simp only [w]
    rw [← mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one, one_apply]
  have h1 : (swap x y * p).SameCycle x w :=
    sameCycle_swap_mul_of_left p hxy ⟨(orderOf p - 1 : ℕ), by simp [w]⟩
  have h2 : (swap x y * p) w = y := by rw [mul_apply, hpw, swap_apply_left]
  exact h1.trans ⟨1, by simpa using h2⟩

/-- **Merging cycles.** Multiplying `p` by the transposition of two points on different cycles
puts the union of those two cycles on one cycle. -/
theorem sameCycle_swap_mul (hxy : ¬ p.SameCycle x y) {u v : X}
    (hu : p.SameCycle x u ∨ p.SameCycle y u) (hv : p.SameCycle x v ∨ p.SameCycle y v) :
    (swap x y * p).SameCycle u v := by
  have hy : ∀ z, p.SameCycle y z → (swap x y * p).SameCycle y z := by
    intro z hz
    rw [swap_comm]
    exact sameCycle_swap_mul_of_left p (fun h ↦ hxy h.symm) hz
  have hxy' := sameCycle_swap_mul_left_right p hxy
  have hx' : ∀ z, (p.SameCycle x z ∨ p.SameCycle y z) → (swap x y * p).SameCycle x z := by
    rintro z (hz | hz)
    · exact sameCycle_swap_mul_of_left p hxy hz
    · exact hxy'.trans (hy z hz)
  exact (hx' u hu).symm.trans (hx' v hv)

/-- Merging never separates two points of one cycle. -/
theorem SameCycle.swap_mul (hxy : ¬ p.SameCycle x y) {u v : X} (h : p.SameCycle u v) :
    (swap x y * p).SameCycle u v := by
  by_cases hu : p.SameCycle x u ∨ p.SameCycle y u
  · apply sameCycle_swap_mul p hxy hu
    rcases hu with hu | hu
    · exact Or.inl (hu.trans h)
    · exact Or.inr (hu.trans h)
  · push Not at hu
    exact (sameCycle_swap_mul_iff_of_outside p x y hu.1 hu.2).mpr h

end Merge

section Dihedral

variable {r π : Perm X} (hr : ∀ x, r (r x) = x) (hπ : ∀ x, π (π x) = x)
include hr hπ

theorem r_mul_zpow_apply (k : ℤ) (z : X) :
    r (((π * r) ^ k) z) = ((π * r) ^ (-k)) (r z) := by
  have hrinv : r⁻¹ = r := by
    rw [inv_eq_iff_mul_eq_one]; ext z; simp [hr]
  have hconj : r * (π * r) * r⁻¹ = (π * r)⁻¹ := by
    rw [hrinv, eq_inv_iff_mul_eq_one]; ext z; simp [hr, hπ]
  have h := congrArg (fun g : Perm X ↦ g (r z)) (conj_zpow (a := r) (b := π * r) (i := k))
  rw [hconj, inv_zpow'] at h
  simp only [mul_apply, hrinv, hr] at h
  exact h.symm

/-- `r` maps cycles of `s = π * r` to cycles. -/
theorem SameCycle.map_r {a b : X} (h : (π * r).SameCycle a b) : (π * r).SameCycle (r a) (r b) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, (r_mul_zpow_apply hr hπ k a).symm⟩

/-- **The parity lemma.** For fixed-point-free involutions `r` and `π`, no point lies on the
same cycle of `π * r` as its image under `r`. -/
theorem not_sameCycle_apply_self (hr0 : ∀ x, r x ≠ x) (hπ0 : ∀ x, π x ≠ x) (z : X) :
    ¬ (π * r).SameCycle z (r z) := by
  rintro ⟨k, hk⟩
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · apply hr0 (((π * r) ^ j) z)
    rw [r_mul_zpow_apply hr hπ, ← hk, ← mul_apply, ← zpow_add]
    congr 2; ring
  · have h1 : r (((π * r) ^ j) z) = ((π * r) ^ (j + 1)) z := by
      rw [r_mul_zpow_apply hr hπ, ← hk, ← mul_apply, ← zpow_add]
      congr 2; ring
    have h2 : ((π * r) ^ (j + 1)) z = π (r (((π * r) ^ j) z)) := by
      rw [add_comm, zpow_one_add, mul_apply, mul_apply]
    apply hπ0 (r (((π * r) ^ j) z))
    rw [← h2, ← h1]

/-- Two points lie on one alternating closed trail. -/
def TrailRel (r π : Perm X) (u v : X) : Prop :=
  (π * r).SameCycle u v ∨ (π * r).SameCycle u (r v)

theorem trailRel_refl (u : X) : TrailRel r π u u := Or.inl (SameCycle.refl _ _)

theorem TrailRel.symm' {u v : X} (h : TrailRel r π u v) : TrailRel r π v u := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    have := (SameCycle.map_r hr hπ h).symm
    rwa [hr] at this

theorem TrailRel.trans' {u v w : X} (h₁ : TrailRel r π u v) (h₂ : TrailRel r π v w) :
    TrailRel r π u w := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr (h₁.trans h₂)
  · right; exact h₁.trans (SameCycle.map_r hr hπ h₂)
  · left
    have := h₁.trans (SameCycle.map_r hr hπ h₂)
    rwa [hr] at this

theorem trailRel_r (u : X) : TrailRel r π u (r u) := by
  right; rw [hr]

theorem trailRel_π (u : X) : TrailRel r π u (π u) := by
  right
  have h : (π * r).SameCycle (r (π u)) u := ⟨1, by simp [hr, hπ]⟩
  exact h.symm

end Dihedral

end GraphPuzzles.GroupColourings
