module

public import GraphPuzzles.NineHalves.S3RootBasic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The union of two matchings with roots: single facts

* `exists_two_colouring`: for two involutions without fixed points on a finite set there is a
  `2`-colouring in which both of them change the colour of every element, that is, all circuits
  formed by two perfect matchings are even.
* `extMate a x`: an involution `a` whose only fixed point is `x`, extended by one new point that is
  paired with `x`. With it the root path becomes an even circuit through the new point.
* Components of the graph `Q`: closed under the mates, parity of closed sets.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S3Uni

/-! ### Involutions -/

section Involution

variable {α : Type*}

/-- Applying `b ∘ a` repeatedly does not lead from `v` to `a v`. -/
theorem iterate_comp_ne {a b : α → α} (ha : Function.Involutive a) (hb : Function.Involutive b)
    (ha' : ∀ v, a v ≠ v) (hb' : ∀ v, b v ≠ v) (k : ℕ) :
    ∀ v, (fun u ↦ b (a u))^[k] v ≠ a v := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v h
    match k, ih, h with
    | 0, _, h => exact ha' v h.symm
    | 1, _, h => exact hb' (a v) h
    | k + 2, ih, h =>
      refine ih k (by omega) (b (a v)) ?_
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
      have h1 := congrArg (fun u ↦ a (b u)) h
      simp only [hb _, ha _] at h1
      exact h1

/-- Two involutions without fixed points have a common `2`-colouring. -/
theorem exists_two_colouring [Finite α] {a b : α → α} (ha : Function.Involutive a)
    (hb : Function.Involutive b) (ha' : ∀ v, a v ≠ v) (hb' : ∀ v, b v ≠ v) :
    ∃ f : α → Bool, (∀ v, f (a v) = !f v) ∧ ∀ v, f (b v) = !f v := by
  classical
  have := Fintype.ofFinite α
  let g : Equiv.Perm α := ha.toPerm.trans hb.toPerm
  have hg : ∀ v, g v = b (a v) := fun _ ↦ rfl
  have hgk : ∀ (k : ℕ) v, (g ^ k) v = (fun u ↦ b (a u))^[k] v := by
    intro k v
    rw [Equiv.Perm.coe_pow]
    rfl
  have hne : ∀ v, ¬ g.SameCycle v (a v) := by
    intro v h
    obtain ⟨k, -, h1⟩ := h.exists_pow_eq'
    rw [hgk] at h1
    exact iterate_comp_ne ha hb ha' hb' k v h1
  let S : Setoid α := Equiv.Perm.SameCycle.setoid g
  let q : α → ℕ := fun v ↦ (Fintype.equivFin α (Quotient.mk S v).out : ℕ)
  have hq : ∀ u v, q u = q v ↔ g.SameCycle u v := by
    intro u v
    constructor
    · intro h
      have h1 := (Fintype.equivFin α).injective (Fin.ext h)
      have h2 : Quotient.mk S u = Quotient.mk S v := by
        rw [← Quotient.out_eq (Quotient.mk S u), h1, Quotient.out_eq]
      exact Quotient.exact h2
    · intro h
      have h2 : Quotient.mk S u = Quotient.mk S v := Quotient.sound h
      simp only [q, h2]
  have h1 : ∀ v, q v ≠ q (a v) := fun v h ↦ hne v ((hq _ _).1 h)
  have h2 : ∀ v, q (b v) = q (a v) := by
    intro v
    rw [hq]
    have h3 : g (a v) = b v := by rw [hg, ha v]
    rw [← h3, Equiv.Perm.sameCycle_apply_left]
  have h4 : ∀ v, q (a (b v)) = q v := by
    intro v
    rw [hq]
    have h3 : g (a (b v)) = v := by rw [hg, ha, hb v]
    rw [← Equiv.Perm.sameCycle_apply_left, h3]
  refine ⟨fun v ↦ decide (q v < q (a v)), fun v ↦ ?_, fun v ↦ ?_⟩
  · have := h1 v
    dsimp only
    rw [ha v, ← decide_not, decide_eq_decide]
    omega
  · have := h1 v
    dsimp only
    rw [h4, h2, ← decide_not, decide_eq_decide]
    omega

/-- The involution `a` with the fixed point `x`, extended by a new point that is paired with
`x`. -/
def extMate [DecidableEq α] (a : α → α) (x : α) : Option α → Option α
  | none => some x
  | some u => if u = x then none else some (a u)

variable [DecidableEq α] {a : α → α} {x : α}

theorem extMate_none : extMate a x none = some x := rfl

theorem extMate_root : extMate a x (some x) = none := by simp [extMate]

theorem extMate_some {u : α} (h : u ≠ x) : extMate a x (some u) = some (a u) := by
  simp [extMate, h]

theorem extMate_involutive (ha : Function.Involutive a) (hx : a x = x) :
    Function.Involutive (extMate a x) := by
  rintro (_ | u)
  · rw [extMate_none, extMate_root]
  · by_cases h : u = x
    · rw [h, extMate_root, extMate_none]
    · have h1 : a u ≠ x := fun h1 ↦ h (by rw [← ha u, h1, hx])
      rw [extMate_some h, extMate_some h1, ha u]

theorem extMate_ne (hx : ∀ u, a u = u → u = x) (v : Option α) : extMate a x v ≠ v := by
  rcases v with _ | u
  · simp [extMate_none]
  · by_cases h : u = x
    · simp [h, extMate_root]
    · rw [extMate_some h]
      exact fun h1 ↦ h (hx u (Option.some.inj h1))

/-- Two involutions with one fixed point `x` and `y` each: there are signs that are `1` at `x` and
at `y` and that are changed by both involutions at all other points. -/
theorem exists_signs [Finite α] {b : α → α} {y : α} (ha : Function.Involutive a)
    (hb : Function.Involutive b) (hx : ∀ u, a u = u ↔ u = x) (hy : ∀ u, b u = u ↔ u = y) :
    ∃ σ : α → ℤ, (∀ u, σ u = 1 ∨ σ u = -1) ∧ σ x = 1 ∧ σ y = 1 ∧
      (∀ u, u ≠ x → σ (a u) = -σ u) ∧ ∀ u, u ≠ y → σ (b u) = -σ u := by
  obtain ⟨f, h1, h2⟩ := exists_two_colouring (extMate_involutive ha ((hx x).2 rfl))
    (extMate_involutive hb ((hy y).2 rfl)) (extMate_ne fun u ↦ (hx u).1)
    (extMate_ne fun u ↦ (hy u).1)
  refine ⟨fun u ↦ if f (some u) = f none then -1 else 1, fun u ↦ ?_, ?_, ?_, fun u hu ↦ ?_,
    fun u hu ↦ ?_⟩
  · dsimp only
    split_ifs <;> simp
  · have h3 := h1 none
    rw [extMate_none] at h3
    simp [h3]
  · have h3 := h2 none
    rw [extMate_none] at h3
    simp [h3]
  · have h3 := h1 (some u)
    rw [extMate_some hu] at h3
    simp only [h3]
    cases f (some u) <;> cases f none <;> simp
  · have h3 := h2 (some u)
    rw [extMate_some hu] at h3
    simp only [h3]
    cases f (some u) <;> cases f none <;> simp

end Involution

/-! ### Components of the graph `Q` -/

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- There are root signings. -/
theorem exists_isRootSign (hn : Odd n) (h2 : 2 ≤ n) (x y : Fin n) : ∃ σ, F.IsRootSign x y σ := by
  obtain ⟨σ, h⟩ := exists_signs (S3Root.rootMate_involutive F hn false x)
    (S3Root.rootMate_involutive F hn true y) (fun _ ↦ S3Root.rootMate_eq_self_iff F h2)
    (fun _ ↦ S3Root.rootMate_eq_self_iff F h2)
  exact ⟨σ, (S3Root.isRootSign_iff F hn).2 h⟩

end S3Uni
end NineHalves
end GraphPuzzles
