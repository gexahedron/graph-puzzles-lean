module

public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Fintype.Card
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

/-!
# Two involutions without fixed points

Two involutions `p`, `q` without fixed points on a finite set that generate a transitive action
arrange the set in one cycle on which `p` and `q` alternate.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Ham

theorem finRotate_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  obtain _ | m := n
  · exact i.elim0
  · rw [finRotate_apply]
    simp [Fin.val_add, Nat.add_mod]

/-- A word of odd length in two involutions without fixed points has no fixed point.  The
hypotheses are restricted to an invariant set `N`. -/
theorem odd_word_ne {α : Type*} (N : α → Prop) (g a : α → α)
    (hgN : ∀ x, N x → N (g x)) (haN : ∀ x, N x → N (a x))
    (hg : ∀ x, N x → g (g x) = x) (ha : ∀ x, N x → a (a x) = x)
    (hgn : ∀ x, N x → g x ≠ x) (han : ∀ x, N x → a x ≠ x) :
    ∀ (k : ℕ) (x : α), N x → (fun y ↦ g (a y))^[k] (g x) ≠ x := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro x hx; exact hgn x hx
  | one =>
    intro x hx h
    have h1 : g (a (g x)) = x := h
    have h2 := congrArg g h1
    rw [hg _ (haN _ (hgN _ hx))] at h2
    exact han _ (hgN _ hx) h2
  | more k ih _ =>
    intro x hx h
    have hy : N (a (g x)) := haN _ (hgN _ hx)
    have h1 : g (a ((fun y ↦ g (a y))^[k] (g (a (g x))))) = x := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Function.iterate_succ_apply',
        Function.iterate_succ_apply] at h
      exact h
    have hN : ∀ (m : ℕ) (y : α), N y → N ((fun y ↦ g (a y))^[m] y) := by
      intro m
      induction m with
      | zero => intro y hy; exact hy
      | succ m ihm =>
        intro y hy
        rw [Function.iterate_succ_apply']
        exact hgN _ (haN _ (ihm y hy))
    have hz := hN k _ (hgN _ hy)
    have h2 := congrArg g h1
    rw [hg _ (haN _ hz)] at h2
    have h3 := congrArg a h2
    rw [ha _ hz] at h3
    exact ih _ hy h3

/-- The cyclic enumeration by two alternating involutions. -/
theorem exists_enum {α : Type*} [Finite α] (p q : α → α)
    (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) (hpn : ∀ x, p x ≠ x) (hqn : ∀ x, q x ≠ x)
    (x₀ : α)
    (htr : ∀ Z : α → Prop, Z x₀ → (∀ x, Z x → Z (p x)) → (∀ x, Z x → Z (q x)) → ∀ x, Z x) :
    ∃ (k : ℕ) (pos : Fin (2 * k) → α), Function.Injective pos ∧ Function.Surjective pos ∧
      ∀ m, pos (finRotate (2 * k) m) = if m.val % 2 = 0 then p (pos m) else q (pos m) := by
  let ρ : α → α := fun x ↦ q (p x)
  have hρi : Function.Injective ρ := by
    intro x y h
    have h1 := congrArg q h
    simp only [ρ, hq] at h1
    have h2 := congrArg p h1
    simpa only [hp] using h2
  have hper : x₀ ∈ Function.periodicPts ρ := hρi.mem_periodicPts x₀
  let k := Function.minimalPeriod ρ x₀
  have hk : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hkρ : ρ^[k] x₀ = x₀ := Function.iterate_minimalPeriod
  have hinj : ∀ i j, i < k → j < k → ρ^[i] x₀ = ρ^[j] x₀ → i = j := fun i j hi hj h ↦
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  -- a reflection does not meet the rotations
  have hword := odd_word_ne (fun _ : α ↦ True) q p (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun x _ ↦ hq x) (fun x _ ↦ hp x) (fun x _ ↦ hqn x) (fun x _ ↦ hpn x)
  have hback : ∀ (i : ℕ) (x : α), ρ^[i] (p (ρ^[i] x)) = p x := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      rw [Function.iterate_succ_apply' ρ i x, Function.iterate_succ_apply]
      have : ρ (p (ρ (ρ^[i] x))) = p (ρ^[i] x) := by simp only [ρ, hp, hq]
      rw [this, ih]
  have hrefl : ∀ (m : ℕ) (x : α), ρ^[m] (p x) ≠ x := by
    intro m x h
    obtain _ | m := m
    · exact hpn x h
    · rw [Function.iterate_succ_apply] at h
      have h1 : ρ (p x) = q x := by simp only [ρ, hp]
      rw [h1] at h
      exact hword m x trivial h
  have hne : ∀ i j, i < k → j < k → p (ρ^[i] x₀) ≠ ρ^[j] x₀ := by
    intro i j hi _ h
    have h1 := congrArg ρ^[i] h
    rw [hback, ← Function.iterate_add_apply] at h1
    refine hrefl (i + j) (p x₀) ?_
    rw [hp]
    exact h1.symm
  let pos : Fin (2 * k) → α := fun m ↦
    if m.val % 2 = 0 then ρ^[m.val / 2] x₀ else p (ρ^[m.val / 2] x₀)
  refine ⟨k, pos, ?_, ?_, ?_⟩
  · intro m m' h
    have hm := m.isLt
    have hm' := m'.isLt
    simp only [pos] at h
    have hd : m.val / 2 < k := by omega
    have hd' : m'.val / 2 < k := by omega
    apply Fin.ext
    split_ifs at h with h1 h2 h2
    · have := hinj _ _ hd hd' h; omega
    · exact absurd h.symm (hne _ _ hd' hd)
    · exact absurd h (hne _ _ hd hd')
    · have h3 := congrArg p h
      rw [hp, hp] at h3
      have := hinj _ _ hd hd' h3; omega
  · have hev : ∀ j, j < k → ∃ m, pos m = ρ^[j] x₀ := fun j hj ↦
      ⟨⟨2 * j, by omega⟩, by simp [pos]⟩
    have hod : ∀ j, j < k → ∃ m, pos m = p (ρ^[j] x₀) := fun j hj ↦
      ⟨⟨2 * j + 1, by omega⟩, by
        simp only [pos]
        rw [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]
        simp⟩
    refine htr (fun x ↦ ∃ m, pos m = x) (hev 0 hk) ?_ ?_
    · rintro _ ⟨m, rfl⟩
      have hm := m.isLt
      by_cases h : m.val % 2 = 0
      · simp only [pos, h, ite_true]; exact hod _ (by omega)
      · simp only [pos, h, ite_false, hp]; exact hev _ (by omega)
    · rintro _ ⟨m, rfl⟩
      have hm := m.isLt
      by_cases h : m.val % 2 = 0
      · simp only [pos, h, ite_true]
        have key : ∀ j, q (ρ^[j + 1] x₀) = p (ρ^[j] x₀) := by
          intro j; rw [Function.iterate_succ_apply']; simp only [ρ, hq]
        rcases Nat.eq_zero_or_pos (m.val / 2) with h0 | h0
        · rw [h0]
          have := key (k - 1)
          rw [show k - 1 + 1 = k by omega, hkρ] at this
          rw [Function.iterate_zero_apply, this]
          exact hod _ (by omega)
        · obtain ⟨j, hj⟩ : ∃ j, m.val / 2 = j + 1 := ⟨m.val / 2 - 1, by omega⟩
          rw [hj, key]
          exact hod _ (by omega)
      · simp only [pos, h, ite_false]
        have : q (p (ρ^[m.val / 2] x₀)) = ρ^[m.val / 2 + 1] x₀ := by
          rw [Function.iterate_succ_apply']
        rw [this]
        rcases Nat.lt_or_ge (m.val / 2 + 1) k with h1 | h1
        · exact hev _ h1
        · rw [show m.val / 2 + 1 = k by omega, hkρ]; exact hev 0 hk
  · intro m
    have hm := m.isLt
    simp only [pos, finRotate_val]
    by_cases h : m.val % 2 = 0
    · rw [Nat.mod_eq_of_lt (show m.val + 1 < 2 * k by omega)]
      simp only [h, ite_true]
      rw [show (m.val + 1) % 2 = 1 by omega, show (m.val + 1) / 2 = m.val / 2 by omega]
      simp
    · simp only [h, ite_false]
      have : q (p (ρ^[m.val / 2] x₀)) = ρ^[m.val / 2 + 1] x₀ := by
        rw [Function.iterate_succ_apply']
      rw [this]
      rcases Nat.lt_or_ge (m.val + 1) (2 * k) with h1 | h1
      · rw [Nat.mod_eq_of_lt h1, show (m.val + 1) % 2 = 0 by omega,
          show (m.val + 1) / 2 = m.val / 2 + 1 by omega]
        simp
      · rw [show m.val + 1 = 2 * k by omega, Nat.mod_self,
          show m.val / 2 + 1 = k by omega, hkρ]
        simp

end Ham
end RemovableCircuits
end GraphPuzzles
