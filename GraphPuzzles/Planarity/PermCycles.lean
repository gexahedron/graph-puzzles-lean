module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Data.Fintype.Quotient

@[expose] public section

/-!
# Cycle counts of permutations

`numCycles π` is the number of cycles of a permutation of a finite type, fixed points included.
The main result is the swap lemma: multiplying `π` on the right by a transposition `swap a b`
merges the cycles of `a` and `b` when they are different (the count drops by one) and splits the
common cycle otherwise (the count rises by one).  These two facts drive all face counting in the
combinatorial-map model of planarity.
-/

namespace GraphPuzzles.Planarity

open Equiv

variable {D : Type*}

/-! ### Joining one pair of classes of a setoid -/

/-- If `r'` is obtained from `r` by joining the classes of `a` and `b`, which are different for
`r`, then `r` has exactly one class more than `r'`. -/
theorem natCard_quotient_eq_add_one [Finite D] (r r' : Setoid D) (a b : D)
    (hle : ∀ x y, r x y → r' x y) (hab : r' a b) (hnot : ¬ r a b)
    (hjoin : ∀ x y, r' x y → r x y ∨ (r x a ∧ r y b) ∨ (r x b ∧ r y a)) :
    Nat.card (Quotient r) = Nat.card (Quotient r') + 1 := by
  classical
  set qb : Quotient r := Quotient.mk r b
  let f : Quotient r → Quotient r' := Quotient.map id hle
  let g : {q : Quotient r // q ≠ qb} → Quotient r' := fun q ↦ f q.1
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
      induction q₁ using Quotient.inductionOn with | h x₁ => ?_
      induction q₂ using Quotient.inductionOn with | h x₂ => ?_
      have hr' : r' x₁ x₂ := Quotient.exact heq
      apply Subtype.ext
      change Quotient.mk r x₁ = Quotient.mk r x₂
      rcases hjoin x₁ x₂ hr' with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact Quotient.sound h
      · exact absurd (Quotient.sound h) h₂
      · exact absurd (Quotient.sound h) h₁
    · intro q
      induction q using Quotient.inductionOn with | h x => ?_
      by_cases hx : Quotient.mk r x = qb
      · refine ⟨⟨Quotient.mk r a, ?_⟩, ?_⟩
        · intro h
          exact hnot (Quotient.exact h)
        · change Quotient.mk r' a = Quotient.mk r' x
          have : r x b := Quotient.exact hx
          exact Quotient.sound (r'.trans hab (r'.symm (hle _ _ this)))
      · exact ⟨⟨Quotient.mk r x, hx⟩, rfl⟩
  have h1 : Nat.card {q : Quotient r // q ≠ qb} = Nat.card (Quotient r') :=
    Nat.card_eq_of_bijective g hg
  have h2 : Nat.card (Quotient r) = Nat.card {q : Quotient r // q ≠ qb} + 1 := by
    rw [← Finite.card_option]
    exact (Nat.card_congr (Equiv.optionSubtypeNe qb)).symm
  omega

/-! ### Cycle counts -/

/-- The number of cycles of a permutation, fixed points included. -/
noncomputable def numCycles (π : Perm D) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid π))

section Swap

variable (π : Perm D) {a b : D}

theorem mul_swap_apply_of_ne [DecidableEq D] {x : D} (hxa : x ≠ a) (hxb : x ≠ b) :
    (π * swap a b) x = π x := by
  simp [Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxb]

/-- Iterates of a permutation that agrees with `π` off a set `S`, along a `π`-orbit segment
avoiding `S`. -/
theorem pow_apply_eq_of_agree (π π' : Perm D) (S : D → Prop)
    (hagree : ∀ x, ¬ S x → π' x = π x) (y : D) :
    ∀ m : ℕ, (∀ j < m, ¬ S ((π ^ j) y)) → (π' ^ m) y = (π ^ m) y := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply,
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]
    exact hagree _ (h m (Nat.lt_succ_self m))

/-- Every point returns to a two-point set containing it: the least positive return time. -/
theorem exists_first_return [Finite D] (x : D) (S : D → Prop) (hx : S x) :
    ∃ n : ℕ, 0 < n ∧ S ((π ^ n) x) ∧ ∀ j, 0 < j → j < n → ¬ S ((π ^ j) x) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ S ((π ^ n) x) :=
    ⟨orderOf π, orderOf_pos π, by rw [pow_orderOf_eq_one]; exact hx⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hjn hS ↦ ?_⟩
  exact Nat.find_min hex hjn ⟨hj, hS⟩

/-- In a periodic orbit segment `y, π y, …, π^(n-1) y` returning to `y` at time `n`, every point
of the cycle of `y` is one of the segment points. -/
theorem sameCycle_exists_lt_of_pow_eq [Finite D] (π : Perm D) {y z : D} {n : ℕ} (hn : 0 < n)
    (hper : (π ^ n) y = y) (h : π.SameCycle y z) : ∃ j < n, (π ^ j) y = z := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  refine ⟨m % n, Nat.mod_lt _ hn, ?_⟩
  have hpow : ∀ k : ℕ, (π ^ (n * k)) y = y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ih]
  conv_rhs => rw [← Nat.mod_add_div m n, pow_add, Perm.mul_apply, hpow]

/-- The relation obtained from an equivalence `r` by joining the classes of `a` and `b`. -/
def joinRel (r : D → D → Prop) (a b : D) (x y : D) : Prop :=
  r x y ∨ (r x a ∧ r y b) ∨ (r x b ∧ r y a)

theorem joinRel_equivalence {r : D → D → Prop} (hr : Equivalence r) (a b : D) :
    Equivalence (joinRel r a b) where
  refl x := Or.inl (hr.refl x)
  symm := by
    rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (hr.symm h)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  trans := by
    rintro x y z (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (h' | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact Or.inl (hr.trans h h')
    · exact Or.inr (Or.inl ⟨hr.trans h h3, h4⟩)
    · exact Or.inr (Or.inr ⟨hr.trans h h3, h4⟩)
    · exact Or.inr (Or.inl ⟨h1, hr.trans (hr.symm h') h2⟩)
    · exact Or.inl (hr.trans h1 (hr.trans (hr.trans (hr.symm h3) h2) (hr.symm h4)))
    · exact Or.inl (hr.trans h1 (hr.symm h4))
    · exact Or.inr (Or.inr ⟨h1, hr.trans (hr.symm h') h2⟩)
    · exact Or.inl (hr.trans h1 (hr.symm h4))
    · exact Or.inl (hr.trans h1 (hr.trans (hr.trans (hr.symm h3) h2) (hr.symm h4)))

/-- A relation that is an equivalence and contains every step of `π` contains `SameCycle π`. -/
theorem SameCycle.of_steps [Finite D] {π : Perm D} {R : D → D → Prop} (hR : Equivalence R)
    (hstep : ∀ z, R z (π z)) {x y : D} (h : π.SameCycle x y) : R x y := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => exact hR.refl x
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply]
    exact hR.trans ih (hstep _)

/-- If `a` and `b` lie in different cycles of `π`, then the cycles of `π * swap a b` are obtained
by merging those two cycles. -/
theorem sameCycle_mul_swap_iff [Finite D] [DecidableEq D] (hab : ¬ π.SameCycle a b) (x y : D) :
    (π * swap a b).SameCycle x y ↔ joinRel π.SameCycle a b x y := by
  set π' := π * swap a b with hπ'
  have hagree : ∀ z, ¬ (z = a ∨ z = b) → π' z = π z := fun z hz ↦
    mul_swap_apply_of_ne π (fun h ↦ hz (Or.inl h)) (fun h ↦ hz (Or.inr h))
  have hπ'a : π' a = π b := by simp [hπ', Perm.mul_apply]
  have hπ'b : π' b = π a := by simp [hπ', Perm.mul_apply]
  -- `π' a = π b`, and the `π`-orbit of `π b` leads back to `b` avoiding `a`.
  have hab' : π'.SameCycle a b := by
    obtain ⟨n, hn, hS, hmin⟩ := exists_first_return π b (fun z ↦ z = a ∨ z = b) (Or.inr rfl)
    have hnb : (π ^ n) b = b := by
      rcases hS with h | h
      · exact absurd (h ▸ (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl π b)))
          (fun h' ↦ hab (Perm.SameCycle.symm h'))
      · exact h
    have key := pow_apply_eq_of_agree π π' (fun z ↦ z = a ∨ z = b) hagree (π b) (n - 1)
      (fun j hj ↦ by
        have := hmin (j + 1) (Nat.succ_pos j) (by omega)
        rwa [pow_succ, Perm.mul_apply] at this)
    refine ⟨((n - 1 + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ, Perm.mul_apply, hπ'a, key, ← Perm.mul_apply, ← pow_succ,
      Nat.sub_add_cancel hn, hnb]
  have hself : ∀ z, π.SameCycle z (π z) := fun z ↦
    Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
  have hself' : ∀ z, π'.SameCycle z (π' z) := fun z ↦
    Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
  constructor
  · intro h
    refine SameCycle.of_steps (joinRel_equivalence (Perm.SameCycle.equivalence π) a b)
      (fun z ↦ ?_) h
    by_cases hza : z = a
    · subst hza
      rw [hπ'a]
      exact Or.inr (Or.inl ⟨Perm.SameCycle.refl _ _, (hself b).symm⟩)
    by_cases hzb : z = b
    · subst hzb
      rw [hπ'b]
      exact Or.inr (Or.inr ⟨Perm.SameCycle.refl _ _, (hself a).symm⟩)
    rw [hagree z (by tauto)]
    exact Or.inl (hself z)
  · have hsub : ∀ {u v : D}, π.SameCycle u v → π'.SameCycle u v := by
      intro u v huv
      refine SameCycle.of_steps (Perm.SameCycle.equivalence π') (fun z ↦ ?_) huv
      by_cases hza : z = a
      · subst hza
        rw [← hπ'b]
        exact hab'.trans (hself' b)
      by_cases hzb : z = b
      · subst hzb
        rw [← hπ'a]
        exact hab'.symm.trans (hself' a)
      rw [← hagree z (by tauto)]
      exact hself' z
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hsub h
    · exact (hsub h1).trans (hab'.trans (hsub h2).symm)
    · exact (hsub h1).trans (hab'.symm.trans (hsub h2).symm)

/-- If `a ≠ b` lie in the same cycle of `π`, then they lie in different cycles of
`π * swap a b`. -/
theorem not_sameCycle_mul_swap [Finite D] [DecidableEq D] (hab : π.SameCycle a b) (hne : a ≠ b) :
    ¬ (π * swap a b).SameCycle a b := by
  set π' := π * swap a b with hπ'
  have hagree : ∀ z, ¬ (z = a ∨ z = b) → π' z = π z := fun z hz ↦
    mul_swap_apply_of_ne π (fun h ↦ hz (Or.inl h)) (fun h ↦ hz (Or.inr h))
  have hπ'b : π' b = π a := by simp [hπ', Perm.mul_apply]
  obtain ⟨k, hk, hS, hmin⟩ := exists_first_return π a (fun z ↦ z = a ∨ z = b) (Or.inl rfl)
  -- the first return of `a` to `{a, b}` is at `b`
  have hkb : (π ^ k) a = b := by
    rcases hS with h | h
    · exfalso
      obtain ⟨j, hj, hjb⟩ := sameCycle_exists_lt_of_pow_eq π hk h hab
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact hne (by simpa using hjb)
      · exact hmin j hjpos hj (Or.inr hjb)
    · exact h
  -- the `π'`-orbit of `b` is `b, π a, …, π^(k-1) a`
  have hseg : ∀ j, 0 < j → j ≤ k → (π' ^ j) b = (π ^ j) a := by
    intro j hj hjk
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, Perm.mul_apply, hπ'b,
      pow_apply_eq_of_agree π π' (fun z ↦ z = a ∨ z = b) hagree (π a) i
        (fun l hl ↦ by
          have := hmin (l + 1) (Nat.succ_pos l) (by omega)
          rwa [pow_succ, Perm.mul_apply] at this),
      ← Perm.mul_apply, ← pow_succ]
  have hper : (π' ^ k) b = b := by rw [hseg k hk le_rfl, hkb]
  intro h
  obtain ⟨j, hj, hja⟩ := sameCycle_exists_lt_of_pow_eq π' hk hper h.symm
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact hne (by simpa using hja.symm)
  · rw [hseg j hjpos hj.le] at hja
    exact hmin j hjpos hj (Or.inl hja)

/-- **Swap lemma, merging case.** -/
theorem numCycles_eq_numCycles_mul_swap_add_one [Finite D] [DecidableEq D] (hab : ¬ π.SameCycle a b) :
    numCycles π = numCycles (π * swap a b) + 1 := by
  unfold numCycles
  refine natCard_quotient_eq_add_one (Perm.SameCycle.setoid π)
    (Perm.SameCycle.setoid (π * swap a b)) a b ?_ ?_ hab ?_
  · intro x y h
    exact (sameCycle_mul_swap_iff π hab x y).mpr (Or.inl h)
  · exact (sameCycle_mul_swap_iff π hab a b).mpr
      (Or.inr (Or.inl ⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩))
  · intro x y h
    exact (sameCycle_mul_swap_iff π hab x y).mp h

/-- **Swap lemma, splitting case.** -/
theorem numCycles_mul_swap_eq_add_one [Finite D] [DecidableEq D] (hab : π.SameCycle a b) (hne : a ≠ b) :
    numCycles (π * swap a b) = numCycles π + 1 := by
  have h := numCycles_eq_numCycles_mul_swap_add_one (π * swap a b)
    (not_sameCycle_mul_swap π hab hne)
  rwa [mul_swap_mul_self] at h

end Swap

end GraphPuzzles.Planarity
