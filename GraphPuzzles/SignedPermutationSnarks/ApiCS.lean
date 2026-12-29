module

public import GraphPuzzles.SignedPermutationSnarks.ApiRestrict

@[expose] public section

/-!
# Basic lemmas: current systems, extension, closed systems
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

variable {ι : Type} [DecidableEq ι]

namespace Strip

variable {T : Strip ι} {x y : ℕ → ZMod 5}

/-! ## Current systems -/

namespace IsCS

theorem x_zero_ne (h : T.IsCS x y) : x 0 ≠ 0 := h.x_ne 0 (Nat.zero_le _)

theorem x_len_ne (h : T.IsCS x y) : x T.len ≠ 0 := h.x_ne _ (le_refl _)

theorem y_zero_ne (h : T.IsCS x y) : y 0 ≠ 0 := h.y_ne 0 (Nat.zero_le _)

theorem y_len_ne (h : T.IsCS x y) : y T.len ≠ 0 := h.y_ne _ (le_refl _)

/-- Every label gives a jump. -/
theorem isJump (h : T.IsCS x y) {i : ι} (hi : i ∈ T.α) :
    IsJump (T.ρ i) (x (T.rkA i)) (x (T.rkA i + 1)) (y (T.rkB i)) (y (T.rkB i + 1)) :=
  ⟨h.x_ne _ (Strip.rkA_lt hi).le, h.x_ne _ (Strip.rkA_lt hi), h.y_ne _ (Strip.rkB_lt hi).le,
    h.y_ne _ (Strip.rkB_lt hi), h.step i hi, h.ratio i hi⟩

theorem swap (h : T.IsCS x y) : T.swap.IsCS y x where
  x_ne j hj := h.y_ne j (by rwa [len_swap] at hj)
  y_ne j hj := h.x_ne j (by rwa [len_swap] at hj)
  ratio i hi := (h.isJump (T.mem_swap_α.mp hi)).swap.2.2.2.2.2
  step i hi := (h.isJump (T.mem_swap_α.mp hi)).ne_right

/-- Only the currents with indices at most `m` matter. -/
theorem congr (h : T.IsCS x y) {x' y' : ℕ → ZMod 5} (hx : ∀ j, j ≤ T.len → x' j = x j)
    (hy : ∀ k, k ≤ T.len → y' k = y k) : T.IsCS x' y' where
  x_ne j hj := by rw [hx j hj]; exact h.x_ne j hj
  y_ne k hk := by rw [hy k hk]; exact h.y_ne k hk
  ratio i hi := by
    rw [hx _ (Strip.rkA_lt hi), hx _ (Strip.rkA_lt hi).le, hy _ (Strip.rkB_lt hi),
      hy _ (Strip.rkB_lt hi).le]
    exact h.ratio i hi
  step i hi := by
    rw [hx _ (Strip.rkA_lt hi), hx _ (Strip.rkA_lt hi).le]
    exact h.step i hi

theorem extends_ (h : T.IsCS x y) : T.Extends (x 0) (x T.len) (y 0) (y T.len) :=
  ⟨x, y, h, rfl, rfl, rfl, rfl⟩

/-- The restriction of a current system to a block. -/
theorem restrict {J : Finset ι} {p q : ℕ} (h : T.IsCS x y) (hJ : T.IsBlockAt J p q) :
    (T.restrict J).IsCS (fun j ↦ x (p + j)) (fun k ↦ y (q + k)) where
  x_ne j hj := by
    rw [hJ.len_restrict] at hj
    exact h.x_ne _ (by have := hJ.leA; omega)
  y_ne k hk := by
    rw [hJ.len_restrict] at hk
    exact h.y_ne _ (by have := hJ.leB; omega)
  ratio i hi := by
    have hi' := hJ.mem_restrict.mp hi
    have := h.ratio i (hJ.mem_α hi')
    rw [hJ.rkA_eq_add hi', hJ.rkB_eq_add hi'] at this
    exact this
  step i hi := by
    have hi' := hJ.mem_restrict.mp hi
    have := h.step i (hJ.mem_α hi')
    rw [hJ.rkA_eq_add hi'] at this
    exact this

theorem restrict_extends {J : Finset ι} {p q : ℕ} (h : T.IsCS x y) (hJ : T.IsBlockAt J p q) :
    (T.restrict J).Extends (x p) (x (p + J.card)) (y q) (y (q + J.card)) := by
  have := (h.restrict hJ).extends_
  rwa [hJ.len_restrict] at this

end IsCS

theorem isCS_swap_iff : T.swap.IsCS y x ↔ T.IsCS x y := ⟨fun h ↦ h.swap, fun h ↦ h.swap⟩

/-- A strip with a label: a current system is a pair of sequences such that every label gives
a jump. -/
theorem isCS_iff_isJump (hm : 1 ≤ T.len) : T.IsCS x y ↔ ∀ i ∈ T.α,
    IsJump (T.ρ i) (x (T.rkA i)) (x (T.rkA i + 1)) (y (T.rkB i)) (y (T.rkB i + 1)) := by
  refine ⟨fun h i hi ↦ h.isJump hi, fun h ↦ ⟨?_, ?_, fun i hi ↦ (h i hi).2.2.2.2.2,
    fun i hi ↦ (h i hi).2.2.2.2.1⟩⟩
  · intro j hj
    rcases Nat.lt_or_ge j T.len with h' | h'
    · obtain ⟨i, hi, rfl⟩ := exists_rkA_eq h'
      exact (h i hi).1
    · obtain ⟨i, hi, e⟩ := exists_rkA_eq (T := T) (j := j - 1) (by omega)
      rw [show j = T.rkA i + 1 by omega]
      exact (h i hi).2.1
  · intro k hk
    rcases Nat.lt_or_ge k T.len with h' | h'
    · obtain ⟨i, hi, rfl⟩ := exists_rkB_eq h'
      exact (h i hi).2.2.1
    · obtain ⟨i, hi, e⟩ := exists_rkB_eq (T := T) (k := k - 1) (by omega)
      rw [show k = T.rkB i + 1 by omega]
      exact (h i hi).2.2.2.1

/-! ## Extension -/

variable {a a' b b' : ZMod 5}

theorem Extends.ne_zero (h : T.Extends a a' b b') : a ≠ 0 ∧ a' ≠ 0 ∧ b ≠ 0 ∧ b' ≠ 0 := by
  obtain ⟨x, y, h, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨h.x_zero_ne, h.x_len_ne, h.y_zero_ne, h.y_len_ne⟩

theorem Extends.swap (h : T.Extends a a' b b') : T.swap.Extends b b' a a' := by
  obtain ⟨x, y, h, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨y, x, h.swap, rfl, by rw [len_swap], rfl, by rw [len_swap]⟩

theorem extends_swap_iff : T.swap.Extends b b' a a' ↔ T.Extends a a' b b' :=
  ⟨fun h ↦ h.swap, fun h ↦ h.swap⟩

/-- `Closed` in terms of `Extends`. -/
theorem closed_iff_extends (εA εB : ℤˣ) :
    T.Closed εA εB ↔ ∃ a b, T.Extends (sg εA * a) a (sg εB * b) b := by
  constructor
  · rintro ⟨x, y, h, h1, h2⟩
    exact ⟨x T.len, y T.len, x, y, h, h1, rfl, h2, rfl⟩
  · rintro ⟨a, b, x, y, h, h1, h2, h3, h4⟩
    exact ⟨x, y, h, by rw [h1, h2], by rw [h3, h4]⟩

theorem Extends.closed {εA εB : ℤˣ} (h : T.Extends a a' b b') (hA : a = sg εA * a')
    (hB : b = sg εB * b') : T.Closed εA εB := by
  subst hA hB
  exact (closed_iff_extends εA εB).mpr ⟨a', b', h⟩

theorem closed_swap_iff (εA εB : ℤˣ) : T.swap.Closed εB εA ↔ T.Closed εA εB := by
  rw [closed_iff_extends, closed_iff_extends, exists_comm]
  simp only [extends_swap_iff]

/-- A strip of length `0` extends exactly the quadruples `(a, a; b, b)` with `a, b ≠ 0`. -/
theorem extends_iff_of_len_zero (h0 : T.len = 0) :
    T.Extends a a' b b' ↔ a' = a ∧ b' = b ∧ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    have hne := h.ne_zero
    obtain ⟨x, y, -, rfl, rfl, rfl, rfl⟩ := h
    rw [h0]
    exact ⟨rfl, rfl, hne.1, hne.2.2.1⟩
  · rintro ⟨rfl, rfl, h1, h2⟩
    have hno : ∀ i, i ∉ T.α := fun i hi ↦ by have := Strip.rkA_lt hi; omega
    exact ⟨fun _ ↦ a', fun _ ↦ b', ⟨fun _ _ ↦ h1, fun _ _ ↦ h2, fun i hi ↦ absurd hi (hno i),
      fun i hi ↦ absurd hi (hno i)⟩, rfl, rfl, rfl, rfl⟩

/-- A strip of length `1` extends exactly the jumps of the ratio of its label. -/
theorem extends_iff_of_len_one (h1 : T.len = 1) {i : ι} (hi : i ∈ T.α) :
    T.Extends a a' b b' ↔ IsJump (T.ρ i) a a' b b' := by
  have hA : T.rkA i = 0 := by have := Strip.rkA_lt hi; omega
  have hB : T.rkB i = 0 := by have := Strip.rkB_lt hi; omega
  constructor
  · rintro ⟨x, y, h, rfl, rfl, rfl, rfl⟩
    have := h.isJump hi
    rw [hA, hB] at this
    rwa [h1]
  · intro h
    refine ⟨fun j ↦ if j = 0 then a else a', fun k ↦ if k = 0 then b else b',
      (isCS_iff_isJump h1.ge).mpr fun i' hi' ↦ ?_, rfl, ?_, rfl, ?_⟩
    · have : i' = i := (rkA_inj hi' hi).mp (by have := Strip.rkA_lt hi'; omega)
      subst this
      rw [hA, hB]
      exact h
    · rw [h1]; rfl
    · rw [h1]; rfl

/-- The restriction to one label extends exactly the jumps of its ratio. -/
theorem extends_restrict_singleton_iff {i : ι} (hi : i ∈ T.α) :
    (T.restrict {i}).Extends a a' b b' ↔ IsJump (T.ρ i) a a' b b' := by
  have hb := isBlockAt_singleton hi
  exact extends_iff_of_len_one (by rw [hb.len_restrict, Finset.card_singleton])
    (hb.mem_restrict.mpr (Finset.mem_singleton_self i))

end Strip
end SignedPermutationSnarks
end GraphPuzzles
