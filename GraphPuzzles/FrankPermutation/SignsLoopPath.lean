module

public import GraphPuzzles.FrankPermutation.SignsLoopList

@[expose] public section

/-!
# The ordinary labels and the two lists

The path `trim a N`, the set `ord a N` of its ordinary labels (all labels except `U a` and `V 1`),
the signs `hs` and `ts` of the labels in the two lists (`bm:eq:ht`), and the restriction of the
lists of `full a N` to `trim a N`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace SignsLoop

open PM

/-- The sign `h`: `1` on the first and `-1` on the second members of the horizontal pairs. -/
def hs : PM → ℤˣ
  | U _ => 1
  | P _ => -1
  | V _ => -1
  | W _ => 1

/-- The sign `t`: `1` on the first and `-1` on the second members of the vertical pairs. -/
def ts : PM → ℤˣ
  | U _ => 1
  | P _ => -1
  | V _ => 1
  | W _ => -1

section mem

variable {a N : ℕ}

@[simp] theorem mem_full_U (j : ℕ) : U j ∈ full a N ↔ j ≤ a := by
  simp [full]

@[simp] theorem mem_full_P (j : ℕ) : P j ∈ full a N ↔ 1 ≤ j ∧ j ≤ a := by
  simp [full]

@[simp] theorem mem_full_V (i : ℕ) : V i ∈ full a N ↔ 1 ≤ i ∧ i ≤ N := by
  simp [full]

@[simp] theorem mem_full_W (i : ℕ) : W i ∈ full a N ↔ 1 ≤ i ∧ i ≤ N := by
  simp [full]

@[simp] theorem mem_trim_U (j : ℕ) : U j ∈ trim a N ↔ j ≤ a := by
  simp [trim]

@[simp] theorem mem_trim_P (j : ℕ) : P j ∈ trim a N ↔ 1 ≤ j ∧ j ≤ a := by
  simp [trim]

@[simp] theorem mem_trim_V (i : ℕ) : V i ∈ trim a N ↔ 1 ≤ i ∧ i ≤ N := by
  simp [trim]

@[simp] theorem mem_trim_W (i : ℕ) : W i ∈ trim a N ↔ 1 ≤ i ∧ i < N := by
  simp only [trim, Finset.mem_erase, mem_full_W, ne_eq, W.injEq]
  omega

theorem trim_subset : trim a N ⊆ full a N := Finset.erase_subset _ _

theorem mem_trim_of_mem_full {x : PM} (hx : x ∈ full a N) (h : x ≠ W N) : x ∈ trim a N :=
  Finset.mem_erase.2 ⟨h, hx⟩

end mem

/-- The ordinary labels: those whose corrections are not prescribed. -/
def ord (a N : ℕ) : Finset PM :=
  (Finset.range a).image U ∪ (Finset.range a).image (fun j ↦ P (j + 1)) ∪
    (Finset.Ico 1 N).image (fun i ↦ V (i + 1)) ∪ (Finset.Ico 1 N).image W

theorem mem_ord {a N : ℕ} (x : PM) : x ∈ ord a N ↔ x ∈ trim a N ∧ x ≠ U a ∧ x ≠ V 1 := by
  cases x with
  | U j => simp [ord]; omega
  | P j =>
    simp only [ord, Finset.mem_union, Finset.mem_image, Finset.mem_range, reduceCtorEq, and_false,
      exists_false, or_false, false_or, P.injEq, mem_trim_P, ne_eq, not_false_eq_true, and_true]
    exact ⟨by rintro ⟨i, h1, h2⟩; omega, fun h ↦ ⟨j - 1, by omega, by omega⟩⟩
  | V j =>
    simp only [ord, Finset.mem_union, Finset.mem_image, Finset.mem_Ico, reduceCtorEq, and_false,
      exists_false, or_false, false_or, V.injEq, mem_trim_V, ne_eq, not_false_eq_true, true_and]
    exact ⟨by rintro ⟨i, h1, h2⟩; omega, fun h ↦ ⟨j - 1, by omega, by omega⟩⟩
  | W j => simp [ord]

theorem sum_ord (a N : ℕ) (F : PM → ℤ) :
    ∑ x ∈ ord a N, F x = ∑ j ∈ Finset.range a, (F (U j) + F (P (j + 1))) +
      ∑ i ∈ Finset.Ico 1 N, (F (V (i + 1)) + F (W i)) := by
  unfold ord
  rw [Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image,
    Finset.sum_image, Finset.sum_image, Finset.sum_add_distrib, Finset.sum_add_distrib]
  · ring
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨k, -, hk⟩ := hy
    cases hk
  · rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_union, Finset.mem_image] at hx hy
    obtain ⟨k, -, rfl⟩ := hy
    rcases hx with ⟨i, -, hk⟩ | ⟨i, -, hk⟩ <;> cases hk
  · rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_union, Finset.mem_image] at hx hy
    obtain ⟨k, -, rfl⟩ := hy
    rcases hx with (⟨i, -, hk⟩ | ⟨i, -, hk⟩) | ⟨i, -, hk⟩ <;> cases hk

/-- A signed sum over a part of a set of ordinary labels, written with the indicator of the set. -/
theorem sum_part (a N : ℕ) (T : Finset PM) (hT : T ⊆ ord a N) (Q : PM → Prop) [DecidablePred Q]
    (s : PM → ℤˣ) :
    ∑ x ∈ T with Q x, (s x : ℤ) =
      ∑ x ∈ ord a N, if Q x then (if x ∈ T then (s x : ℤ) else 0) else 0 := by
  have e1 : ∑ x ∈ ord a N, (if Q x then (if x ∈ T then (s x : ℤ) else 0) else 0) =
      ∑ x ∈ T, if Q x then (if x ∈ T then (s x : ℤ) else 0) else 0 := by
    symm
    refine Finset.sum_subset hT fun x _ hx ↦ ?_
    simp [hx]
  rw [e1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]

/-! ### Restriction of the lists to `trim a N` -/

theorem ListA.toTrim {a N : ℕ} {r : PM → ℤ} (h : ListA a N (full a N) r) :
    ListA a N (trim a N) r where
  inj := h.inj.mono trim_subset
  pair x hx y hy hp := ⟨(h.pair x (trim_subset hx) y (trim_subset hy) hp).1,
    fun z hz ↦ (h.pair x (trim_subset hx) y (trim_subset hy) hp).2 z (trim_subset hz)⟩
  left := h.left
  right := h.right
  last z hz := h.last z (trim_subset hz)

theorem ListB.toTrim {a N : ℕ} {r : PM → ℤ} (h : ListB a N (full a N) r) :
    ListB a N (trim a N) r where
  inj := h.inj.mono trim_subset
  pair x hx y hy hp := ⟨(h.pair x (trim_subset hx) y (trim_subset hy) hp).1,
    fun z hz ↦ (h.pair x (trim_subset hx) y (trim_subset hy) hp).2 z (trim_subset hz)⟩
  left := h.left
  right := h.right
  first := h.first
  last z hz := h.last z (trim_subset hz)

/-! ### Pairs -/

theorem HPair.signs {x y : PM} (h : HPair x y = true) : hs x = 1 ∧ hs y = -1 := by
  cases x <;> cases y <;> simp_all [HPair, hs]

theorem VPair.signs {x y : PM} (h : VPair x y = true) : ts x = 1 ∧ ts y = -1 := by
  cases x <;> cases y <;> simp_all [VPair, ts]

/-- A label of sign `h = 1` other than `U a` or not is the first member of a horizontal pair. -/
theorem exists_HPair_right {a N : ℕ} (hN : 1 ≤ N) {x : PM} (hx : x ∈ trim a N) (h : hs x = 1) :
    ∃ y ∈ trim a N, HPair x y = true := by
  cases x with
  | U j =>
    rw [mem_trim_U] at hx
    by_cases hj : j = 0
    · exact ⟨V 1, by simp [hN], by simp [HPair, hj]⟩
    · exact ⟨P j, by simp; omega, by simp [HPair]; omega⟩
  | P j => exact absurd h.symm one_ne_neg_one
  | V j => exact absurd h.symm one_ne_neg_one
  | W j =>
    rw [mem_trim_W] at hx
    exact ⟨V (j + 1), by simp; omega, by simp [HPair]; omega⟩

theorem exists_HPair_left {a N : ℕ} {x : PM} (hx : x ∈ trim a N) (h : hs x = -1) :
    ∃ y ∈ trim a N, HPair y x = true := by
  cases x with
  | U j => exact absurd h one_ne_neg_one
  | W j => exact absurd h one_ne_neg_one
  | P j =>
    rw [mem_trim_P] at hx
    exact ⟨U j, by simp; omega, by simp [HPair]; omega⟩
  | V j =>
    rw [mem_trim_V] at hx
    by_cases hj : j = 1
    · exact ⟨U 0, by simp, by simp [HPair, hj]⟩
    · exact ⟨W (j - 1), by simp; omega, by simp [HPair]; omega⟩

/-- In the second list `U a` and `V N` are single labels. -/
theorem exists_VPair_right {a N : ℕ} {x : PM} (hx : x ∈ trim a N) (h : ts x = 1) (h1 : x ≠ U a)
    (h2 : x ≠ V N) : ∃ y ∈ trim a N, VPair x y = true := by
  cases x with
  | U j =>
    rw [mem_trim_U] at hx
    rw [ne_eq, U.injEq] at h1
    exact ⟨P (j + 1), by simp; omega, by simp [VPair]⟩
  | P j => exact absurd h.symm one_ne_neg_one
  | W j => exact absurd h.symm one_ne_neg_one
  | V j =>
    rw [mem_trim_V] at hx
    rw [ne_eq, V.injEq] at h2
    exact ⟨W j, by simp; omega, by simp [VPair]; omega⟩

theorem exists_VPair_left {a N : ℕ} {x : PM} (hx : x ∈ trim a N) (h : ts x = -1) :
    ∃ y ∈ trim a N, VPair y x = true ∧ y ≠ U a ∧ y ≠ V N := by
  cases x with
  | U j => exact absurd h one_ne_neg_one
  | V j => exact absurd h one_ne_neg_one
  | P j =>
    rw [mem_trim_P] at hx
    exact ⟨U (j - 1), by simp; omega, by simp [VPair]; omega, by simp; omega, by simp⟩
  | W j =>
    rw [mem_trim_W] at hx
    exact ⟨V j, by simp; omega, by simp [VPair]; omega, by simp, by simp; omega⟩

theorem sign_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

end SignsLoop
end FrankPermutation
end GraphPuzzles
