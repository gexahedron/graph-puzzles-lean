module

public import GraphPuzzles.PfaffianPermutation.Statements

@[expose] public section

/-!
# Walks of a symmetric relation, two-colourings and shortest odd closed walks

`Wk A k x y`: there is a walk of length `k` from `x` to `y`. A symmetric relation without a closed
walk of odd length has a proper two-colouring (`exists_two_colouring`); a closed walk of the
least odd length has distinct vertices and no chord (`shortest`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriIndep

variable {α : Type} {A : α → α → Prop}

/-- A walk of length `k` from `x` to `y`. -/
def Wk (A : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, Wk A k x z ∧ A z y

theorem Wk.one {x y : α} (h : A x y) : Wk A 1 x y := ⟨x, rfl, h⟩

theorem Wk.trans {k l : ℕ} {x y z : α} (h : Wk A k x y) (h' : Wk A l y z) : Wk A (k + l) x z := by
  induction l generalizing z with
  | zero =>
    have e : y = z := h'
    exact e ▸ h
  | succ l ih =>
    obtain ⟨w, hw, hz⟩ := h'
    exact ⟨w, ih hw, hz⟩

theorem Wk.symm (hs : ∀ x y, A x y → A y x) {k : ℕ} {x y : α} (h : Wk A k x y) : Wk A k y x := by
  induction k generalizing y with
  | zero => exact Eq.symm h
  | succ k ih =>
    obtain ⟨w, hw, hz⟩ := h
    have h1 := (Wk.one (hs _ _ hz)).trans (ih hw)
    rwa [Nat.add_comm] at h1

/-- The vertices of a walk. -/
theorem Wk.exists_fun {k : ℕ} {x y : α} (h : Wk A k x y) :
    ∃ d : ℕ → α, d 0 = x ∧ d k = y ∧ ∀ i < k, A (d i) (d (i + 1)) := by
  induction k generalizing y with
  | zero => exact ⟨fun _ ↦ x, rfl, h, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨w, hw, hz⟩ := h
    obtain ⟨d, h0, hk, hd⟩ := ih hw
    refine ⟨fun i ↦ if i ≤ k then d i else y, by simpa using h0, by simp, fun i hi ↦ ?_⟩
    rcases Nat.lt_or_ge i k with h1 | h1
    · have h2 : i ≤ k := h1.le
      have h3 : i + 1 ≤ k := h1
      simpa only [h2, h3, ↓reduceIte] using hd i h1
    · have h2 : i = k := by omega
      subst h2
      have h3 : ¬ i + 1 ≤ i := by omega
      simpa only [le_refl, h3, ↓reduceIte, hk] using hz

/-- A segment of a walk. -/
theorem wk_of_fun {k : ℕ} {d : ℕ → α} (hd : ∀ i < k, A (d i) (d (i + 1))) (i l : ℕ)
    (h : i + l ≤ k) : Wk A l (d i) (d (i + l)) := by
  induction l with
  | zero => exact rfl
  | succ l ih => exact ⟨d (i + l), ih (by omega), hd _ (by omega)⟩

/-- Without a closed walk of odd length there is a proper two-colouring. -/
theorem exists_two_colouring (hs : ∀ x y, A x y → A y x)
    (h : ∀ k x, k % 2 = 1 → ¬ Wk A k x x) : ∃ c : α → Prop, ∀ x y, A x y → ¬ (c x ↔ c y) := by
  let s : Setoid α := ⟨fun x y ↦ ∃ k, Wk A k x y, fun _ ↦ ⟨0, rfl⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, hk.symm hs⟩, fun ⟨k, hk⟩ ⟨l, hl⟩ ↦ ⟨k + l, hk.trans hl⟩⟩
  let r : α → α := fun x ↦ (Quotient.mk s x).out
  have hr : ∀ x, ∃ k, Wk A k (r x) x := fun x ↦ Quotient.exact (Quotient.out_eq (Quotient.mk s x))
  refine ⟨fun x ↦ ∃ k, k % 2 = 0 ∧ Wk A k (r x) x, fun x y hxy hc ↦ ?_⟩
  have e : r x = r y := congrArg Quotient.out (Quotient.sound (s := s) ⟨1, Wk.one hxy⟩)
  have key : ∀ k l, Wk A k (r x) x → Wk A l (r y) y → k % 2 = l % 2 → False := by
    intro k l hk hl hkl
    rw [← e] at hl
    exact h (k + 1 + l) (r x) (by omega) ((hk.trans (Wk.one hxy)).trans (hl.symm hs))
  obtain ⟨k, hk⟩ := hr x
  obtain ⟨l, hl⟩ := hr y
  by_cases hx : ∃ k, k % 2 = 0 ∧ Wk A k (r x) x
  · obtain ⟨k', h1, h2⟩ := hx
    obtain ⟨l', h3, h4⟩ := hc.1 ⟨k', h1, h2⟩
    exact key k' l' h2 h4 (by omega)
  · have h1 : k % 2 ≠ 0 := fun h' ↦ hx ⟨k, h', hk⟩
    have h2 : l % 2 ≠ 0 := fun h' ↦ hx (hc.2 ⟨l, h', hl⟩)
    exact key k l hk hl (by omega)

/-- In a closed walk of the least odd length `m`, two vertices at positions `i < j < m` are
distinct, and they are adjacent only if the positions are successive modulo `m`. -/
theorem shortest (hs : ∀ x y, A x y → A y x) {m : ℕ} (hm : m % 2 = 1)
    (hmin : ∀ k < m, k % 2 = 1 → ∀ x, ¬ Wk A k x x) {d : ℕ → α} (h0 : d m = d 0)
    (hd : ∀ i < m, A (d i) (d (i + 1))) {i j : ℕ} (hij : i < j) (hj : j < m) :
    d i ≠ d j ∧ (A (d i) (d j) → j = i + 1 ∨ (i = 0 ∧ j + 1 = m)) := by
  have h1 : Wk A (j - i) (d i) (d j) := by
    have := wk_of_fun hd i (j - i) (by omega)
    rwa [show i + (j - i) = j by omega] at this
  have h2 : Wk A i (d 0) (d i) := by
    have := wk_of_fun hd 0 i (by omega)
    rwa [Nat.zero_add] at this
  have h3 : Wk A (m - j) (d j) (d 0) := by
    have := wk_of_fun hd j (m - j) (by omega)
    rwa [show j + (m - j) = m by omega, h0] at this
  constructor
  · intro e
    rcases Nat.mod_two_eq_zero_or_one (j - i) with hp | hp
    · rw [← e] at h3
      exact hmin (i + (m - j)) (by omega) (by omega) _ (h2.trans h3)
    · rw [← e] at h1
      exact hmin (j - i) (by omega) hp _ h1
  · intro ha
    by_contra hc
    rcases Nat.mod_two_eq_zero_or_one (j - i) with hp | hp
    · exact hmin (j - i + 1) (by omega) (by omega) _ (h1.trans (Wk.one (hs _ _ ha)))
    · exact hmin (i + 1 + (m - j)) (by omega) (by omega) _ ((h2.trans (Wk.one ha)).trans h3)

end TriIndep
end PfaffianPermutation
end GraphPuzzles
