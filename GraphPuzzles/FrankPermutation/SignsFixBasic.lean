module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.Core.Tactics
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Corrections on the two lists: basic facts

Membership in the paths `full a N` and `trim a N`, and the case of one change of sign
(Section 11.2 of *Graph Puzzles IV.9*). The last part constructs links, "next in the list".
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace SignsFix

open PM

/-- The indices of the marks of `full a N`. -/
def InFull (a N : ℕ) : PM → Prop
  | U j => j ≤ a
  | P j => 1 ≤ j ∧ j ≤ a
  | V i => 1 ≤ i ∧ i ≤ N
  | W i => 1 ≤ i ∧ i ≤ N

/-- The indices of the marks of `trim a N`. -/
def InTrim (a N : ℕ) : PM → Prop
  | U j => j ≤ a
  | P j => 1 ≤ j ∧ j ≤ a
  | V i => 1 ≤ i ∧ i ≤ N
  | W i => 1 ≤ i ∧ i < N

theorem mem_full {a N : ℕ} {z : PM} : z ∈ full a N ↔ InFull a N z := by
  cases z <;> simp [full, InFull]

theorem mem_trim {a N : ℕ} {z : PM} : z ∈ trim a N ↔ InTrim a N z := by
  rw [trim, Finset.mem_erase, mem_full]
  cases z <;> simp [InFull, InTrim]
  omega

/-- If the effective corrections change exactly once, between the members `p`, `q` of a pair, then
the list satisfies the conditions of Lemma 8.3. -/
theorem listOK_of_change {X : Finset PM} {r : PM → ℤ} {Pr : PM → PM → Bool} {ε : PM → ℤˣ}
    (inj : Set.InjOn r X) {p q : PM} (hp : p ∈ X) (hq : q ∈ X) (hpq : Pr p q = true)
    (hlt : r p < r q) (hcon : ∀ z ∈ X, ¬ (r p < r z ∧ r z < r q)) (c : ℤˣ)
    (h1 : ∀ z ∈ X, r z ≤ r p → ε z = c) (h2 : ∀ z ∈ X, r p < r z → ε z = -c) :
    ListOK X r Pr ε := by
  constructor
  · intro x hx y hy hxy hno hPr
    rcases le_or_gt (r y) (r p) with h | h
    · rw [h1 y hy h, h1 x hx (by omega)]
    rcases lt_or_ge (r p) (r x) with h' | h'
    · rw [h2 y hy h, h2 x hx h']
    have e1 : x = p := inj hx hp (by have := hno p hp; omega)
    have e2 : y = q := by
      apply inj hy hq
      have a1 := hno q hq
      have a2 := hcon y hy
      rw [e1] at a1
      omega
    rw [e1, e2, hpq] at hPr
    exact absurd hPr (by decide)
  · intro x hx y hy hfst hlst
    rw [h1 x hx (hfst p hp), h2 y hy (lt_of_lt_of_le hlt (hlst q hq))]

/-- The corrections of Section 11.2. -/
def dfix (j₀ N : ℕ) : PM → ℤˣ
  | U j => if j₀ ≤ j then 1 else -1
  | P j => if j₀ + 1 ≤ j then 1 else -1
  | V _ => -1
  | W i => if i = N then 1 else -1

/-- A sequence that decreases at each step up to `a` decreases. -/
theorem desc {f : ℕ → ℤ} {l a : ℕ} (h : ∀ j, l ≤ j → j < a → f (j + 1) < f j) {i j : ℕ}
    (hi : l ≤ i) (hij : i ≤ j) (hj : j ≤ a) : f j ≤ f i ∧ (i < j → f j < f i) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨le_rfl, fun h ↦ absurd h (lt_irrefl _)⟩
  | succ j hij ih =>
    have := ih (by omega)
    have := h j (by omega) (by omega)
    exact ⟨by omega, fun _ ↦ by omega⟩

/-- **Section 11.2**: a vertical stop with `Φ(N) = N`. -/
theorem signsFixed : SignsFixedStatement := by
  intro a N rA rB ha hN hA hAU hVW hWU hB hBU hPhi
  obtain ⟨j₀, hj1, hja, htau, hpi⟩ := hPhi
  refine ⟨dfix j₀ N, ?_, ?_⟩
  · have mU : U j₀ ∈ full a N := mem_full.2 hja
    have mP : P j₀ ∈ full a N := mem_full.2 ⟨hj1, hja⟩
    have pUP := hA.pair _ mU _ mP (by simp [HPair, hj1])
    have hdesc : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ a →
        rA (U j) ≤ rA (U i) ∧ (i < j → rA (U j) < rA (U i)) :=
      fun hi hij hj ↦ desc (f := fun j ↦ rA (U j)) hA.left hi hij hj
    have right : ∀ i < N, rA (U j₀) < rA (rt i) ∧ rA (rt i) < rA (V (i + 1)) := by
      intro i hi
      refine ⟨hpi i hi, (hA.pair _ ?_ _ (mem_full.2 (show InFull a N (V (i + 1)) from ⟨by omega, by omega⟩)) ?_).1⟩
      · unfold rt; split_ifs with h
        · exact mem_full.2 (Nat.zero_le a)
        · exact mem_full.2 ⟨by omega, by omega⟩
      · unfold rt; split_ifs with h
        · simp [HPair, h]
        · simp [HPair]; omega
    have hWN : rA (U j₀) < rA (W N) := by
      have := right (N - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      omega
    refine listOK_of_change hA.inj mU mP (by simp [HPair, hj1]) pUP.1 pUP.2 1 ?_ ?_
    · intro z hz hle
      have hz' := mem_full.1 hz
      cases z with
      | U j =>
        have : j₀ ≤ j := by
          by_contra hlt
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · have := (right 0 (by omega)).1
            simp only [rt, ↓reduceIte] at this
            rw [h0] at hle; omega
          · have := (hdesc h0 (by omega : j ≤ j₀) hja).2 (by omega)
            omega
        simp [eff, lastShift, dfix, this]
      | P j =>
        have h0 : 1 ≤ j := hz'.1
        have h1 : j ≤ a := hz'.2
        have : j₀ + 1 ≤ j := by
          by_contra hlt
          have h2 := (hdesc h0 (by omega : j ≤ j₀) hja).1
          have h3 := (hA.pair (U j) (mem_full.2 h1) _ hz (by simp [HPair, h0])).1
          omega
        simp [eff, lastShift, dfix, this]
      | V i =>
        exfalso
        have h0 : 1 ≤ i := hz'.1
        have h1 : i ≤ N := hz'.2
        have := right (i - 1) (by omega)
        rw [Nat.sub_add_cancel h0] at this
        omega
      | W i =>
        exfalso
        have h0 : 1 ≤ i := hz'.1
        have h1 : i ≤ N := hz'.2
        rcases Nat.lt_or_ge i N with h | h
        · have := (right i h).1
          have e : rt i = W i := by unfold rt; split_ifs <;> [omega; rfl]
          rw [e] at this; omega
        · obtain rfl : i = N := by omega
          omega
    · intro z hz hlt
      have hz' := mem_full.1 hz
      cases z with
      | U j =>
        have h1 : j ≤ a := hz'
        have : ¬ j₀ ≤ j := by
          intro hle
          have := (hdesc hj1 hle h1).1
          omega
        simp [eff, lastShift, dfix, this]
      | P j =>
        have h0 : 1 ≤ j := hz'.1
        have h1 : j ≤ a := hz'.2
        have : ¬ j₀ + 1 ≤ j := by
          intro hle
          have h2 := (hdesc hj1 (by omega : j₀ ≤ j) h1).2 (by omega)
          have h3 := (hA.pair (U j) (mem_full.2 h1) _ hz (by simp [HPair, h0])).2 _ mU
          omega
        simp [eff, lastShift, dfix, this]
      | V i => simp [eff, lastShift, dfix]
      | W i =>
        by_cases h : i = N
        · simp [eff, lastShift, dfix, h]
        · simp [eff, lastShift, dfix, h]
  · have mV : V N ∈ full a N := mem_full.2 ⟨by omega, le_rfl⟩
    have mW : W N ∈ full a N := mem_full.2 ⟨by omega, le_rfl⟩
    have hN1 : 1 ≤ N := by omega
    have pVW := hB.pair _ mV _ mW (by simp [VPair, hN1])
    have asc : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ N →
        rB (V i) ≤ rB (V j) ∧ (i < j → rB (V i) < rB (V j)) := by
      intro i j hi hij hj
      have := desc (f := fun j ↦ -rB (V j)) (l := 1) (a := N)
        (fun j h1 h2 ↦ by have := hB.right j h1 h2; omega) hi hij hj
      exact ⟨by omega, fun h ↦ by have := this.2 h; omega⟩
    refine listOK_of_change hB.inj mV mW (by simp [VPair, hN1]) pVW.1 pVW.2 (-1) ?_ ?_
    · intro z hz hle
      have hz' := mem_full.1 hz
      cases z with
      | U j =>
        have h1 : j ≤ a := hz'
        have : j₀ ≤ j := by
          rcases Nat.lt_or_ge j a with h | h
          · refine (htau j h).1 (lt_of_le_of_ne hle fun e ↦ ?_)
            exact absurd (hB.inj hz mV e) (by simp)
          · omega
        simp [eff, leftShift, isLeft, dfix, this]
      | P j =>
        have h0 : 1 ≤ j := hz'.1
        have h1 : j ≤ a := hz'.2
        have : j₀ + 1 ≤ j := by
          have h3 := (hB.pair (U (j - 1)) (mem_full.2 (by simp only [InFull]; omega)) _ hz
            (by simp [VPair]; omega)).1
          have := (htau (j - 1) (by omega)).1 (by omega)
          omega
        simp [eff, leftShift, isLeft, dfix, this]
      | V i => simp [eff, leftShift, isLeft, dfix]
      | W i =>
        have : i ≠ N := by rintro rfl; omega
        simp [eff, leftShift, isLeft, dfix, this]
    · intro z hz hlt
      have hz' := mem_full.1 hz
      cases z with
      | U j =>
        have h1 : j ≤ a := hz'
        have : ¬ j₀ ≤ j := by
          intro hle
          rcases Nat.lt_or_ge j a with h | h
          · have := (htau j h).2 hle
            omega
          · obtain rfl : j = a := by omega
            have := hBU _ mV
            omega
        simp [eff, leftShift, isLeft, dfix, this]
      | P j =>
        have h0 : 1 ≤ j := hz'.1
        have h1 : j ≤ a := hz'.2
        have : ¬ j₀ + 1 ≤ j := by
          intro hle
          have h3 := (hB.pair (U (j - 1)) (mem_full.2 (by simp only [InFull]; omega)) _ hz
            (by simp [VPair]; omega)).2 _ mV
          have := (htau (j - 1) (by omega)).2 (by omega)
          omega
        simp [eff, leftShift, isLeft, dfix, this]
      | V i =>
        exfalso
        have := (asc hz'.1 hz'.2 le_rfl).1
        omega
      | W i =>
        have h0 : 1 ≤ i := hz'.1
        have h1 : i ≤ N := hz'.2
        have : i = N := by
          by_contra hne
          have h2 := (asc h0 h1 le_rfl).2 (by omega)
          have h3 := (hB.pair (V i) (mem_full.2 ⟨h0, h1⟩) _ hz (by simp [VPair, h0])).2 _ mV
          omega
        simp [eff, leftShift, isLeft, dfix, this]

/-! ### Links -/

/-- `y` is the next label after `x` in the list `X`. -/
def Nxt (X : Finset PM) (r : PM → ℤ) (x y : PM) : Prop :=
  x ∈ X ∧ y ∈ X ∧ r x < r y ∧ ∀ z ∈ X, ¬ (r x < r z ∧ r z < r y)

theorem exists_next {X : Finset PM} {r : PM → ℤ} {x w : PM} (hx : x ∈ X) (hw : w ∈ X)
    (h : r x < r w) : ∃ y, Nxt X r x y := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (X.filter fun z ↦ r x < r z) r
    ⟨w, Finset.mem_filter.2 ⟨hw, h⟩⟩
  rw [Finset.mem_filter] at hy
  refine ⟨y, hx, hy.1, hy.2, fun z hz hh ↦ ?_⟩
  have := hmin z (Finset.mem_filter.2 ⟨hz, hh.1⟩)
  omega

theorem exists_prev {X : Finset PM} {r : PM → ℤ} {x w : PM} (hx : x ∈ X) (hw : w ∈ X)
    (h : r w < r x) : ∃ y, Nxt X r y x := by
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (X.filter fun z ↦ r z < r x) r
    ⟨w, Finset.mem_filter.2 ⟨hw, h⟩⟩
  rw [Finset.mem_filter] at hy
  refine ⟨y, hy.1, hx, hy.2, fun z hz hh ↦ ?_⟩
  have := hmax z (Finset.mem_filter.2 ⟨hz, hh.2⟩)
  omega

theorem Nxt.right_unique {X : Finset PM} {r : PM → ℤ} (inj : Set.InjOn r X) {x y y' : PM}
    (h : Nxt X r x y) (h' : Nxt X r x y') : y = y' := by
  apply inj h.2.1 h'.2.1
  have a1 := h.2.2.2 y' h'.2.1
  have a2 := h'.2.2.2 y h.2.1
  have a3 := h.2.2.1
  have a4 := h'.2.2.1
  omega

theorem Nxt.left_unique {X : Finset PM} {r : PM → ℤ} (inj : Set.InjOn r X) {x x' y : PM}
    (h : Nxt X r x y) (h' : Nxt X r x' y) : x = x' := by
  apply inj h.1 h'.1
  have a1 := h.2.2.2 x' h'.1
  have a2 := h'.2.2.2 x h.1
  have a3 := h.2.2.1
  have a4 := h'.2.2.1
  omega

/-- A relation in which every element has at most one partner defines an involution. -/
theorem exists_link (L : PM → PM → Prop) (hr : ∀ x y y', L x y → L x y' → y = y')
    (hl : ∀ x x' y, L x y → L x' y → x = x') (hd : ∀ x y z, L x y → ¬ L y z) :
    ∃ f : PM → PM, (∀ x, f (f x) = x) ∧ (∀ x y, L x y → f x = y) ∧
      ∀ x, f x = x ∨ L x (f x) ∨ L (f x) x := by
  classical
  let f : PM → PM := fun x ↦ if h : ∃ y, L x y then h.choose else
    if h' : ∃ y, L y x then h'.choose else x
  have f1 : ∀ x y, L x y → f x = y := by
    intro x y h
    have hx : ∃ y, L x y := ⟨y, h⟩
    simp only [f, hx, ↓reduceDIte]
    exact hr _ _ _ hx.choose_spec h
  have f2 : ∀ x y, L x y → f y = x := by
    intro x y h
    have hn : ¬ ∃ z, L y z := fun ⟨z, hz⟩ ↦ hd _ _ _ h hz
    have hx : ∃ x, L x y := ⟨x, h⟩
    simp only [f, hn, hx, ↓reduceDIte]
    exact hl _ _ _ hx.choose_spec h
  have f3 : ∀ x, f x = x ∨ L x (f x) ∨ L (f x) x := by
    intro x
    by_cases h : ∃ y, L x y
    · obtain ⟨y, hy⟩ := h
      rw [f1 x y hy]; exact .inr (.inl hy)
    by_cases h' : ∃ y, L y x
    · obtain ⟨y, hy⟩ := h'
      rw [f2 y x hy]; exact .inr (.inr hy)
    left; simp only [f, h, h', ↓reduceDIte]
  refine ⟨f, fun x ↦ ?_, f1, f3⟩
  rcases f3 x with h | h | h
  · rw [h, h]
  · exact f2 _ _ h
  · exact f1 _ _ h

/-- Modulo two, the size of a set closed under an involution is the number of its fixed points. -/
theorem card_fixed {T : Finset PM} {f : PM → PM} (hT : ∀ x ∈ T, f x ∈ T)
    (hf : ∀ x, f (f x) = x) : Even (T.card + (T.filter fun x ↦ f x = x).card) := by
  have h : ∑ x ∈ T.filter (fun x ↦ ¬ f x = x), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ ↦ f x) (fun _ _ ↦ by decide) ?_ ?_ ?_
    · intro x hx _
      exact (Finset.mem_filter.1 hx).2
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hT x hx.1, fun h ↦ hx.2 ?_⟩
      rw [hf] at h; exact h.symm
    · intro x _; exact hf x
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even] at h
  have := Finset.card_filter_add_card_filter_not (s := T) (fun x ↦ f x = x)
  rw [← this, add_right_comm]
  exact Even.add ⟨_, rfl⟩ h

end SignsFix
end FrankPermutation
end GraphPuzzles
