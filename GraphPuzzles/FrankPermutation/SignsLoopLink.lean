module

public import GraphPuzzles.FrankPermutation.SignsLoopPath

@[expose] public section

/-!
# The links of the two lists

`RA` and `RB` are the links of the lists `𝒜` and `ℬ` of `trim a N`. The proposition `cut` is true
in the trimmed case, where `V N` is a single label of `ℬ` that has a requirement; in case (i) it is
false, and `V N` can be linked with the label before it.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace SignsLoop

open PM

/-- The links of the first list. -/
def RA (a N : ℕ) (r : PM → ℤ) (x y : PM) : Prop :=
  Next (trim a N) r x y ∧ (x ∈ ord a N ∧ hs x = -1) ∧ (y ∈ ord a N ∧ hs y = 1)

/-- The links of the second list. -/
def RB (a N : ℕ) (r : PM → ℤ) (cut : Prop) (x y : PM) : Prop :=
  Next (trim a N) r x y ∧ (x ∈ ord a N ∧ ts x = -1) ∧ (y ∈ ord a N ∧ ts y = 1) ∧
    ¬ (cut ∧ y = V N)

variable {a N : ℕ} {r : PM → ℤ} {cut : Prop}

theorem isLink_RA (inj : Set.InjOn r (trim a N)) : IsLink (ord a N) hs (RA a N r) where
  left h := h.2.1
  right h := h.2.2
  right_unique h h' := h.1.right_unique inj h'.1
  left_unique h h' := h.1.left_unique inj h'.1

theorem isLink_RB (inj : Set.InjOn r (trim a N)) : IsLink (ord a N) ts (RB a N r cut) where
  left h := h.2.1
  right h := h.2.2.1
  right_unique h h' := h.1.right_unique inj h'.1
  left_unique h h' := h.1.left_unique inj h'.1

theorem ne_of_sign {s : PM → ℤˣ} {x y : PM} (hx : s x = 1) (hy : s y = -1) : x ≠ y := by
  rintro rfl
  rw [hx] at hy
  exact one_ne_neg_one hy

theorem lt_of_le_ne {X : Finset PM} (inj : Set.InjOn r X) {x y : PM} (hx : x ∈ X) (hy : y ∈ X)
    (h : r x ≤ r y) (hne : x ≠ y) : r x < r y :=
  lt_of_le_of_ne h fun e ↦ hne (inj hx hy e)

/-- A label other than `x` is not before `y` or is not after `x`, if `y` follows `x`. -/
theorem Next.le_iff {X : Finset PM} (inj : Set.InjOn r X) {x y c : PM} (h : Next X r x y)
    (hc : c ∈ X) (hne : c ≠ x) : r y ≤ r c ↔ r x ≤ r c := by
  have h1 := h.2.2.1
  have h2 := h.2.2.2 c hc
  constructor
  · intro h3
    omega
  · intro h3
    have := lt_of_le_ne inj h.1 hc h3 hne.symm
    omega

/-! ### The first list -/

theorem A_next (h : ListA a N (trim a N) r) {x y : PM} (hx : x ∈ trim a N)
    (hy : y ∈ trim a N) (hp : HPair x y = true) : Next (trim a N) r x y :=
  ⟨hx, hy, h.pair x hx y hy hp⟩

theorem A_next_single (h : ListA a N (trim a N) r) (hN : 1 ≤ N) {x y : PM}
    (hn : Next (trim a N) r x y) (hp : HPair x y = false) :
    (x ∈ ord a N ∧ hs x = -1) ∧ hs y = 1 ∧ (y = U a ∨ y ∈ ord a N) := by
  have hx : hs x = -1 := by
    rcases sign_cases (hs x) with e | e
    · obtain ⟨y', hy', hp'⟩ := exists_HPair_right hN hn.1 e
      rw [hn.right_unique h.inj (A_next h hn.1 hy' hp'), hp'] at hp
      cases hp
    · exact e
  have hy : hs y = 1 := by
    rcases sign_cases (hs y) with e | e
    · exact e
    · obtain ⟨x', hx', hp'⟩ := exists_HPair_left hn.2.1 e
      rw [hn.left_unique h.inj (A_next h hx' hn.2.1 hp'), hp'] at hp
      cases hp
  have h1 : x ≠ V 1 := by
    rintro rfl
    have := h.last y hn.2.1
    have := hn.2.2.1
    omega
  refine ⟨⟨(mem_ord x).2 ⟨hn.1, (ne_of_sign (s := hs) rfl hx).symm, h1⟩, hx⟩, hy, ?_⟩
  by_cases hya : y = U a
  · exact Or.inl hya
  · exact Or.inr ((mem_ord y).2 ⟨hn.2.1, hya, ne_of_sign hy rfl⟩)

/-- The first label of the first list is a first member of a pair. -/
theorem A_first_sign (h : ListA a N (trim a N) r) {x : PM} (hx : x ∈ trim a N)
    (hmin : ∀ z ∈ trim a N, r x ≤ r z) : hs x = 1 := by
  rcases sign_cases (hs x) with e | e
  · exact e
  · obtain ⟨x', hx', hp'⟩ := exists_HPair_left hx e
    have := (A_next h hx' hx hp').2.2.1
    have := hmin x' hx'
    omega

theorem A_lt_U0 (h : ListA a N (trim a N) r) (hN : 1 ≤ N) {z : PM} (hz : z ∈ trim a N)
    (h0 : z ≠ U 0) (h1 : z ≠ V 1) : r z < r (U 0) := by
  have hV : V 1 ∈ trim a N := by simp [hN]
  have hn := A_next h (x := U 0) (y := V 1) (by simp) hV rfl
  have h2 := lt_of_le_ne h.inj hz hV (h.last z hz) h1
  have h3 := hn.2.2.2 z hz
  have h4 : r z ≤ r (U 0) := by omega
  exact lt_of_le_ne h.inj hz hn.1 h4 h0

theorem A_left_anti (h : ListA a N (trim a N) r) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ a) : r (U j) < r (U i) := by
  induction j, hij using Nat.le_induction with
  | base => exact h.left i hi (by omega)
  | succ j hij' ih => exact (h.left j (by omega) (by omega)).trans (ih (by omega))

/-- A label without a link in the first list precedes `U a`. -/
theorem A_fixed_le (h : ListA a N (trim a N) r) (hN : 1 ≤ N) {x : PM} (hx : x ∈ ord a N)
    (hR : ∀ y, ¬ RA a N r x y ∧ ¬ RA a N r y x) : r x ≤ r (U a) := by
  have hx' := (mem_ord x).1 hx
  have hU : U a ∈ trim a N := by simp
  by_contra hlt
  rw [not_le] at hlt
  rcases sign_cases (hs x) with e | e
  · obtain ⟨p, hp, -⟩ := exists_prev hx'.1 hU hlt
    have hpair : HPair p x = false := by
      rw [← Bool.not_eq_true]
      exact fun hh ↦ one_ne_neg_one (e.symm.trans (HPair.signs hh).2)
    exact (hR p).2 ⟨hp, (A_next_single h hN hp hpair).1, hx, e⟩
  · have hV : V 1 ∈ trim a N := by simp [hN]
    obtain ⟨y, hy, -⟩ := exists_next hx'.1 hV (lt_of_le_ne h.inj hx'.1 hV (h.last x hx'.1) hx'.2.2)
    have hpair : HPair x y = false := by
      rw [← Bool.not_eq_true]
      exact fun hh ↦ one_ne_neg_one ((HPair.signs hh).1.symm.trans e)
    obtain ⟨h1, h2, h3⟩ := A_next_single h hN hy hpair
    rcases h3 with rfl | h3
    · have := hy.2.2.1
      omega
    · exact (hR y).1 ⟨hy, h1, h3, h2⟩

/-! ### The second list -/

theorem B_next (h : ListB a N (trim a N) r) {x y : PM} (hx : x ∈ trim a N)
    (hy : y ∈ trim a N) (hp : VPair x y = true) : Next (trim a N) r x y :=
  ⟨hx, hy, h.pair x hx y hy hp⟩

theorem B_right_mono (h : ListB a N (trim a N) r) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ N) : r (V i) < r (V j) := by
  induction j, hij using Nat.le_induction with
  | base => exact h.right i hi (by omega)
  | succ j hij' ih => exact (ih (by omega)).trans (h.right j (by omega) (by omega))

theorem B_left_anti (h : ListB a N (trim a N) r) {i j : ℕ} (hij : i < j)
    (hj : j < a) : r (U j) < r (U i) := by
  induction j, hij using Nat.le_induction with
  | base => exact h.left i (by omega)
  | succ j hij' ih => exact (h.left j (by omega)).trans (ih (by omega))

/-- `V 1` precedes all labels other than `U a`. -/
theorem B_V1_le (h : ListB a N (trim a N) r) {z : PM} (hz : z ∈ trim a N) (hne : z ≠ U a) :
    r (V 1) ≤ r z := by
  cases z with
  | U j =>
    rw [mem_trim_U] at hz
    rw [ne_eq, U.injEq] at hne
    exact (h.first j (by omega)).le
  | P j =>
    have hz' := (mem_trim_P j).1 hz
    have h1 := (B_next h (x := U (j - 1)) (by simp; omega) hz (by simp [VPair]; omega)).2.2.1
    have h2 := h.first (j - 1) (by omega)
    omega
  | V i =>
    have hz' := (mem_trim_V i).1 hz
    rcases Nat.eq_or_lt_of_le hz'.1 with e | e
    · rw [e]
    · exact (B_right_mono h le_rfl e hz'.2).le
  | W i =>
    have hz' := (mem_trim_W i).1 hz
    have h1 := (B_next h (x := V i) (by simp; omega) hz (by simp [VPair]; omega)).2.2.1
    rcases Nat.eq_or_lt_of_le hz'.1 with e | e
    · subst e
      omega
    · have := B_right_mono h le_rfl e hz'.2.le
      omega

theorem B_next_single (h : ListB a N (trim a N) r) (hN : 1 ≤ N)
    (hU : ∀ z ∈ trim a N, r (U a) ≤ r z) {x y : PM} (hn : Next (trim a N) r x y)
    (hp : VPair x y = false) (hxa : x ≠ U a) :
    (y ∈ ord a N ∧ ts y = 1) ∧ (x ≠ V N → x ∈ ord a N ∧ ts x = -1) := by
  have hV : V 1 ∈ trim a N := by simp [hN]
  have hy : ts y = 1 := by
    rcases sign_cases (ts y) with e | e
    · exact e
    · obtain ⟨x', hx', hp', -⟩ := exists_VPair_left hn.2.1 e
      rw [hn.left_unique h.inj (B_next h hx' hn.2.1 hp'), hp'] at hp
      cases hp
  have hlt := hn.2.2.1
  refine ⟨⟨(mem_ord y).2 ⟨hn.2.1, ?_, ?_⟩, hy⟩, fun hxN ↦ ?_⟩
  · rintro rfl
    have := hU x hn.1
    omega
  · rintro rfl
    have := B_V1_le h hn.1 hxa
    omega
  · have hx : ts x = -1 := by
      rcases sign_cases (ts x) with e | e
      · obtain ⟨y', hy', hp'⟩ := exists_VPair_right hn.1 e hxa hxN
        rw [hn.right_unique h.inj (B_next h hn.1 hy' hp'), hp'] at hp
        cases hp
      · exact e
    exact ⟨(mem_ord x).2 ⟨hn.1, hxa, (ne_of_sign (s := ts) rfl hx).symm⟩, hx⟩

/-- A label without a link in the second list that does not come after `V N` is `V N` or the label
before it, and this occurs in the trimmed case only. -/
theorem B_fixed_le (h : ListB a N (trim a N) r) (hN : 1 ≤ N)
    (hU : ∀ z ∈ trim a N, r (U a) ≤ r z) {x : PM} (hx : x ∈ ord a N)
    (hR : ∀ y, ¬ RB a N r cut x y ∧ ¬ RB a N r cut y x) (hle : r x ≤ r (V N)) :
    cut ∧ (x = V N ∨ Next (trim a N) r x (V N)) := by
  have hx' := (mem_ord x).1 hx
  have hUa : U a ∈ trim a N := by simp
  have hV : V 1 ∈ trim a N := by simp [hN]
  have hVN : V N ∈ trim a N := by simp [hN]
  have h1 : r (V 1) < r x := lt_of_le_ne h.inj hV hx'.1 (B_V1_le h hx'.1 hx'.2.1) hx'.2.2.symm
  have h2 : r (U a) < r (V 1) := lt_of_le_ne h.inj hUa hV (hU _ hV) (by simp)
  rcases sign_cases (ts x) with e | e
  · obtain ⟨p, hp, hp1⟩ := exists_prev hx'.1 hV h1
    have hpair : VPair p x = false := by
      rw [← Bool.not_eq_true]
      exact fun hh ↦ one_ne_neg_one (e.symm.trans (VPair.signs hh).2)
    have hlt := hp.2.2.1
    have hpa : p ≠ U a := by rintro rfl; omega
    have hpN : p ≠ V N := by rintro rfl; omega
    have h3 := (B_next_single h hN hU hp hpair hpa).2 hpN
    by_contra hc
    exact (hR p).2 ⟨hp, h3, ⟨hx, e⟩, fun hh ↦ hc ⟨hh.1, Or.inl hh.2⟩⟩
  · have hxN : x ≠ V N := (ne_of_sign (s := ts) rfl e).symm
    obtain ⟨y, hy, -⟩ := exists_next hx'.1 hVN (lt_of_le_ne h.inj hx'.1 hVN hle hxN)
    have hpair : VPair x y = false := by
      rw [← Bool.not_eq_true]
      exact fun hh ↦ one_ne_neg_one ((VPair.signs hh).1.symm.trans e)
    have h3 := B_next_single h hN hU hy hpair hx'.2.1
    by_contra hc
    exact (hR y).1 ⟨hy, h3.2 hxN, h3.1, fun hh ↦ hc ⟨hh.1, Or.inr (hh.2 ▸ hy)⟩⟩

end SignsLoop
end FrankPermutation
end GraphPuzzles
