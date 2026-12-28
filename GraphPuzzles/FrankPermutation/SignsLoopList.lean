module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Links on one list

An abstract list: a finite set `X` ordered by an integer-valued function `r`. `Next X r x y` says
that `y` follows `x`. A link relation `R` joins labels of sign `-1` to labels of sign `1`; it gives
an involution `f`, and signed sums over sets closed under `f` reduce to the labels without a link.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace SignsLoop

variable {κ : Type}

/-- `y` is the label after `x` in the list. -/
def Next (X : Finset κ) (r : κ → ℤ) (x y : κ) : Prop :=
  x ∈ X ∧ y ∈ X ∧ r x < r y ∧ ∀ z ∈ X, ¬ (r x < r z ∧ r z < r y)

theorem Next.right_unique {X : Finset κ} {r : κ → ℤ} (inj : Set.InjOn r X) {x y y' : κ}
    (h : Next X r x y) (h' : Next X r x y') : y = y' := by
  apply inj h.2.1 h'.2.1
  have h1 := h.2.2.2 y' h'.2.1
  have h2 := h'.2.2.2 y h.2.1
  have h3 := h.2.2.1
  have h4 := h'.2.2.1
  omega

theorem Next.left_unique {X : Finset κ} {r : κ → ℤ} (inj : Set.InjOn r X) {x x' y : κ}
    (h : Next X r x y) (h' : Next X r x' y) : x = x' := by
  apply inj h.1 h'.1
  have h1 := h.2.2.2 x' h'.1
  have h2 := h'.2.2.2 x h.1
  have h3 := h.2.2.1
  have h4 := h'.2.2.1
  omega

theorem exists_next {X : Finset κ} {r : κ → ℤ} {x z : κ} (hx : x ∈ X) (hz : z ∈ X)
    (h : r x < r z) : ∃ y, Next X r x y ∧ r y ≤ r z := by
  obtain ⟨y, hy, hmin⟩ := (X.filter fun w ↦ r x < r w).exists_min_image r
    ⟨z, Finset.mem_filter.2 ⟨hz, h⟩⟩
  rw [Finset.mem_filter] at hy
  refine ⟨y, ⟨hx, hy.1, hy.2, fun w hw hh ↦ ?_⟩, hmin z (Finset.mem_filter.2 ⟨hz, h⟩)⟩
  have := hmin w (Finset.mem_filter.2 ⟨hw, hh.1⟩)
  omega

theorem exists_prev {X : Finset κ} {r : κ → ℤ} {x z : κ} (hx : x ∈ X) (hz : z ∈ X)
    (h : r z < r x) : ∃ y, Next X r y x ∧ r z ≤ r y := by
  obtain ⟨y, hy, hmax⟩ := (X.filter fun w ↦ r w < r x).exists_max_image r
    ⟨z, Finset.mem_filter.2 ⟨hz, h⟩⟩
  rw [Finset.mem_filter] at hy
  refine ⟨y, ⟨hy.1, hx, hy.2, fun w hw hh ↦ ?_⟩, hmax z (Finset.mem_filter.2 ⟨hz, h⟩)⟩
  have := hmax w (Finset.mem_filter.2 ⟨hw, hh.2⟩)
  omega

/-- The properties of a link relation: from the second member of a pair to the first member of the
next pair. -/
structure IsLink (O : Finset κ) (s : κ → ℤˣ) (R : κ → κ → Prop) : Prop where
  left : ∀ {x y}, R x y → x ∈ O ∧ s x = -1
  right : ∀ {x y}, R x y → y ∈ O ∧ s y = 1
  right_unique : ∀ {x y y'}, R x y → R x y' → y = y'
  left_unique : ∀ {x x' y}, R x y → R x' y → x = x'

/-- The involution of a link relation. -/
structure IsInv (O : Finset κ) (R : κ → κ → Prop) (f : κ → κ) : Prop where
  mem : ∀ x ∈ O, f x ∈ O ∧ f (f x) = x
  link : ∀ x, f x ≠ x → R x (f x) ∨ R (f x) x
  of_link : ∀ {x y}, R x y → f x = y ∧ f y = x

theorem one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by decide

theorem IsLink.exists_inv {O : Finset κ} {s : κ → ℤˣ} {R : κ → κ → Prop} (h : IsLink O s R) :
    ∃ f, IsInv O R f := by
  classical
  have key : ∀ x, ∃ y, (∀ z, R x z → y = z) ∧ (∀ z, R z x → y = z) ∧
      (y ≠ x → R x y ∨ R y x) := by
    intro x
    by_cases h1 : ∃ z, R x z
    · obtain ⟨z, hz⟩ := h1
      refine ⟨z, fun w hw ↦ h.right_unique hz hw, fun w hw ↦ ?_, fun _ ↦ Or.inl hz⟩
      have a := (h.left hz).2
      rw [(h.right hw).2] at a
      exact absurd a one_ne_neg_one
    · by_cases h2 : ∃ z, R z x
      · obtain ⟨z, hz⟩ := h2
        exact ⟨z, fun w hw ↦ absurd ⟨w, hw⟩ h1, fun w hw ↦ h.left_unique hz hw,
          fun _ ↦ Or.inr hz⟩
      · exact ⟨x, fun w hw ↦ absurd ⟨w, hw⟩ h1, fun w hw ↦ absurd ⟨w, hw⟩ h2,
          fun hh ↦ absurd rfl hh⟩
  choose f hf1 hf2 hf3 using key
  refine ⟨f, ⟨fun x hx ↦ ?_, hf3, fun hR ↦ ⟨hf1 _ _ hR, hf2 _ _ hR⟩⟩⟩
  by_cases hx' : f x = x
  · rw [hx', hx']
    exact ⟨hx, rfl⟩
  · rcases hf3 x hx' with hR | hR
    · exact ⟨(h.right hR).1, hf2 _ _ hR⟩
    · exact ⟨(h.left hR).1, hf1 _ _ hR⟩

theorem IsInv.not_link {O : Finset κ} {s : κ → ℤˣ} {R : κ → κ → Prop} {f : κ → κ}
    (hf : IsInv O R f) (h : IsLink O s R) {x : κ} (hx : f x = x) (y : κ) : ¬ R x y ∧ ¬ R y x := by
  have irr : ¬ R x x := fun hR ↦ by
    have a := (h.left hR).2
    rw [(h.right hR).2] at a
    exact one_ne_neg_one a
  constructor
  · intro hR
    have := (hf.of_link hR).1
    rw [hx] at this
    exact irr (this ▸ hR)
  · intro hR
    have := (hf.of_link hR).2
    rw [hx] at this
    exact irr (this ▸ hR)

theorem IsInv.sign {O : Finset κ} {s : κ → ℤˣ} {R : κ → κ → Prop} {f : κ → κ}
    (hf : IsInv O R f) (h : IsLink O s R) {x : κ} (hx : f x ≠ x) : s (f x) = -s x := by
  rcases hf.link x hx with hR | hR
  · rw [(h.left hR).2, (h.right hR).2, neg_neg]
  · rw [(h.left hR).2, (h.right hR).2]

/-- Over a set closed under the links the linked labels cancel. -/
theorem sum_closed [DecidableEq κ] {O : Finset κ} {s : κ → ℤˣ} {R : κ → κ → Prop} {f : κ → κ}
    (hf : IsInv O R f) (h : IsLink O s R) (T : Finset κ) (hO : T ⊆ O) (hT : ∀ x ∈ T, f x ∈ T) :
    ∑ x ∈ T, (s x : ℤ) = ∑ x ∈ T with f x = x, (s x : ℤ) := by
  have h0 : ∑ x ∈ T with ¬ f x = x, (s x : ℤ) = 0 := by
    refine Finset.sum_involution (fun x _ ↦ f x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hf.sign h (Finset.mem_filter.1 hx).2]
      simp
    · intro x hx _
      exact (Finset.mem_filter.1 hx).2
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨hT x hx'.1, ?_⟩
      rw [(hf.mem x (hO hx'.1)).2]
      exact fun e ↦ hx'.2 e.symm
    · intro x hx
      exact (hf.mem x (hO (Finset.mem_filter.1 hx).1)).2
  rw [← Finset.sum_filter_add_sum_filter_not T (fun x ↦ f x = x), h0, add_zero]

/-- The part of a closed set up to a label of sign `1` is closed. -/
theorem prefix_closed {X O : Finset κ} {r : κ → ℤ} {s : κ → ℤˣ} {R : κ → κ → Prop} {f : κ → κ}
    (hf : IsInv O R f) (h : IsLink O s R) (hN : ∀ {x y}, R x y → Next X r x y) {T : Finset κ}
    (hT : ∀ x ∈ T, f x ∈ T) {c : κ} (hc : c ∈ X) (hs : s c = 1) (inj : Set.InjOn r X) :
    ∀ x ∈ T.filter (fun x ↦ r x ≤ r c), f x ∈ T.filter (fun x ↦ r x ≤ r c) := by
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hT x hx.1, ?_⟩
  by_cases hfx : f x = x
  · rw [hfx]
    exact hx.2
  rcases hf.link x hfx with hR | hR
  · have hn := hN hR
    have hne : r x ≠ r c := by
      intro e
      have := (h.left hR).2
      rw [inj hn.1 hc e, hs] at this
      exact one_ne_neg_one this
    have := hn.2.2.2 c hc
    have := hx.2
    omega
  · have := (hN hR).2.2.1
    have := hx.2
    omega

/-- The signed sum over a prefix of a closed set. -/
theorem sum_prefix [DecidableEq κ] {X O : Finset κ} {r : κ → ℤ} {s : κ → ℤˣ} {R : κ → κ → Prop}
    {f : κ → κ} (hf : IsInv O R f) (h : IsLink O s R) (hN : ∀ {x y}, R x y → Next X r x y)
    {T : Finset κ} (hO : T ⊆ O) (hT : ∀ x ∈ T, f x ∈ T) {c : κ} (hc : c ∈ X) (hs : s c = 1)
    (inj : Set.InjOn r X) :
    ∑ x ∈ T with r x ≤ r c, (s x : ℤ) = ∑ x ∈ T with r x ≤ r c ∧ f x = x, (s x : ℤ) := by
  rw [sum_closed hf h _ ((Finset.filter_subset _ _).trans hO)
    (prefix_closed hf h hN hT hc hs inj), Finset.filter_filter]

/-- A set of indices below `N` that is closed downwards is an initial segment. -/
theorem exists_cut (N : ℕ) (P : ℕ → Prop) (hP : ∀ i, i + 1 < N → P (i + 1) → P i) :
    ∃ c ≤ N, ∀ i < N, i < c ↔ P i := by
  classical
  induction N with
  | zero => exact ⟨0, le_rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih fun i hi ↦ hP i (by omega)
    by_cases hN : P N
    · refine ⟨N + 1, le_rfl, fun i hi ↦ ⟨fun _ ↦ ?_, fun _ ↦ hi⟩⟩
      have down : ∀ d ≤ N, P (N - d) := by
        intro d
        induction d with
        | zero => exact fun _ ↦ hN
        | succ d ihd =>
          intro hd
          have := ihd (by omega)
          rw [show N - d = (N - (d + 1)) + 1 by omega] at this
          exact hP _ (by omega) this
      have := down (N - i) (by omega)
      rwa [show N - (N - i) = i by omega] at this
    · refine ⟨c, by omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact h i h1
      · subst h1
        exact ⟨fun h2 ↦ absurd h2 (by omega), fun h2 ↦ absurd h2 hN⟩

end SignsLoop
end FrankPermutation
end GraphPuzzles
