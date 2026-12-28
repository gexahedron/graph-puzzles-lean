module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# The two- and four-group statements

`twoGroup` is proved by structure: a pairing without a pair inside the second group is a
bijection between the groups, and then each count is one; a pair inside the second group makes
the rainbow count zero and the binary count even. `fourGroup` combines the values `f(J)` of the
rainbow and of the binary sums.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Parity

/-- A finite type with a fixed-point-free involution has even cardinality. -/
theorem even_card {α : Type*} [Finite α] (f : α → α) (hf : Function.Involutive f)
    (h : ∀ x, f x ≠ x) : Nat.card α % 2 = 0 := by
  classical
  have := Fintype.ofFinite α
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := hf.toPerm) (p := 2) (n := 1)
    (by ext1 c; exact hf c)
  have : IsEmpty (Function.fixedPoints hf.toPerm) := ⟨fun x ↦ h x.1 x.2⟩
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_eq_zero (α := Function.fixedPoints hf.toPerm)] at h1
  exact h1

/-- A pairing without a pair inside the second group is a bijection between the groups. -/
theorem exists_cross {J : Equiv.Perm (Fin 2 × Fin 4)} (hJ : ∀ x, J (J x) = x)
    (h : ∀ i, (J (1, i)).1 ≠ 1) :
    ∃ s : Equiv.Perm (Fin 4), ∀ i, J (1, i) = (0, s i) ∧ J (0, s i) = (1, i) := by
  have h0 : ∀ i, J (1, i) = (0, (J (1, i)).2) := fun i ↦ Prod.ext
    (by have := h i; change (J (1, i)).1 = 0; omega) rfl
  have hinj : Function.Injective fun i ↦ (J (1, i)).2 := by
    intro i j e
    have : J (1, i) = J (1, j) := by rw [h0 i, h0 j]; exact Prod.ext rfl e
    exact congrArg Prod.snd (J.injective this)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun i ↦ ⟨h0 i, ?_⟩⟩
  have := hJ (1, i)
  rw [h0 i] at this
  exact this

/-- For a pairing between the groups and any differences exactly one word of `bin2` has these
differences. -/
theorem bin2_card {J : Equiv.Perm (Fin 2 × Fin 4)} (hJ : ∀ x, J (J x) = x)
    (h : ∀ i, (J (1, i)).1 ≠ 1) (δ : Fin 2 × Fin 4 → ℕ) (hδ : ∀ x, δ (J x) = δ x) :
    Nat.card {t : GWord 2 // t ∈ bin2 ∧
      ∀ x, ((t x).val + (t (J x)).val + δ x) % 2 = 0} = 1 := by
  obtain ⟨s, hs⟩ := exists_cross hJ h
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun x ↦ if x.1 = 0 then 0 else ⟨δ x % 2, by omega⟩, ⟨fun i ↦ by simp, fun i ↦ ?_⟩,
    ?_⟩, ?_⟩
  · simp only [one_ne_zero, ↓reduceIte]
    omega
  · rintro ⟨g, i⟩
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    · obtain ⟨k, rfl⟩ := s.surjective i
      have := hδ (0, s k)
      rw [(hs k).2] at this ⊢
      simp only [one_ne_zero, ↓reduceIte, this, Fin.val_zero]
      omega
    · rw [(hs i).1]
      simp only [one_ne_zero, ↓reduceIte, Fin.val_zero]
      omega
  · rintro ⟨t, ⟨h0, h1⟩, ht⟩
    apply Subtype.ext
    funext ⟨g, i⟩
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    · simp only [h0, ↓reduceIte]
    · have h2 := ht (1, i)
      have h3 := h1 i
      rw [(hs i).1, h0] at h2
      apply Fin.ext
      simp only [one_ne_zero, ↓reduceIte]
      simp only [Fin.val_zero] at h2
      omega

theorem rain2_card {J : Equiv.Perm (Fin 2 × Fin 4)} (hJ : ∀ x, J (J x) = x)
    (h : ∀ i, (J (1, i)).1 ≠ 1) :
    Nat.card {t : GWord 2 // t ∈ rain2 ∧ ∀ x, t (J x) = t x} = 1 := by
  obtain ⟨s, hs⟩ := exists_cross hJ h
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun x ↦ if x.1 = 0 then x.2 else s x.2, ⟨fun i ↦ by simp, fun i j e ↦ ?_⟩, ?_⟩, ?_⟩
  · simp only [one_ne_zero, ↓reduceIte] at e
    exact s.injective e
  · rintro ⟨g, i⟩
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    · obtain ⟨k, rfl⟩ := s.surjective i
      rw [(hs k).2]
      simp only [one_ne_zero, ↓reduceIte]
    · rw [(hs i).1]
      simp only [one_ne_zero, ↓reduceIte]
  · rintro ⟨t, ⟨h0, -⟩, ht⟩
    apply Subtype.ext
    funext ⟨g, i⟩
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    · simp only [h0, ↓reduceIte]
    · have h2 := ht (1, i)
      rw [(hs i).1, h0] at h2
      simp only [one_ne_zero, ↓reduceIte, h2]

/-- For binary colours, equality is the congruence with difference zero. -/
theorem eq_iff_mod {a b : Fin 4} (ha : a.val < 2) (hb : b.val < 2) :
    b = a ↔ (a.val + b.val + 0) % 2 = 0 := by
  rw [Fin.ext_iff]
  omega

/-- For a set of binary words, constancy on the pairs is the prescription of zero differences. -/
theorem card_zero {h : ℕ} {B : Set (GWord h)} (hB : ∀ t ∈ B, ∀ x, (t x).val < 2)
    (J : Equiv.Perm (Fin h × Fin 4)) :
    Nat.card {t : GWord h // t ∈ B ∧ ∀ x, t (J x) = t x} =
      Nat.card {t : GWord h // t ∈ B ∧ ∀ x, ((t x).val + (t (J x)).val + 0) % 2 = 0} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ and_congr_right fun ht ↦
    forall_congr' fun x ↦ eq_iff_mod (hB t ht x) (hB t ht (J x)))

theorem bin2_lt : ∀ t ∈ bin2, ∀ x, (t x).val < 2 := by
  rintro t ⟨h0, h1⟩ ⟨g, i⟩
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  · simp only [h0, Fin.val_zero]; omega
  · exact h1 i

/-- Exchange of the colours `0` and `1`. -/
def flip : Equiv.Perm (Fin 4) := Equiv.swap 0 1

theorem flip_flip (a : Fin 4) : flip (flip a) = a := Equiv.swap_apply_self 0 1 a

theorem flip_lt : ∀ a : Fin 4, a.val < 2 → (flip a).val < 2 ∧ flip a ≠ a := by decide

/-- A pair inside the second group makes the binary count even. -/
theorem bin2_even {J : Equiv.Perm (Fin 2 × Fin 4)} (hJ : ∀ x, J (J x) = x) {i : Fin 4}
    (hi : (J (1, i)).1 = 1) :
    Nat.card {t : GWord 2 // t ∈ bin2 ∧ ∀ x, t (J x) = t x} % 2 = 0 := by
  have hP : ∀ x, (J x = (1, i) ∨ J x = J (1, i)) ↔ (x = (1, i) ∨ x = J (1, i)) := by
    intro x
    rw [J.injective.eq_iff, or_comm]
    refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, hJ]
    · rw [h, hJ]
  let f : GWord 2 → GWord 2 := fun t x ↦ if x = (1, i) ∨ x = J (1, i) then flip (t x) else t x
  have h0 : ∀ j, ¬ ((0, j) = ((1, i) : Fin 2 × Fin 4) ∨ (0, j) = J (1, i)) := by
    rintro j (h | h)
    · exact zero_ne_one (congrArg Prod.fst h)
    · have := congrArg Prod.fst h
      rw [hi] at this
      exact zero_ne_one this
  refine even_card (fun t ↦ ⟨f t.1, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun x ↦ ?_⟩) (fun t ↦ ?_)
    fun t e ↦ ?_
  · simp only [f, h0 j, ↓reduceIte]
    exact t.2.1.1 j
  · simp only [f]
    split_ifs
    · exact (flip_lt _ (t.2.1.2 j)).1
    · exact t.2.1.2 j
  · simp only [f, hP x, t.2.2 x]
  · apply Subtype.ext
    funext x
    simp only [f]
    split_ifs
    · exact flip_flip _
    · rfl
  · have := congrFun (congrArg Subtype.val e) (1, i)
    simp only [f, true_or, ↓reduceIte] at this
    exact (flip_lt _ (t.2.1.2 i)).2 this

theorem twoGroup : TwoGroupStatement := by
  refine ⟨fun J hJ hne ↦ ?_, fun J δ hJ h hδ ↦ ?_⟩
  · by_cases h : ∀ i, (J (1, i)).1 ≠ 1
    · rw [rain2_card hJ h, card_zero bin2_lt, bin2_card hJ h (fun _ ↦ 0) fun _ ↦ rfl]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have : IsEmpty {t : GWord 2 // t ∈ rain2 ∧ ∀ x, t (J x) = t x} := by
        refine ⟨fun t ↦ hne (1, i) ?_⟩
        have h1 : J (1, i) = (1, (J (1, i)).2) := Prod.ext hi rfl
        have h2 := t.2.2 (1, i)
        rw [h1] at h2
        rw [h1, t.2.1.2 _ _ h2]
      rw [bin2_even hJ hi, Nat.card_of_isEmpty]
  · rw [bin2_card hJ (fun i ↦ h (1, i)) δ hδ]

theorem fourGroup (hR : Rain4Statement) (hB : Bin4Statement) : FourGroupStatement := by
  refine ⟨fun J hJ hne ↦ ?_, fun J δ hJ h hδ h1 ↦ ?_⟩
  · have h1 := hR J hJ hne
    have h2 := hB J (fun _ ↦ 0) hJ hne fun _ ↦ rfl
    rw [card_zero (B := bin4) fun t ht ↦ ht.1]
    have h3 := h1.trans h2.symm
    omega
  · exact (hB J δ hJ (fun x e ↦ h x (by rw [e])) hδ).2 ⟨h, Or.inl h1⟩

end Parity
end BergeFulkersonPermutation
end GraphPuzzles
