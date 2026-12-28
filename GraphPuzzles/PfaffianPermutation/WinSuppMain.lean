module

public import GraphPuzzles.PfaffianPermutation.WinSuppSign

@[expose] public section

/-!
# Windows, supports: the two statements

Section 5.1 of *Graph Puzzles IV.8*: a window determines which sets of its anchors and labels are
supports, and the sign rule for them.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinSupp

open BergeFulkersonPermutation WinSpec Win

/-- Every set that `allSupports` tests is a support. -/
theorem supportsStatement : Win.SupportsStatement := by
  intro n π a b s N R hn hA hB test ht
  refine allAlt_of _ _ _ _ _ fun T hT halt ↦ ?_
  have hbit : ∀ p, (code 0 T).testBit p = true ↔ p ∈ T.map Slot.pt := fun p ↦ by
    rw [testBit_code]; simp
  have hlt : ∀ p ∈ T.map Slot.pt, p < N := fun p hp ↦
    (desc_mem hA p).1 ((hT.map Slot.pt).subset hp)
  generalize code 0 T = S at hbit ⊢
  have e : (T.map Slot.pt).toFinset = bits N S := by
    ext p
    rw [List.mem_toFinset, mem_bits, hbit]
    exact ⟨fun h ↦ ⟨hlt p h, h⟩, fun h ↦ h.2⟩
  have hc := card_points hA hT e
  have hS : S < 2 ^ N := Nat.lt_pow_two_of_testBit S fun p hp ↦ by
    by_contra h
    have := hlt p ((hbit p).1 (by simpa using h))
    omega
  rw [Nat.zero_add]
  by_cases hodd : T.length % 2 = 1
  · by_cases hon : altOn S R.B 2 = true
    · have hsup : IsSupport π ((bits N S).image s) := by
        refine ⟨by rw [card_image_bits hA, ← hc]; exact hodd, altRow_bits hn hA hT e hodd halt, ?_⟩
        have eB := toFinset_points hB S
        have hcB := card_points hB List.filter_sublist eB
        rw [Finset.image_image]
        exact altRow_bits hn hB List.filter_sublist eB (by omega) (alt_of_altOn S R.B 2 hon)
      have := ht S hS hsup
      rw [← hc] at this
      simp [this]
    · simp [hon]
  · have h0 : T.length % 2 = 0 := by omega
    simp [h0]

/-- Under the sign rule every support passes the test `signRule`. -/
theorem supportSignStatement : Win.SupportSignStatement := by
  intro n π a b s N R hsign hA hB S hsup
  have h := hsign _ hsup
  rw [Fifteen.inv_cut π a b _ hsup.1, card_image_bits hA, ← inversions_points hA hB] at h
  rw [signRule, h]
  exact beq_self_eq_true _

end WinSupp
end PfaffianPermutation
end GraphPuzzles
