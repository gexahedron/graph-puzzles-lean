module

public import GraphPuzzles.PfaffianPermutation.WinSuppRow

@[expose] public section

/-!
# Windows, supports: counting inversions of two lists

The function `inversions` counts the pairs that stand in opposite orders in two lists of the same
points. If the lists are sorted by the positions on the two rows, this is the number of inversions
of the set of labels for the rows cut at the first slots.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinSupp

open BergeFulkersonPermutation WinSpec Win

variable {n : ℕ}

theorem pointsIn_eq (S : ℕ) (L : List Slot) :
    pointsIn S L = (L.filter fun a ↦ S.testBit a.pt).map Slot.pt := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h : S.testBit a.pt = true <;> simp [pointsIn, h, ih]

theorem countBefore_eq (P : ℕ → ℕ) (x : ℕ) (a b : List ℕ) (hx : x ∈ b)
    (hb : b.Pairwise fun u v ↦ P u < P v) :
    countBefore x a b = ∑ y ∈ b.toFinset, if y ∈ a ∧ P y < P x then 1 else 0 := by
  induction b with
  | nil => simp at hx
  | cons y b ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hb
    have hy : y ∉ b.toFinset := fun h ↦ lt_irrefl _ (h1 y (List.mem_toFinset.1 h))
    rw [countBefore, List.toFinset_cons, Finset.sum_insert hy]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_zero]
      · simp
      · intro z hz
        have := h1 z (List.mem_toFinset.1 hz)
        have h' : ¬ P z < P y := by omega
        simp [h']
    · have hxb : x ∈ b := (List.mem_cons.1 hx).resolve_left fun e ↦ hyx e.symm
      have := h1 x hxb
      rw [ih hxb h2]
      simp [hyx, this]

theorem inversions_eq (PA PB : ℕ → ℕ) (a b : List ℕ) (hab : ∀ x ∈ a, x ∈ b)
    (ha : a.Pairwise fun u v ↦ PA u < PA v) (hb : b.Pairwise fun u v ↦ PB u < PB v) :
    inversions a b = ∑ x ∈ a.toFinset, ∑ y ∈ a.toFinset,
      if PA x < PA y ∧ PB y < PB x then 1 else 0 := by
  induction a with
  | nil => simp [inversions]
  | cons x a ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 ha
    have hx : x ∉ a.toFinset := fun h ↦ lt_irrefl _ (h1 x (List.mem_toFinset.1 h))
    have hab' : ∀ z ∈ a, z ∈ b := fun z hz ↦ hab z (List.mem_cons_of_mem _ hz)
    rw [inversions, ih hab' h2, countBefore_eq PB x a b (hab x List.mem_cons_self) hb,
      List.toFinset_cons, Finset.sum_insert hx, Finset.sum_insert hx]
    congr 1
    · rw [← Finset.sum_subset (fun z hz ↦ List.mem_toFinset.2 (hab' z (List.mem_toFinset.1 hz)) :
        a.toFinset ⊆ b.toFinset)]
      · simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy' := List.mem_toFinset.1 hy
        simp [hy', h1 y hy']
      · intro z _ hz
        have hz' : z ∉ a := fun h ↦ hz (List.mem_toFinset.2 h)
        simp [hz']
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      have := h1 z (List.mem_toFinset.1 hz)
      have h' : ¬ PA z < PA x := by omega
      rw [Finset.sum_insert hx]
      simp [h']

/-- The inversions of the two lists of points are those of the set of labels. -/
theorem inversions_points {π : Equiv.Perm (Fin n)} {a b : Fin n} {s : ℕ → Fin n} {N : ℕ}
    {R : Rows} (hA : Describes a s N R.A) (hB : Describes b (fun p ↦ π (s p)) N R.B) (S : ℕ) :
    inversions (pointsIn S R.A) (pointsIn S R.B) = Fifteen.invAt π a b ((bits N S).image s) := by
  have eA := toFinset_points hA S
  have eB := toFinset_points hB S
  rw [pointsIn_eq, pointsIn_eq,
    inversions_eq (fun p ↦ off a (s p)) (fun p ↦ off b (π (s p))) _ _ ?_ ?_ ?_, eA]
  · have hi : Set.InjOn s (bits N S : Finset ℕ) := fun p hp q hq e ↦
      desc_inj hA (mem_bits.1 (Finset.mem_coe.1 hp)).1 (mem_bits.1 (Finset.mem_coe.1 hq)).1 e
    rw [Fifteen.invAt, Finset.card_filter, Finset.sum_product, Finset.sum_image hi]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_image hi]
  · intro x hx
    rwa [← List.mem_toFinset, eB, ← eA, List.mem_toFinset]
  · exact List.pairwise_map.2 (hA.sorted.sublist List.filter_sublist)
  · exact List.pairwise_map.2 (hB.sorted.sublist List.filter_sublist)

end WinSupp
end PfaffianPermutation
end GraphPuzzles
