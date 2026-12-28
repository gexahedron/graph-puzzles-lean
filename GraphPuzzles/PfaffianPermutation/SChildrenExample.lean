module

public import GraphPuzzles.PfaffianPermutation.SearchStatements

@[expose] public section

/-!
# `DoubleStatement` needs a bound for the group numbers

The state `s0` with two placed labels represents the arrangement `π0` with seven labels, and both
its gaps on each row have the group number `3`. Then `leastGroup s0 = 2`, no candidate has the
group `2`, and `children` is empty. The candidates are those of `PointsStatement`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SChildren

open BergeFulkersonPermutation Search

/-- The arrangement `0, 1, 3, 4, 5, 2, 6`. -/
def π0 : Equiv.Perm (Fin 7) :=
  ⟨![0, 1, 3, 4, 5, 2, 6], ![0, 1, 5, 2, 3, 4, 6], by decide, by decide⟩

/-- The placed labels `0` and `3`. -/
def p0 (i : ℕ) : Fin 7 := if i = 1 then 3 else 0

/-- The state; the groups of its gaps have the number `3`. -/
def s0 : State := ⟨[⟨0, 2, 3⟩, ⟨1, 3, 3⟩], [⟨0, 3, 3⟩, ⟨1, 2, 3⟩]⟩

theorem rep0 : Rep π0 p0 (fun _ ↦ 3) s0 where
  inj := by decide
  coreA := by unfold RowCore; exact ⟨rfl, by decide, by simp only [s0, RowFits]; decide⟩
  coreB := by unfold RowCore; exact ⟨rfl, by decide, by simp only [s0, RowFits]; decide⟩
  groupA := fun _ _ u hu ↦ (by decide : ∀ v ∈ s0.a, 3 = v.g) u hu.1
  groupB := fun _ _ u hu ↦ (by decide : ∀ v ∈ s0.b, 3 = v.g) u hu.1

theorem only0 : ∀ S, IsSupport π0 S → (∀ i < 2, p0 i ∈ S) → S = Finset.univ := by
  unfold IsSupport AltRow
  decide +kernel

/-- `DoubleStatement` contradicts `PointsStatement`. -/
theorem not_doubleStatement (hP : PointsStatement) : ¬ DoubleStatement := by
  intro h
  obtain ⟨-, h2⟩ := hP 7 π0 p0 (fun _ ↦ 3) s0 (by decide) rep0
  obtain ⟨t, ht, -⟩ := h 7 π0 p0 (fun _ ↦ 3) s0 2 (by decide) (by decide) (by decide) only0 rep0
    ((cands s0).map (withArrows (placed s0))) ⟨by decide, h2⟩ rfl rfl
  have e : (children s0 ((cands s0).map (withArrows (placed s0)))).isEmpty = true := by decide
  rw [List.isEmpty_iff] at e
  rw [e] at ht
  simp at ht

end SChildren
end PfaffianPermutation
end GraphPuzzles
