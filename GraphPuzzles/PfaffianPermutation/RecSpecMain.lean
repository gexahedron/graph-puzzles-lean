module

public import GraphPuzzles.PfaffianPermutation.RecStatements
public import GraphPuzzles.PfaffianPermutation.WinGraphClasses
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 9: the initial relation, the gaps of a class, the cases (ii) and (iii)

Three facts about the specification only: the initial relation contains the diagonal and the
compatible pairs, `gapsOf` contains the gaps of all labels of a class, and `excluded` has the
meaning of the cases (ii) and (iii).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecSpec

open WinSpec

/-! ### The initial relation -/

/-- A relation given by a table. -/
theorem holds_table (R : ℕ) (k : ℕ → ℕ) (F : ℕ → ℕ → Bool) {a b : ℕ} (ha : a < R) (hb : b < k a) :
    Rel.holds ((Array.range R).map fun a ↦ (Array.range (k a)).map fun b ↦ F a b) a b = F a b := by
  simp [Rel.holds, Array.getD_eq_getD_getElem?, ha, hb]

theorem initialStatement : Rec.InitialStatement := by
  intro recs near a b ha hb h
  rw [symmetrize, holds_table recs.size (fun _ ↦ recs.size) _ ha hb, Bool.or_eq_true, beq_iff_eq]
  rcases h with h | ⟨h, h'⟩
  · exact .inl h
  · rcases lt_trichotomy a b with hab | hab | hab
    · right
      rw [max_eq_right hab.le, min_eq_left hab.le, lowerRel,
        holds_table recs.size (fun a ↦ a) _ hb hab, h', Bool.or_true]
    · exact .inl hab
    · right
      rw [max_eq_left hab.le, min_eq_right hab.le, lowerRel,
        holds_table recs.size (fun a ↦ a) _ ha hab, h, Bool.or_true]

/-! ### The gaps of a class -/

theorem gapsOfStatement : Rec.GapsOfStatement := by
  intro Y idx cls i w t hi hw ht
  have hg : (Y.info i).gaps = w.conf.gaps 9 := by rw [hw, infoOf]
  have h := WinGraph.testBit_gaps 9 w.conf t ht
  constructor <;>
  refine WinGraph.testBit_fold (fun i ↦ (Y.info i).gaps) _ (fun a x ↦ rfl) _ _ _
    (.inr ⟨i, hi, ?_⟩)
  · simp only [hg, h.1]
  · simp only [hg, h.2]

/-! ### The cases (ii) and (iii) -/

/-- The bits of the three numbers are the gaps of the three statements. -/
theorem statements_bits : ∀ J ∈ statements, ∃ IJ ∈ Rec.threeStatements, ∀ j : Fin 9,
    (J.testBit j.val = true → j ∈ gapNums IJ.1) ∧
      (J.testBit (9 + j.val) = true → j ∈ gapNums IJ.2) := by
  decide +kernel

theorem excludedStatement : Rec.ExcludedStatement := by
  intro gs h
  rw [excluded, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, h⟩ | ⟨J, hJ, h⟩
  · exact .inl ⟨c, (List.mem_filter.mp hc).2, List.all_eq_true.mp h⟩
  · right
    obtain ⟨IJ, hIJ, hb⟩ := statements_bits J hJ
    have key : ∀ g ∈ gs, ∀ k, g.testBit k = true → J.testBit k = true := by
      intro g hg k hk
      rw [← beq_iff_eq.mp h, Nat.testBit_or, Bool.or_eq_true]
      exact .inl (WinGraph.testBit_fold (fun g ↦ g) _ (fun a x ↦ rfl) _ _ _ (.inr ⟨g, hg, hk⟩))
    exact ⟨IJ, hIJ, fun g hg j ↦
      ⟨fun hk ↦ (hb j).1 (key g hg _ hk), fun hk ↦ (hb j).2 (key g hg _ hk)⟩⟩

end RecSpec
end PfaffianPermutation
end GraphPuzzles
