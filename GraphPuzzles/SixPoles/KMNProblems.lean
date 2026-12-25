module

public import GraphPuzzles.SixPoles.FiveSets
public import GraphPuzzles.SixPoles.KempeSets

@[expose] public section

/-!
# Corollary kmn-problems

No nonempty subset of `E₁₃, E₁₄, E₁₅, E₁₆, E₂₈` is realisable; these five Kempe-closed sets
are unrealisable, which answers Problem 1 of KMN13 in the affirmative and Problem 2 in the
negative.  Kempe-closedness of the five sets is derived, as in the paper, from the converse of
Lemma prop-rules: conditions (ii) and (iii) hold because `A ∉ E_i` and every edge of the
bichromatic graph lies on a `4`-cycle of it, and condition (i) is a finite check.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

/-- The five indices of Theorem five-obstructions. -/
def FiveIdx (i : ℕ) : Prop := i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 28

theorem pr1_five : PR1 (Eset 13) ∧ PR1 (Eset 14) ∧ PR1 (Eset 15) ∧ PR1 (Eset 16) ∧
    PR1 (Eset 28) := by
  unfold PR1; decide +kernel

theorem pr2_of_not_mem {X : ColourSet} (h : tA ∉ X) : PR2 X := fun hA ↦ absurd hA h

/-- A Boolean check of condition (iii) of Lemma prop-rules. -/
def pr3B (X : ColourSet) : Bool :=
  (List.finRange 15).all fun p ↦ !decide (tB p ∈ X) ||
    (decide (tA ∈ X) && (List.finRange 15).any fun q ↦ pairIn p q &&
      (List.finRange 15).all fun f ↦ !pairIn f q || decide (tB f ∈ X)) ||
    fins.any fun a ↦ fins.any fun b ↦ decide (Distinct4 (pr p).1 (pr p).2 a b) &&
      (List.finRange 15).all fun f ↦ !decide (f ∈ square (pr p).1 (pr p).2 a b) ||
        decide (tB f ∈ X)

theorem pr3_of_pr3B {X : ColourSet} (h : pr3B X = true) : PR3 X := by
  intro p hp
  simp only [pr3B, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, true_and] at h
  rcases h p with (h1 | h1) | h1
  · exact absurd hp h1
  · obtain ⟨hA, q, hpq, hq⟩ := h1
    refine Or.inl ⟨hA, q, hpq, fun f hf ↦ ?_⟩
    rcases hq f with h2 | h2
    · rw [hf] at h2; exact Bool.noConfusion h2
    · exact h2
  · obtain ⟨a, _, b, _, hd, hsq⟩ := h1
    refine Or.inr ⟨a, b, hd, fun f hf ↦ ?_⟩
    rcases hsq f with h2 | h2
    · exact absurd hf h2
    · exact h2

theorem pr3_five : PR3 (Eset 13) ∧ PR3 (Eset 14) ∧ PR3 (Eset 15) ∧ PR3 (Eset 16) ∧
    PR3 (Eset 28) := by
  have h : pr3B (Eset 13) && pr3B (Eset 14) && pr3B (Eset 15) && pr3B (Eset 16) &&
      pr3B (Eset 28) = true := by
    decide +kernel
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h13, h14⟩, h15⟩, h16⟩, h28⟩ := h
  exact ⟨pr3_of_pr3B h13, pr3_of_pr3B h14, pr3_of_pr3B h15, pr3_of_pr3B h16, pr3_of_pr3B h28⟩

theorem tA_not_mem_five : tA ∉ Eset 13 ∧ tA ∉ Eset 14 ∧ tA ∉ Eset 15 ∧ tA ∉ Eset 16 ∧
    tA ∉ Eset 28 := by
  decide +kernel

theorem nonempty_five : (Eset 13).Nonempty ∧ (Eset 14).Nonempty ∧ (Eset 15).Nonempty ∧
    (Eset 16).Nonempty ∧ (Eset 28).Nonempty := by
  refine ⟨⟨tB 2, ?_⟩, ⟨tB 2, ?_⟩, ⟨tB 2, ?_⟩, ⟨tB 2, ?_⟩, ⟨tB 3, ?_⟩⟩ <;> decide +kernel

/-- The five sets are Kempe-closed (by Lemma prop-rules). -/
theorem kempeClosed_five {i : ℕ} (hi : FiveIdx i) : KempeClosed (Eset i) := by
  obtain ⟨n13, n14, n15, n16, n28⟩ := nonempty_five
  obtain ⟨p13, p14, p15, p16, p28⟩ := pr1_five
  obtain ⟨q13, q14, q15, q16, q28⟩ := pr3_five
  obtain ⟨a13, a14, a15, a16, a28⟩ := tA_not_mem_five
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact kempeClosed_of_rules n13 p13 (pr2_of_not_mem a13) q13
  · exact kempeClosed_of_rules n14 p14 (pr2_of_not_mem a14) q14
  · exact kempeClosed_of_rules n15 p15 (pr2_of_not_mem a15) q15
  · exact kempeClosed_of_rules n16 p16 (pr2_of_not_mem a16) q16
  · exact kempeClosed_of_rules n28 p28 (pr2_of_not_mem a28) q28

/-- No nonempty subset of one of the five sets is realisable. -/
theorem not_realisable_of_subset {i : ℕ} (hi : FiveIdx i) {Y : ColourSet} (hY : Y.Nonempty)
    (hYi : Y ⊆ Eset i) : ¬ Realisable Y := by
  rintro ⟨V, E, _, _, _, _, H, P, hl, hP⟩
  obtain ⟨y, hy⟩ := hY
  rw [← hP] at hy
  obtain ⟨g, hg, -⟩ := Pole.mem_Col.mp hy
  exact Pole.five_obstructions hl hi (hP ▸ hYi) g hg

/-- The five sets differ from the realisable members `A₁, …, A₉` of `𝓕`. -/
theorem five_ne_A : ∀ j : Fin 10, Eset 13 ≠ Aset j ∧ Eset 14 ≠ Aset j ∧ Eset 15 ≠ Aset j ∧
    Eset 16 ≠ Aset j ∧ Eset 28 ≠ Aset j := by
  decide +kernel

/-- **Corollary kmn-problems.** No nonempty subset of `E₁₃, E₁₄, E₁₅, E₁₆` or `E₂₈` is
realisable by an ordered cubic `6`-pole.  In particular these five Kempe-closed sets are
unrealisable: Problem 1 of KMN13 (is there a Kempe-closed colour set of degree `6` which is not
realisable?) has an affirmative answer, and Problem 2 (are the Kempe-closed colour sets of
`𝓕 \ {A₁, …, A₉}` realisable?) a negative one. -/
theorem kmn_problems :
    (∀ i, FiveIdx i → ∀ Y : ColourSet, Y.Nonempty → Y ⊆ Eset i → ¬ Realisable Y) ∧
    (∀ i, FiveIdx i → KempeClosed (Eset i) ∧ ¬ Realisable (Eset i)) ∧
    (∃ X : ColourSet, KempeClosed X ∧ ¬ Realisable X) := by
  refine ⟨fun i hi Y hY hYi ↦ not_realisable_of_subset hi hY hYi, fun i hi ↦ ?_, ?_⟩
  · exact ⟨kempeClosed_five hi, not_realisable_of_subset hi (kempeClosed_five hi).1 subset_rfl⟩
  · have hi : FiveIdx 13 := Or.inl rfl
    exact ⟨Eset 13, kempeClosed_five hi, not_realisable_of_subset hi (kempeClosed_five hi).1
      subset_rfl⟩

end SixPoles
end GraphPuzzles
