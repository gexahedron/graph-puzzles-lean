module

public import GraphPuzzles.SignedPermutationSnarks.S7Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: consequences of (H3)

At most one break lies outside the footprint of a replaceable or erasable common interval, and
no nontrivial common interval of odd size is constant (Lemma 7.7).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Con

variable {ι : Type} [DecidableEq ι]

/-- One of the ratio classes of a block of odd size has odd size. -/
theorem exists_odd_ratioClass {U : Strip ι} {I : Finset ι} (hI : U.IsBlock I)
    (hodd : Odd I.card) : ∃ τ : ℤˣ, Odd ((U.restrict I).ratioClass τ).card := by
  have hlen := U.len_restrict_of_subset hI.subset
  have hsum := (U.restrict I).card_ratioClass_add
  rcases Nat.even_or_odd ((U.restrict I).ratioClass 1).card with h | h
  · refine ⟨-1, ?_⟩
    rw [← Nat.not_even_iff_odd] at hodd ⊢
    intro h'
    exact hodd (by rw [← hlen, ← hsum]; exact h.add h')
  · exact ⟨1, h⟩

/-- The form of Lemma 7.3 (b) under (H3). -/
theorem s7FootprintStatement (hSame : S7SameStatement) (hRepl : S7ReplStatement)
    (hB : S7StandardBStatement) : S7FootprintStatement := by
  intro ι _ T U I h1 h3 hTU hI h2 hle hor
  have hlen : U.len = T.len := (hSame ι T U hTU).2.2.1
  obtain ⟨U', hstd, hform⟩ : ∃ U', U.StdRepl I U' ∧
      ((I.card + 2 ≤ U.len ∧ ∃ r ∈ I, ∃ τ : ℤˣ, U' = U.contract I r τ) ∨
        (I.card + 3 ≤ U.len ∧ U' = U.erase I)) := by
    rcases hor with h | h
    · obtain ⟨τ, hτ⟩ := exists_odd_ratioClass hI h.1
      obtain ⟨r, hr⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨U.contract I r τ, .inl ⟨h, r, hr, τ, hτ, rfl⟩,
        .inl ⟨by omega, r, hr, τ, rfl⟩⟩
    · refine ⟨U.erase I, .inr ⟨h, rfl⟩, .inr ⟨?_, rfl⟩⟩
      obtain ⟨a, ha⟩ := h.1
      obtain ⟨b, hb⟩ := h1.odd
      omega
  have hone := (hRepl ι T U U' I hTU hI h2 hle hstd).2 h3
  exact hone ▸ (hB ι U U' I hI hform).2.2

/-- **Lemma 7.7.** -/
theorem s7NoConstantStatement (hSame : S7SameStatement) (hRepl : S7ReplStatement)
    (hC : S7StandardCStatement) : S7NoConstantStatement := by
  intro ι _ T U I h1 h3 hTU hI hodd h2 hle hconst
  obtain ⟨-, -, hlen, -, -, hbr, -⟩ := hSame ι T U hTU
  obtain ⟨τ, hτ⟩ := id hconst
  obtain ⟨r, hr⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
  have hclass : Odd ((U.restrict I).ratioClass τ).card := by
    rw [(Strip.ratioClass_eq_labels_iff _ τ).2 hτ, Strip.card_labels,
      U.len_restrict_of_subset hI.subset]
    exact hodd
  have hρ : ∀ i ∈ I, U.ρ i = τ := fun i hi ↦
    hτ i ((Strip.mem_labels _).mp (by rw [U.labels_restrict_of_subset hI.subset]; exact hi))
  have hone := (hRepl ι T U _ I hTU hI h2 hle
    (.inl ⟨⟨hodd, .inr hconst⟩, r, hr, τ, hclass, rfl⟩)).2 h3
  have hsame := hC ι U I r τ hI (by omega) hr hρ
  have := h1.breaks
  omega

end S7Con
end SignedPermutationSnarks
end GraphPuzzles
