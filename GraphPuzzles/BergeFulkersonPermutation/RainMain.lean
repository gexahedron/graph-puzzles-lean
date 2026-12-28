module

public import GraphPuzzles.BergeFulkersonPermutation.RainExists

@[expose] public section

/-!
# The sum over the rainbow words on four groups

`rain4Statement`: the number of rainbow words constant on the pairs of `J` is odd iff `f(J) = 1`
(*Graph Puzzles I.2*, Section 3, equation (4)).
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Rain

theorem mem_rain4_iff {J : Equiv.Perm (Fin 4 × Fin 4)} {t : GWord 4} :
    (t ∈ rain4 ∧ ∀ x, t (J x) = t x) ↔ IsWord J t ∧ invEven (fun i ↦ t (2, i)) = true := by
  rw [← card_inversions]
  exact ⟨fun h ↦ ⟨⟨h.1.1, h.1.2.1, h.2⟩, h.1.2.2⟩, fun h ↦ ⟨⟨h.1.1, h.1.2.1, h.2⟩, h.1.2.2⟩⟩

theorem gmult_eq (J : Equiv.Perm (Fin 4 × Fin 4)) (g h : Fin 4) : gmult J g h = mult J g h := by
  rw [gmult, mult, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The words of a loopless pairing are counted by permutations of the colours. -/
theorem card_words {J : Equiv.Perm (Fin 4 × Fin 4)} (hJ : ∀ x, J (J x) = x)
    (hl : ∀ x, (J x).1 ≠ x.1) {t : GWord 4} (ht : IsWord J t) :
    Nat.card {s : GWord 4 // s ∈ rain4 ∧ ∀ x, s (J x) = s x} =
      (Finset.univ.filter fun ρ : Equiv.Perm (Fin 4) ↦ (∀ x, typ J (ρ x) = typ J x) ∧
        (invEven (shift (typ J) ρ 2) == invEven fun i ↦ t (2, i)) = true).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  have par : ∀ ρ : Equiv.Perm (Fin 4), (∀ x, typ J (ρ x) = typ J x) →
      invEven (fun i ↦ recolour J t ρ (2, i)) =
        (invEven (shift (typ J) ρ 2) == invEven fun i ↦ t (2, i)) := fun ρ h ↦ by
    rw [← invEven_comp (f := shift (typ J) ρ 2) (p := fun i ↦ t (2, i))
      (shift_injective ρ.injective h 2) fun i j hij ↦ ht.2.1 2 i j hij]
    rfl
  refine Nat.card_congr (Equiv.ofBijective (fun ρ ↦ ⟨recolour J t ρ.1, mem_rain4_iff.2
    ⟨isWord_recolour hJ ht ρ.1.injective ρ.2.1, (par ρ.1 ρ.2.1).trans ρ.2.2⟩⟩)
    ⟨fun ρ σ h ↦ ?_, fun s ↦ ?_⟩)
  · exact Subtype.ext (Equiv.ext (congrFun
      (recolour_injective hJ ht (congrArg Subtype.val h))))
  · obtain ⟨h1, h2⟩ := mem_rain4_iff.1 s.2
    obtain ⟨ρ, h3, h4⟩ := exists_recolour hJ hl ht h1
    exact ⟨⟨ρ, h3, by rw [← par ρ h3, h4, h2]⟩, Subtype.ext h4⟩

/-- Four groups, the sum over the rainbow words. -/
theorem rain4Statement : Rain4Statement := by
  intro J hJ hne
  by_cases hl : ∀ x, (J x).1 ≠ x.1
  · obtain ⟨t, ht⟩ := exists_word hJ hl
    rw [card_words hJ hl ht, count_types (typ J) _ fun x ↦ hl (0, x), fval, gmult_eq, gmult_eq]
    exact ⟨fun h ↦ ⟨hl, h⟩, fun h ↦ h.2⟩
  · have hf : ¬fval J := fun h ↦ hl h.1
    push Not at hl
    obtain ⟨x, hx⟩ := hl
    have : IsEmpty {t : GWord 4 // t ∈ rain4 ∧ ∀ x, t (J x) = t x} :=
      ⟨fun t ↦ hne x ((mem_rain4_iff.1 t.2).1.eq_of_fst hx (t.2.2 x))⟩
    rw [Nat.card_of_isEmpty]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hf⟩

end Rain
end BergeFulkersonPermutation
end GraphPuzzles
