module

public import GraphPuzzles.FrankPermutation.MatchingStatements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The Petersen graph has no bipartizing matching of size four

Lemma 7.2 of *Graph Puzzles IV.9*, by a check of all colourings of the ten vertices.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Easy

open LoopMultigraph RemovableCircuits Frank

/-- Two edges of the Petersen graph have a common end. -/
def meet (e f : Fin 15) : Bool :=
  petersen.endAt e 0 == petersen.endAt f 0 || petersen.endAt e 0 == petersen.endAt f 1 ||
    petersen.endAt e 1 == petersen.endAt f 0 || petersen.endAt e 1 == petersen.endAt f 1

/-- The ends of the edge have the same colour. -/
def mono (c : Fin 10 → Bool) (e : Fin 15) : Bool :=
  c (petersen.endAt e 0) == c (petersen.endAt e 1)

/-- Either two edges with ends of one colour meet, or at most three edges can belong to a matching
that contains all edges with ends of one colour. -/
def Good (c : Fin 10 → Bool) : Prop :=
  (∃ e, mono c e = true ∧ ∃ f, mono c f = true ∧ e ≠ f ∧ meet e f = true) ∨
    (Finset.univ.filter fun e ↦ ∀ f, mono c f = true → e = f ∨ meet e f = false).card ≤ 3

instance (c : Fin 10 → Bool) : Decidable (Good c) := by unfold Good; infer_instance

theorem good_bits : ∀ a b c d e f g h i j : Bool, Good ![a, b, c, d, e, f, g, h, i, j] := by
  decide +kernel

theorem good (c : Fin 10 → Bool) : Good c := by
  have h := good_bits (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  have e : ![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9] = c := by
    funext v
    fin_cases v <;> rfl
  rwa [e] at h

/-- Two edges of a matching do not meet. -/
theorem eq_of_meet {M : Finset (Fin 15)} (hM : IsMatching petersen M) {e f : Fin 15}
    (he : e ∈ M) (hf : f ∈ M) (h : meet e f = true) : e = f := by
  obtain ⟨i, j, hij⟩ : ∃ i j, petersen.endAt e i = petersen.endAt f j := by
    simp only [meet, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    exacts [⟨0, 0, h⟩, ⟨0, 1, h⟩, ⟨1, 0, h⟩, ⟨1, 1, h⟩]
  have h1 := Finset.card_le_one.mp (hM (petersen.endAt f j)) (e, i) (by simp [he, hij])
    (f, j) (by simp [hf])
  exact congrArg Prod.fst h1

/-- **Lemma 7.2.** The Petersen graph has no matching of size four whose complement is
bipartite. -/
theorem petersenMatchingStatement : PetersenMatchingStatement := by
  rintro M hM h4 ⟨c, hc⟩
  have hmono : ∀ e, mono c e = true → e ∈ M := by
    intro e he
    by_contra h
    exact hc e h (by simpa [mono] using he)
  rcases good c with ⟨e, he, f, hf, hne, hm⟩ | h
  · exact hne (eq_of_meet hM (hmono e he) (hmono f hf) hm)
  · have hs : M ⊆ Finset.univ.filter fun e ↦ ∀ f, mono c f = true → e = f ∨ meet e f = false := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro f hf
      by_cases h : meet e f = true
      · exact Or.inl (eq_of_meet hM he (hmono f hf) h)
      · exact Or.inr (by simpa using h)
    have := Finset.card_le_card hs
    omega

end Easy
end FrankPermutation
end GraphPuzzles
