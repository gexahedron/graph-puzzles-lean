module

public import GraphPuzzles.SixPoles.Switch

@[expose] public section

/-!
# The colourings of a pole and reorderings of its free ends

`P.colourings` is the finite set of `3`-edge-colourings of an ordered pole.  For a
permutation `σ` of the free ends, `P.reorderBy σ` is the same pole with the free ends read in
the order `σ`: its colour vectors are `x ∘ σ`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace Pole

variable {H : LoopMultigraph V E} {k : ℕ}

open Classical in
/-- The finite set of colourings of a pole. -/
noncomputable def colourings (P : Pole H k) : Finset (E → Color) :=
  Finset.univ.filter P.IsColouring

theorem mem_colourings {P : Pole H k} {g : E → Color} :
    g ∈ P.colourings ↔ P.IsColouring g := by
  classical
  simp [colourings]

theorem mem_closedSets {m : Fin k → Fin k} {A : Finset (Fin k)} :
    A ∈ closedSets m ↔ ∀ i ∈ A, m i ∈ A := by
  simp [closedSets]

/-- The pole `P` with its free ends read in the order `σ`. -/
def reorderBy (P : Pole H k) (σ : Equiv.Perm (Fin k)) : Pole H k where
  Es := P.Es
  inner := P.inner
  term := P.term ∘ σ
  term_injective := P.term_injective.comp σ.injective
  term_not_inner t := P.term_not_inner _
  ends_mem e he i := by
    rcases P.ends_mem e he i with h | ⟨t, ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨σ.symm t, by simp [ht]⟩
  inner_cubic := P.inner_cubic
  inner_closed := P.inner_closed
  term_unique t := P.term_unique (σ t)

variable (P : Pole H k) (σ : Equiv.Perm (Fin k))

theorem live_reorderBy {t : Fin k} : (P.reorderBy σ).Live t ↔ P.Live (σ t) := Iff.rfl

theorem isColouring_reorderBy {g : E → Color} :
    (P.reorderBy σ).IsColouring g ↔ P.IsColouring g := Iff.rfl

theorem bd_reorderBy (g : E → Color) : (P.reorderBy σ).bd g = P.bd g ∘ σ := by
  funext t
  by_cases hl : P.Live (σ t)
  · obtain ⟨d, hd, hdE⟩ := hl
    rw [Function.comp_apply, P.bd_eq hd hdE]
    exact (P.reorderBy σ).bd_eq (t := t) hd hdE
  · have hl' : ¬ (P.reorderBy σ).Live t := hl
    rw [Function.comp_apply, P.bd_of_not_live hl, (P.reorderBy σ).bd_of_not_live hl']

end Pole
end SixPoles
end GraphPuzzles
