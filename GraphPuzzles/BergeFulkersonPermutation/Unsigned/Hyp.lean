module

public import GraphPuzzles.BergeFulkersonPermutation.Defs

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n : ℕ}

/-- Failure of the one-spoke pairs, with no hypothesis about four-spoke trials. -/
def TwoHyp (F : Frame n) : Prop :=
  n % 2 = 1 ∧ 3 ≤ n ∧
  ∀ (i : Fin n) (ℓ : ℕ), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n →
    ¬ Succeeds F.π (twoMult F.π i ℓ)

theorem TwoHyp.not_succeeds {F : Frame n} (h : TwoHyp F) {ℓ : ℕ}
    (hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) (hn : ℓ < n) :
    ¬ Succeeds F.π (F.mult ℓ) := by
  unfold Frame.mult
  split_ifs <;> exact h.2.2 _ ℓ hℓ hn

theorem TwoHyp.shift {F : Frame n} (h : TwoHyp F) (s : ℕ) : TwoHyp (F.shift s) := h

theorem TwoHyp.flip {F : Frame n} (h : TwoHyp F) : TwoHyp F.flip := h

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
