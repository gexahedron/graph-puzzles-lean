module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Win
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Input

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned.Win

theorem distinct_sound {a b c d : Fin 4} (h : distinctB a b c d = true) :
    Function.Injective ![a, b, c, d] := by
  simp only [distinctB, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩ := h
  intro x y he
  fin_cases x <;> fin_cases y <;>
    simp_all [Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]

theorem alternating_sound {lt : ℕ → ℕ → Bool} {pos : ℕ → ℕ}
    (lt_ok : ∀ {s t}, lt s t = true → pos s < pos t)
    {a b sa sb ma mb : ℕ} {o : List ℕ} (h : alternatingB lt a b sa sb ma mb o = true) :
    Interleave (pos sa) (pos ma) (pos sb) (pos mb) := by
  simp only [alternatingB, chainB, Bool.and_eq_true, Bool.or_eq_true] at h
  unfold Interleave
  rcases h with h | h | h | h | h | h | h | h <;>
    obtain ⟨-, h₁, h₂, h₃⟩ := h <;>
    have h₄ := lt_ok h₁ <;> have h₅ := lt_ok h₂ <;> have h₆ := lt_ok h₃ <;> omega

variable {n : ℕ} {F : Frame n} {k r i j : ℕ}

theorem markTok_eq (T : TrialData F k r i j) (marks : List ℕ) (a : Fin 8) :
    token F k (markTok i j marks a) =
      (F.shift i).marks8 (j-i) (fun b => token F k (marks.getD b.val 0)) a := by
  unfold markTok Frame.marks8
  split_ifs with ha
  · exact T.start ⟨a.val, ha⟩
  · rfl

end GraphPuzzles.BergeFulkersonPermutation.Unsigned.Win
