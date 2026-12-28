module

public import GraphPuzzles.PfaffianPermutation.CutsTables

@[expose] public section

/-!
# Lemma 7.1: three edge cuts
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Cuts

open RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin 9 → Fin n}

theorem adj_of {KK : Bool → Fin 9 → Bool} {I J : List ℕ} (hG : GapStmt π f I J)
    (hA : ∀ k, KK false k = true → KK false (k + 1) = true → k ∉ gapNums I)
    (hB : ∀ k, KK true k = true → KK true (k + 1) = true → k ∉ gapNums J) : Adj π f KK := by
  rintro (_ | _) k h1 h2
  · exact RowOK.rotate_of_off (not_not.mp fun h ↦ hA k h1 h2 (hG.1 k h))
  · exact RowOK.rotate_of_off (not_not.mp fun h ↦ hB k h1 h2 (hG.2 k h))

theorem two_le (H : ∀ b, RowOK (row π f b)) : 2 ≤ n := by
  have := Fintype.card_le_of_injective f (f_inj H)
  rw [Fintype.card_fin, Fintype.card_fin] at this
  omega

theorem lists1 : Lists K1 tn1 := by decide +kernel

theorem fits1a : ∀ i ∈ ({0, 1, 3} : Finset (Fin 6)), ∀ j ∈ ({0, 1, 3} : Finset (Fin 6)), i ≠ j →
    (∃ t ∈ tabs1a, Fits K1 tn1 (swapAt 0 2 i j ![2, 2, 1, 0, 0, 1]) t) ∨
      ∀ k, swapAt 0 2 i j ![2, 2, 1, 0, 0, 1] k = ![0, 0, 1, 0, 0, 1] k := by
  decide +kernel

theorem fits1b : ∀ i ∈ ({0, 1, 2, 4} : Finset (Fin 6)), ∀ j ∈ ({0, 1, 2, 4} : Finset (Fin 6)),
    i ≠ j → ∃ t ∈ tabs1b, Fits K1 tn1 (swapAt 0 1 i j ![0, 0, 1, 0, 0, 1]) t := by
  decide +kernel

theorem case1 (hn : n % 2 = 1) (H : ∀ b, RowOK (row π f b))
    (hG : GapStmt π f [1, 2, 8, 9] [2, 3, 4, 8, 9]) : Colourable π := by
  have h2 := two_le H
  have hadj : Adj π f K1 := adj_of hG (by decide) (by decide)
  have h0 : IsWord π f K1 tn1 ![2, 2, 1, 0, 0, 1] :=
    word_first hn H (fun b ↦ cond b 1 0) (fun b ↦ cond b 7 7) (by decide) (by decide)
  obtain ⟨i, hi, j, hj, hij, h1⟩ := h0.step h2 H hadj lists1 0 2 (by decide) {0, 1, 3}
    (by decide) (by decide)
  rcases fits1a i hi j hj hij with ⟨t, -, ht⟩ | hw
  · exact complete H hadj lists1 h1 ht
  · rw [funext hw] at h1
    obtain ⟨i, hi, j, hj, hij, h3⟩ := h1.step h2 H hadj lists1 0 1 (by decide) {0, 1, 2, 4}
      (by decide) (by decide)
    obtain ⟨t, -, ht⟩ := fits1b i hi j hj hij
    exact complete H hadj lists1 h3 ht

theorem lists2 : Lists K2 tn2 := by decide +kernel

theorem fits2a : ∀ i ∈ ({0, 1, 3} : Finset (Fin 6)), ∀ j ∈ ({0, 1, 3} : Finset (Fin 6)), i ≠ j →
    (∃ t ∈ tabs2a, Fits K2 tn2 (swapAt 0 2 i j ![2, 2, 1, 0, 0, 1]) t) ∨
      ∀ k, swapAt 0 2 i j ![2, 2, 1, 0, 0, 1] k = ![0, 0, 1, 0, 0, 1] k := by
  decide +kernel

theorem fits2b : ∀ i ∈ ({0, 1, 2, 4} : Finset (Fin 6)), ∀ j ∈ ({0, 1, 2, 4} : Finset (Fin 6)),
    i ≠ j → ∃ t ∈ tabs2b, Fits K2 tn2 (swapAt 0 1 i j ![0, 0, 1, 0, 0, 1]) t := by
  decide +kernel

theorem case2 (hn : n % 2 = 1) (H : ∀ b, RowOK (row π f b))
    (hG : GapStmt π f [1, 3, 4, 5, 6] [6, 7, 8, 9]) : Colourable π := by
  have h2 := two_le H
  have hadj : Adj π f K2 := adj_of hG (by decide) (by decide)
  have h0 : IsWord π f K2 tn2 ![2, 2, 1, 0, 0, 1] :=
    word_first hn H (fun b ↦ cond b 0 0) (fun b ↦ cond b 5 0) (by decide) (by decide)
  obtain ⟨i, hi, j, hj, hij, h1⟩ := h0.step h2 H hadj lists2 0 2 (by decide) {0, 1, 3}
    (by decide) (by decide)
  rcases fits2a i hi j hj hij with ⟨t, -, ht⟩ | hw
  · exact complete H hadj lists2 h1 ht
  · rw [funext hw] at h1
    obtain ⟨i, hi, j, hj, hij, h3⟩ := h1.step h2 H hadj lists2 0 1 (by decide) {0, 1, 2, 4}
      (by decide) (by decide)
    obtain ⟨t, -, ht⟩ := fits2b i hi j hj hij
    exact complete H hadj lists2 h3 ht

theorem lists3 : Lists K3 tn3 := by decide +kernel

theorem fits3 : ∀ i ∈ ({0, 1, 4} : Finset (Fin 7)), ∀ j ∈ ({0, 1, 4} : Finset (Fin 7)), i ≠ j →
    ∃ t ∈ tabs3, Fits K3 tn3 (swapAt 2 0 i j ![2, 0, 1, 1, 0, 0, 1]) t := by
  decide +kernel

theorem case3 (hn : n % 2 = 1) (H : ∀ b, RowOK (row π f b))
    (hG : GapStmt π f [7, 8, 9] [2, 5, 6]) : Colourable π := by
  have h2 := two_le H
  have hadj : Adj π f K3 := adj_of hG (by decide) (by decide)
  have h0 : IsWord π f K3 tn3 ![2, 0, 1, 1, 0, 0, 1] :=
    word_first hn H (fun b ↦ cond b 1 0) (fun b ↦ cond b 2 5) (by decide) (by decide)
  obtain ⟨i, hi, j, hj, hij, h1⟩ := h0.step h2 H hadj lists3 2 0 (by decide) {0, 1, 4}
    (by decide) (by decide)
  obtain ⟨t, -, ht⟩ := fits3 i hi j hj hij
  exact complete H hadj lists3 h1 ht

/-- **Lemma 7.1.** Each of the three statements on the occupied gaps gives a Tait colouring. -/
theorem cutsStatement : CutsStatement := by
  intro n π hn f hR hS hG
  have H := row_ok hn hR hS
  rcases hG with hG | hG | hG
  · exact case1 hn H hG
  · exact case2 hn H hG
  · exact case3 hn H hG

end Cuts
end PfaffianPermutation
end GraphPuzzles
