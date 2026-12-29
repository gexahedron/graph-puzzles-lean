module

public import GraphPuzzles.SignedPermutationSnarks.EncCurrents
public import GraphPuzzles.SignedPermutationSnarks.EncPos

@[expose] public section

/-!
# Section 4: currents from perfect matchings, and counting along compressed rows

Lemma 4.1 and the equations (4.4), (4.7), (4.8).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Enc

/-- **Lemma 4.1.** -/
theorem encodeStatement : EncodeStatement := encode

/-- A sum is odd if and only if the number of its odd terms is odd. -/
theorem odd_sum {ι : Type} [DecidableEq ι] (J : Finset ι) (g : ι → ℕ) :
    Odd (∑ i ∈ J, g i) ↔ Odd (J.filter fun i ↦ Odd (g i)).card := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases h : Odd (g a)
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha])]
      rw [Nat.odd_iff] at h ih ⊢
      rw [Nat.odd_iff] at ih ⊢
      omega
    · simp only [h, ↓reduceIte]
      rw [← ih]
      rw [Nat.odd_iff] at h ⊢
      rw [Nat.odd_iff]
      omega

/-- Equation (4.4). -/
theorem blockSumStatement : BlockSumStatement := by
  intro ι _ T t lam J p q hmult hJ
  have hA := blockA T hJ
  have hB := blockB T hJ
  have h1 : (J.filter fun i ↦ t i = true) =
      J.filter fun i ↦ Odd (T.rkA i + T.rkB i + if T.ρ i ≠ lam then 1 else 0) :=
    Finset.filter_congr fun i hi ↦ hmult i ((hA.2.2 i).mp hi).1
  have h2 : ∑ i ∈ J, T.rkA i = J.card * p + ∑ k ∈ Finset.range J.card, k := sum_ranks hA
  have h3 : ∑ i ∈ J, T.rkB i = J.card * q + ∑ k ∈ Finset.range J.card, k := sum_ranks hB
  unfold Strip.tOdd
  rw [h1, ← odd_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h2, h3, ← Finset.card_filter, Nat.mul_add, Nat.odd_iff, Nat.odd_iff]
  omega

/-- Equation (4.7) and the remark after it. -/
theorem altStatement : AltStatement := by
  intro ι _ T t c c' e e' 𝒥 sα sβ hne h
  have hA : ∀ J ∈ 𝒥, ∃ p, RowAt T.α J p := fun J hJ ↦ by
    obtain ⟨p, q, hpq⟩ := (h.blocks J hJ).1
    exact ⟨p, blockA T hpq⟩
  have hB : ∀ J ∈ 𝒥, ∃ p, RowAt T.β J p := fun J hJ ↦ by
    obtain ⟨p, q, hpq⟩ := (h.blocks J hJ).1
    exact ⟨q, blockB T hpq⟩
  have hneB : 1 ≤ T.β.length := by rw [← T.perm.length_eq]; exact hne
  obtain ⟨a1, a2⟩ := alternate T.nodup hA h.disjoint sα c c' hne
    (fun J hJ i hi ↦ ((h.O1 J hJ).2 i hi).1) h.O2A h.O3A.1 h.O3A.2
  obtain ⟨b1, b2⟩ := alternate (nodupB T) hB h.disjoint sβ e e' hneB
    (fun J hJ i hi ↦ ((h.O1 J hJ).2 i hi).2) h.O2B h.O3B.1 h.O3B.2
  refine ⟨fun i hi _ ↦ ?_, fun i hi _ ↦ ?_, ?_, ?_⟩
  · rw [entriesBefore_eq 𝒥 T.nodup]
    exact a1 _ i (get_idx hi)
  · rw [entriesBefore_eq 𝒥 (nodupB T)]
    exact b1 _ i (get_idx (T.perm.mem_iff.mp hi))
  · rw [numEntries_eq 𝒥 T.nodup hA]
    exact a2
  · rw [numEntries_eq 𝒥 (nodupB T) hB]
    exact b2

/-- Equation (4.8). -/
theorem posStatement : PosStatement := by
  intro ι _ T 𝒥 hbl hd
  obtain ⟨a1, a2⟩ := pos_row T.nodup (fun J hJ ↦ by
    obtain ⟨p, q, hpq⟩ := hbl J hJ
    exact ⟨p, blockA T hpq⟩) hd
  obtain ⟨b1, b2⟩ := pos_row (nodupB T) (fun J hJ ↦ by
    obtain ⟨p, q, hpq⟩ := hbl J hJ
    exact ⟨q, blockB T hpq⟩) hd
  refine ⟨fun i hi hout ↦ ⟨a1 i hi hout, b1 i (T.perm.mem_iff.mp hi) hout⟩, a2, ?_⟩
  rw [b2, ← T.perm.length_eq]
  rfl

end Enc
end SignedPermutationSnarks
end GraphPuzzles
