module

public import GraphPuzzles.EvenCycles.Compose
public import GraphPuzzles.EvenCycles.Frame

@[expose] public section

/-!
# A ring of two-track pieces (Lemma 3.1, Case 2)

Pieces `R₀, …, R_{r-1}` with two-track decompositions between consecutive vertices
`A₀, …, A_{r-1}, A_r = A₀`, which meet only at the shared vertices, combine into two cycles
`L₁, L₂` (the concatenations of the first and of the second paths) and the remaining cycles.
The two cycles are even when the parities of the first paths and those of the second paths
both add up to `0`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

theorem vmem_sum_range {R : ℕ → SGraph α} {r : ℕ} {v : α}
    (h : VMem v (∑ j ∈ Finset.range r, R j)) : ∃ j < r, VMem v (R j) := by
  obtain ⟨j, hj, h⟩ := Pres.vmem_finset_sum h
  exact ⟨j, Finset.mem_range.mp hj, h⟩

/-- Series composition along `A₀, A₁, …, A_r`. -/
theorem TwoTrack.series_range (A : ℕ → α) (R : ℕ → SGraph α) (t t' : ℕ → F₂) :
    ∀ r, 1 ≤ r → (∀ j < r, TwoTrack (R j) (A j) (A (j + 1)) (t j) (t' j)) →
    (∀ k, k + 1 < r → ∀ v, (v = A 0 ∨ v = A (k + 1) ∨
        VMem v (∑ j ∈ Finset.range (k + 1), R j)) →
      (v = A (k + 1) ∨ v = A (k + 2) ∨ VMem v (R (k + 1))) → v = A (k + 1)) →
    TwoTrack (∑ j ∈ Finset.range r, R j) (A 0) (A r) (∑ j ∈ Finset.range r, t j)
      (∑ j ∈ Finset.range r, t' j)
  | 0, h, _, _ => absurd h (by omega)
  | 1, _, hT, _ => by simpa using hT 0 (by omega)
  | r + 2, _, hT, hd => by
    have ih := TwoTrack.series_range A R t t' (r + 1) (by omega)
      (fun j hj ↦ hT j (by omega)) (fun k hk ↦ hd k (by omega))
    rw [Finset.sum_range_succ R (r + 1), Finset.sum_range_succ t (r + 1),
      Finset.sum_range_succ t' (r + 1)]
    exact TwoTrack.series ih (hT (r + 1) (by omega)) (hd r (by omega))

/-- **The ring.** -/
theorem hasECD_ring {r : ℕ} (hr : 2 ≤ r) (A : ℕ → α) (R : ℕ → SGraph α) (t t' : ℕ → F₂)
    (hT : ∀ j < r, TwoTrack (R j) (A j) (A (j + 1)) (t j) (t' j))
    (hA : ∀ i < r, ∀ j < r, A i = A j → i = j) (hwrap : A r = A 0)
    (hsite : ∀ j < r, ∀ v, VMem v (R j) → v = A j ∨ v = A (j + 1) ∨
      ((∀ l < r, l ≠ j → ¬ VMem v (R l)) ∧ ∀ i < r, v ≠ A i))
    (ht : ∑ j ∈ Finset.range r, t j = 0) (ht' : ∑ j ∈ Finset.range r, t' j = 0) :
    HasECD (∑ j ∈ Finset.range r, R j) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hA' : ∀ i j, i < q + 1 → j < q + 1 → i ≠ j → A i ≠ A j :=
    fun i j hi hj hij he ↦ hij (hA i hi j hj he)
  have hser := TwoTrack.series_range A R t t' q (by omega) (fun j hj ↦ hT j (by omega)) ?_
  · have hlast := (hT q (by omega)).symm
    rw [hwrap] at hlast
    rw [Finset.sum_range_succ]
    refine TwoTrack.close hser hlast ?_ ?_ ?_
    · intro v hv hvq
      obtain ⟨j, hj, hvj⟩ := vmem_sum_range hv
      have key : ∀ i ≤ q, v = A i → v = A 0 ∨ v = A q := by
        intro i hi hvi
        rcases hsite q (by omega) v hvq with h | h | ⟨-, h⟩
        · exact Or.inr h
        · rw [hwrap] at h; exact Or.inl h
        · exact absurd hvi (h i (by omega))
      rcases hsite j (by omega) v hvj with h | h | ⟨h, -⟩
      · exact key j (by omega) h
      · exact key (j + 1) (by omega) h
      · exact absurd hvq (h q (by omega) (by omega))
    · rw [Finset.sum_range_succ] at ht
      linear_combination (norm := f2norm) ht
    · rw [Finset.sum_range_succ] at ht'
      linear_combination (norm := f2norm) ht'
  · intro k hk v h1 h2
    rcases h1 with h1 | h1 | h1
    · rcases h2 with h2 | h2 | h2
      · exact h2
      · exact absurd (h1.symm.trans h2) (hA' 0 (k + 2) (by omega) (by omega) (by omega))
      · rcases hsite (k + 1) (by omega) v h2 with h | h | ⟨-, h⟩
        · exact h
        · exact absurd (h1.symm.trans h) (hA' 0 (k + 2) (by omega) (by omega) (by omega))
        · exact absurd h1 (h 0 (by omega))
    · exact h1
    · obtain ⟨j, hj, hvj⟩ := vmem_sum_range h1
      rcases h2 with h2 | h2 | h2
      · exact h2
      · rcases hsite j (by omega) v hvj with h | h | ⟨-, h⟩
        · exact absurd (h.symm.trans h2) (hA' j (k + 2) (by omega) (by omega) (by omega))
        · exact absurd (h.symm.trans h2) (hA' (j + 1) (k + 2) (by omega) (by omega) (by omega))
        · exact absurd h2 (h (k + 2) (by omega))
      · rcases hsite j (by omega) v hvj with h | h | ⟨h, -⟩
        · rcases hsite (k + 1) (by omega) v h2 with h' | h' | ⟨-, h'⟩
          · exact h'
          · exact absurd (h.symm.trans h') (hA' j (k + 2) (by omega) (by omega) (by omega))
          · exact absurd h (h' j (by omega))
        · rcases hsite (k + 1) (by omega) v h2 with h' | h' | ⟨-, h'⟩
          · exact h'
          · exact absurd (h.symm.trans h') (hA' (j + 1) (k + 2) (by omega) (by omega)
              (by omega))
          · exact absurd h (h' (j + 1) (by omega))
        · exact absurd h2 (h (k + 1) (by omega) (by omega))

end GraphPuzzles.EvenCycles
