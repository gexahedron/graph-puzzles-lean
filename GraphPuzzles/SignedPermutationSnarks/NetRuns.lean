module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Lemma 5.3: maximal runs in one segment

The sums over the maximal runs of a set `X` in a segment, written as sums over positions, and
the telescoping identities of the proof of Lemma 5.3.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Net

open Classical in
/-- Telescoping over the maximal runs of a set of positions. -/
theorem telescope (χ : ℕ → Prop) (C : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (if χ j then C (j + 1) - C j else 0) =
      (∑ j ∈ Finset.range n, if χ j ∧ ¬ χ (j + 1) then C (j + 1) else 0) -
      (∑ j ∈ Finset.range n, if χ j ∧ (j = 0 ∨ ¬ χ (j - 1)) then C j else 0) +
      (if n ≠ 0 ∧ χ (n - 1) ∧ χ n then C n else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    by_cases h0 : n = 0 <;> by_cases h1 : χ (n - 1) <;> by_cases h2 : χ n <;>
      by_cases h3 : χ (n + 1) <;> simp [h0, h1, h2, h3] <;> simp_all <;> ring

variable {ι : Type}

/-- The label at the position `j` lies in `X`. -/
def At (l : List ι) (X : Finset ι) (j : ℕ) : Prop := ∃ i, l[j]? = some i ∧ i ∈ X

theorem At.lt {l : List ι} {X : Finset ι} {j : ℕ} (h : At l X j) : j < l.length := by
  obtain ⟨i, hi, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 hi).1

theorem isMaxRun_iff (s : Seg ι) (X : Finset ι) (p q : ℕ) :
    s.IsMaxRun X p q ↔ p < q ∧ (∀ j, p ≤ j → j < q → At s.l X j) ∧
      (p = 0 ∨ ¬ At s.l X (p - 1)) ∧ ¬ At s.l X q := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h3, ?_, fun ⟨i, hi, hX⟩ ↦ h5 i hi hX⟩
    rcases Nat.eq_zero_or_pos p with h | h
    · exact .inl h
    · exact .inr fun ⟨i, hi, hX⟩ ↦ h4 i h hi hX
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h2, fun i hp hi hX ↦ ?_, fun i hi hX ↦ h4 ⟨i, hi, hX⟩⟩
    · have := (h2 (q - 1) (by omega) (by omega)).lt
      omega
    · rcases h3 with h | h
      · omega
      · exact h ⟨i, hi, hX⟩

open Classical in
/-- A sum over the maximal runs as a sum over the last positions minus a sum over the first
positions of runs. -/
theorem sum_runs (s : Seg ι) (X : Finset ι) (A B : ℕ → ℤ) :
    ∑ pq ∈ ((Finset.range (s.l.length + 1)) ×ˢ (Finset.range (s.l.length + 1))).filter
      (fun pq ↦ s.IsMaxRun X pq.1 pq.2), (A pq.2 - B pq.1) =
    (∑ j ∈ Finset.range s.l.length, if At s.l X j ∧ ¬ At s.l X (j + 1) then A (j + 1) else 0) -
    ∑ j ∈ Finset.range s.l.length, if At s.l X j ∧ (j = 0 ∨ ¬ At s.l X (j - 1)) then B j else 0 := by
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun pq _ ↦ pq.2 - 1) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isMaxRun_iff] at h ⊢
      obtain ⟨-, h1, h2, h3, h4⟩ := h
      have h5 := h2 (q - 1) (by omega) (by omega)
      rw [show q - 1 + 1 = q by omega]
      exact ⟨h5.lt, h5, h4⟩
    · rintro ⟨p, q⟩ h ⟨p', q'⟩ h' e
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isMaxRun_iff] at h h' e
      obtain ⟨-, h1, h2, h3, h4⟩ := h
      obtain ⟨-, h1', h2', h3', h4'⟩ := h'
      obtain rfl : q = q' := by omega
      have : p = p' := by
        rcases lt_trichotomy p p' with hlt | rfl | hlt
        · rcases h3' with h | h
          · omega
          · exact absurd (h2 (p' - 1) (by omega) (by omega)) h
        · rfl
        · rcases h3 with h | h
          · omega
          · exact absurd (h2' (p - 1) (by omega) (by omega)) h
      rw [this]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hj, h1, h2⟩ := hj
      have hex : ∃ p, ∀ k, p ≤ k → k < j + 1 → At s.l X k :=
        ⟨j, fun k hk hk' ↦ by obtain rfl : k = j := by omega
                              exact h1⟩
      have hle : Nat.find hex ≤ j := Nat.find_min' hex fun k hk hk' ↦ by
        obtain rfl : k = j := by omega
        exact h1
      refine ⟨(Nat.find hex, j + 1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isMaxRun_iff]
      refine ⟨⟨by omega, by omega⟩, by omega, Nat.find_spec hex, ?_, h2⟩
      by_contra! hcon
      refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) fun k hk hk' ↦ ?_
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact hcon.2
      · exact Nat.find_spec hex k (by omega) hk'
    · rintro ⟨p, q⟩ h
      simp only [Finset.mem_filter, isMaxRun_iff] at h
      dsimp only
      rw [show q - 1 + 1 = q by omega]
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun pq _ ↦ pq.1) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isMaxRun_iff] at h ⊢
      obtain ⟨-, h1, h2, h3, h4⟩ := h
      have h5 := h2 p le_rfl h1
      exact ⟨h5.lt, h5, h3⟩
    · rintro ⟨p, q⟩ h ⟨p', q'⟩ h' e
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isMaxRun_iff] at h h' e
      obtain ⟨-, h1, h2, h3, h4⟩ := h
      obtain ⟨-, h1', h2', h3', h4'⟩ := h'
      subst e
      have : q = q' := by
        rcases lt_trichotomy q q' with hlt | rfl | hlt
        · exact absurd (h2' q (by omega) hlt) h4
        · rfl
        · exact absurd (h2 q' (by omega) hlt) h4'
      rw [this]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hj, h1, h2⟩ := hj
      have hex : ∃ q, j < q ∧ ¬ At s.l X q := ⟨s.l.length, hj, fun h ↦ absurd h.lt (by omega)⟩
      have hle : Nat.find hex ≤ s.l.length :=
        Nat.find_min' hex ⟨hj, fun h ↦ absurd h.lt (by omega)⟩
      refine ⟨(j, Nat.find hex), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, isMaxRun_iff]
      refine ⟨⟨by omega, by omega⟩, (Nat.find_spec hex).1, fun k hk hk' ↦ ?_, h2,
        (Nat.find_spec hex).2⟩
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · by_contra hcon
        exact Nat.find_min hex hk' ⟨hlt, hcon⟩
    · rintro ⟨p, q⟩ _
      rfl

open Classical in
/-- The maximal gains: the telescoping sum plus twice the number of runs of `X` that end at an
inner gap. -/
theorem maxGain_eq (s : Seg ι) (X : Finset ι) :
    s.maxGain X = (∑ j ∈ Finset.range s.l.length,
        if At s.l X j then s.cmin (j + 1) - s.cmin j else 0) +
      2 * ∑ j ∈ Finset.range s.l.length,
        if At s.l X j ∧ (j + 1 < s.l.length ∧ ¬ At s.l X (j + 1)) then 1 else 0 := by
  have hend : ¬ At s.l X s.l.length := fun h ↦ absurd h.lt (by omega)
  rw [Seg.maxGain, sum_runs, telescope]
  simp only [hend, and_false, ↓reduceIte, add_zero]
  have : ∀ j ∈ Finset.range s.l.length,
      (if At s.l X j ∧ ¬ At s.l X (j + 1) then s.cmax (j + 1) else 0) =
      (if At s.l X j ∧ ¬ At s.l X (j + 1) then s.cmin (j + 1) else 0) +
      2 * (if At s.l X j ∧ (j + 1 < s.l.length ∧ ¬ At s.l X (j + 1)) then 1 else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h1 : At s.l X j <;> by_cases h2 : At s.l X (j + 1) <;>
      by_cases h3 : j + 1 = s.l.length <;>
      simp only [h1, h2, true_and, false_and, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, mul_zero, add_zero]
    · simp [Seg.cmax, Seg.cmin, h3]
    · have h4 : j + 1 < s.l.length := by omega
      simp only [Seg.cmax, Seg.cmin, h3, h4, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]
      split_ifs <;> norm_num
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.mul_sum]
  ring

open Classical in
/-- The minimal gains: the telescoping sum minus twice the number of runs of `X` that begin at
an inner gap. -/
theorem minGain_eq (s : Seg ι) (X : Finset ι) :
    s.minGain X = (∑ j ∈ Finset.range s.l.length,
        if At s.l X j then s.cmin (j + 1) - s.cmin j else 0) -
      2 * ∑ j ∈ Finset.range s.l.length,
        if At s.l X j ∧ (0 < j ∧ ¬ At s.l X (j - 1)) then 1 else 0 := by
  have hend : ¬ At s.l X s.l.length := fun h ↦ absurd h.lt (by omega)
  rw [Seg.minGain, sum_runs, telescope]
  simp only [hend, and_false, ↓reduceIte, add_zero]
  have : ∀ j ∈ Finset.range s.l.length,
      (if At s.l X j ∧ (j = 0 ∨ ¬ At s.l X (j - 1)) then s.cmax j else 0) =
      (if At s.l X j ∧ (j = 0 ∨ ¬ At s.l X (j - 1)) then s.cmin j else 0) +
      2 * (if At s.l X j ∧ (0 < j ∧ ¬ At s.l X (j - 1)) then 1 else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h1 : At s.l X j <;> by_cases h2 : At s.l X (j - 1) <;>
      by_cases h3 : j = 0 <;>
      simp only [h1, h2, h3, true_and, false_and, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, mul_zero, add_zero, true_or, or_true, or_false,
        lt_self_iff_false]
    · simp [Seg.cmax, Seg.cmin]
    · simp [Seg.cmax, Seg.cmin]
    · have h4 : 0 < j := by omega
      have h5 : j ≠ s.l.length := by omega
      simp only [Seg.cmax, Seg.cmin, h3, h4, h5, ↓reduceIte]
      split_ifs <;> norm_num
    all_goals simp [Seg.cmax, Seg.cmin]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.mul_sum]
  ring

end Net
end SignedPermutationSnarks
end GraphPuzzles
