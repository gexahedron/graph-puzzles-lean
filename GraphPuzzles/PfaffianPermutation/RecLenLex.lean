module

public import GraphPuzzles.PfaffianPermutation.RecStatements

@[expose] public section

/-!
# The comparison of lengths: lists of elementary intervals

Section 6 of *Graph Puzzles IV.8*, "The comparison of lengths". The lists `WinSpec.arc` of cyclic
intervals of indices, and the three rules: if `lexSmaller` holds, the vector of the lengths of the
proposed copy is lexicographically smaller than that of the chosen one.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecLen

open WinSpec Rec

/-! ### Cyclic intervals of indices -/

theorem arc_lt {N p q : ℕ} (hp : p ≤ N) (hq : q ≤ N) {i : ℕ} (hi : i ∈ arc N p q) : i < N := by
  unfold arc at hi
  split_ifs at hi
  · rw [List.mem_range'_1] at hi
    omega
  · rw [List.mem_append, List.mem_range'_1, List.mem_range] at hi
    omega

theorem arc_nodup (N p q : ℕ) : (arc N p q).Nodup := by
  unfold arc
  split_ifs with h
  · exact List.nodup_range'
  · refine List.nodup_append.mpr ⟨List.nodup_range', List.nodup_range, fun a ha b hb ↦ ?_⟩
    rw [List.mem_range'_1] at ha
    rw [List.mem_range] at hb
    omega

theorem start_mem_arc {N p q : ℕ} (hp : p < N) : p ∈ arc N p q := by
  unfold arc
  split_ifs with h
  · rw [List.mem_range'_1]
    omega
  · rw [List.mem_append, List.mem_range'_1]
    omega

section Sum

variable {N n : ℕ} {P d : ℕ → ℕ} (hs : ∀ i, i + 1 < N → P i + d i = P (i + 1))

include hs in
theorem sum_range' (p k : ℕ) (hk : p + k < N) :
    P p + ((List.range' p k).map d).sum = P (p + k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ← Nat.add_assoc, hs p (by omega),
      ih (p + 1) (by omega)]
    congr 1
    omega

include hs in
/-- Telescoping: `P` are the positions of `N` points on a row of length `n`, and `d i` is the
distance from the point `i` to the next one, cyclically. -/
theorem sum_arc (hl : P (N - 1) + d (N - 1) = n + P 0) {p q : ℕ} (hp : p < N) (hq : q < N) :
    P p + ((arc N p q).map d).sum = if p < q then P q else n + P q := by
  unfold arc
  split_ifs with h
  · rw [sum_range' hs p (q - p) (by omega)]
    congr 1
    omega
  · have h1 := sum_range' hs p (N - 1 - p) (by omega)
    have h2 := sum_range' hs 0 q (by omega)
    have h3 : p + (N - 1 - p) = N - 1 := by omega
    have h4 : N - p = N - 1 - p + 1 := by omega
    rw [h3] at h1
    rw [Nat.zero_add] at h2
    rw [h4, List.range'_concat, Nat.one_mul, h3, List.range_eq_range']
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega

end Sum

/-! ### The three rules -/

theorem on_length_idxOf (P : Points) (r x : ℕ) : (P.on r).idxOf x ≤ (P.on r).length :=
  List.idxOf_le_length

/-- The intervals of a gap are distinct, and they are intervals of the row. -/
theorem gapIntervals_spec (P : Points) (N : Naming) {g : ℕ × ℕ} (hg : g.1 < 2) :
    (gapIntervals P N g).Nodup ∧ ∀ u ∈ gapIntervals P N g, u / 2 < (P.on (u % 2)).length := by
  have hr : (if N.swap then 1 - g.1 else g.1) < 2 := by split_ifs <;> omega
  unfold gapIntervals
  simp only
  generalize (if N.swap then 1 - g.1 else g.1) = r at hr
  constructor
  · refine List.Nodup.map (fun a b h ↦ by omega) ?_
    split_ifs <;> exact arc_nodup _ _ _
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    have h1 : (2 * i + r) % 2 = r := by omega
    have h2 : (2 * i + r) / 2 = i := by omega
    rw [h1, h2]
    split_ifs at hi <;>
      exact arc_lt (on_length_idxOf _ _ _) (on_length_idxOf _ _ _) hi

theorem length_le_sum {ℓ : ℕ → ℕ} {l : List ℕ} (h : ∀ u ∈ l, 0 < ℓ u) :
    l.length ≤ (l.map ℓ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- A proper part of a set of intervals of positive length has a smaller length. -/
theorem sum_lt_of_subset {ℓ : ℕ → ℕ} {l l' : List ℕ} (hn : l.Nodup) (hs : l ⊆ l')
    (hl : l.length < l'.length) (h : ∀ u ∈ l', 0 < ℓ u) : (l.map ℓ).sum < (l'.map ℓ).sum := by
  obtain ⟨l₁, hp, hl₁⟩ := hn.subperm hs
  obtain ⟨t, ht⟩ := hl₁.exists_perm_append
  replace ht := ht.trans (hp.append_right t)
  have h1 := (ht.map ℓ).sum_eq
  rw [List.map_append, List.sum_append] at h1
  have h2 := length_le_sum (l := t) (ℓ := ℓ) fun u hu ↦
    h u (ht.mem_iff.mpr (List.mem_append_right _ hu))
  have h3 := ht.length_eq
  rw [List.length_append] at h3
  omega

theorem sum_unit {ℓ : ℕ → ℕ} {units l : List ℕ} (hu : ∀ u ∈ units, ℓ u = 1)
    (h : isUnit units l = true) : (l.map ℓ).sum = 1 := by
  unfold isUnit at h
  split at h
  · simpa using hu _ (List.contains_iff_mem.mp h)
  · exact absurd h Bool.false_ne_true

/-- The three rules of the comparison of lengths. -/
theorem lex_rules : LexStatement := by
  intro P units N gs ℓ hg hpos hu h
  induction gs with
  | nil => exact absurd h Bool.false_ne_true
  | cons g gs ih =>
    have hg1 := hg g List.mem_cons_self
    obtain ⟨hn, -⟩ := gapIntervals_spec P N hg1
    obtain ⟨-, ho⟩ := gapIntervals_spec P chosen hg1
    rw [List.map_cons, List.map_cons, List.cons_lt_cons_iff]
    rw [lexSmaller] at h
    simp only at h
    split_ifs at h with hc
    · refine Or.inr ⟨?_, ih (fun g' hg' ↦ hg g' (List.mem_cons_of_mem _ hg')) h⟩
      rw [sameLength, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with hc | ⟨h1, h2⟩
      · rw [hc]
      · rw [sum_unit hu h1, sum_unit hu h2]
    · left
      rw [shorter, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_iff, decide_eq_true_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact sum_lt_of_subset hn (fun u hu' ↦ List.contains_iff_mem.mp (h1 u hu')) h2
          fun u hu' ↦ hpos u (ho u hu')
      · rw [sum_unit hu h1]
        exact lt_of_lt_of_le h2 (length_le_sum fun u hu' ↦ hpos u (ho u hu'))

end RecLen
end PfaffianPermutation
end GraphPuzzles
