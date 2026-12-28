module

public import GraphPuzzles.PfaffianPermutation.RecLenLex
public import GraphPuzzles.PfaffianPermutation.WinSuppRow

@[expose] public section

/-!
# Elementary intervals of one row

Section 6 of *Graph Puzzles IV.8*. The points of a row, in their order, cut it into elementary
intervals; the distance between two points is the sum of the lengths of the intervals between them.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecLen

open BergeFulkersonPermutation WinSpec Win

variable {n : ℕ}

/-- Distances in terms of the positions counted from a fixed slot. -/
theorem off_base (r a b : Fin n) :
    off a b = if off r a ≤ off r b then off r b - off r a else off r b + n - off r a := by
  have h1 := r.isLt
  have h2 := a.isLt
  have h3 := b.isLt
  simp only [Fifteen.off_eq]
  split_ifs <;> omega

theorem off_rev (a b : Fin n) : off a.rev b.rev = off b a := by
  have h2 := a.isLt
  have h3 := b.isLt
  simp only [Fifteen.off_eq, Fin.val_rev]
  split_ifs <;> omega

theorem getD_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [hi]

/-- The distance from the point with the index `i` of the list `l` to the next one, cyclically;
the point `p` has the slot `t p`. -/
def step (t : ℕ → Fin n) (l : List ℕ) (i : ℕ) : ℕ :=
  off (t (l.getD i 0)) (t (l.getD ((i + 1) % l.length) 0))

section Row

variable {r : Fin n} {t : ℕ → Fin n} {K : ℕ} {L : List Slot} (h : Describes r t K L)

include h in
theorem row_length : (L.map Slot.pt).length = K := by
  rw [h.perm.length_eq, List.length_range]

include h in
theorem row_sorted {i j : ℕ} (hij : i < j) (hj : j < K) :
    off r (t ((L.map Slot.pt).getD i 0)) < off r (t ((L.map Slot.pt).getD j 0)) := by
  have hl := row_length h
  rw [List.length_map] at hl
  have := List.pairwise_iff_getElem.mp h.sorted i j (by omega) (by omega) hij
  simpa [hl, hj, hij.trans hj] using this

include h in
theorem idx_lt {p : ℕ} (hp : p < K) : (L.map Slot.pt).idxOf p < K := by
  have := List.idxOf_lt_length_of_mem ((WinSupp.desc_mem h p).mpr hp)
  rwa [row_length h] at this

include h in
theorem getD_idx {p : ℕ} (hp : p < K) :
    (L.map Slot.pt).getD ((L.map Slot.pt).idxOf p) 0 = p := by
  have := List.idxOf_lt_length_of_mem ((WinSupp.desc_mem h p).mpr hp)
  rw [getD_lt this, List.getElem_idxOf]

include h in
/-- The positions of successive points. -/
theorem step_succ {i : ℕ} (hi : i + 1 < K) :
    off r (t ((L.map Slot.pt).getD i 0)) + step t (L.map Slot.pt) i =
      off r (t ((L.map Slot.pt).getD (i + 1) 0)) := by
  have h1 := row_sorted h (Nat.lt_add_one i) hi
  have h2 := off_base r (t ((L.map Slot.pt).getD i 0)) (t ((L.map Slot.pt).getD (i + 1) 0))
  rw [step, row_length h, Nat.mod_eq_of_lt hi]
  split_ifs at h2 <;> omega

include h in
/-- The interval after the last point. -/
theorem step_last (hK : 2 ≤ K) :
    off r (t ((L.map Slot.pt).getD (K - 1) 0)) + step t (L.map Slot.pt) (K - 1) =
      n + off r (t ((L.map Slot.pt).getD 0 0)) := by
  have h1 := row_sorted h (i := 0) (j := K - 1) (by omega) (by omega)
  have h2 := Fifteen.off_lt r (t ((L.map Slot.pt).getD (K - 1) 0))
  have h3 : (K - 1 + 1) % K = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have h4 := off_base r (t ((L.map Slot.pt).getD (K - 1) 0)) (t ((L.map Slot.pt).getD 0 0))
  rw [step, row_length h, h3]
  split_ifs at h4 <;> omega

include h in
/-- Elementary intervals have positive length. -/
theorem step_pos (hK : 2 ≤ K) {i : ℕ} (hi : i < K) : 0 < step t (L.map Slot.pt) i := by
  by_cases h1 : i + 1 < K
  · have := row_sorted h (Nat.lt_add_one i) h1
    have := step_succ h h1
    omega
  · obtain rfl : i = K - 1 := by omega
    have := step_last h hK
    have := Fifteen.off_lt r (t ((L.map Slot.pt).getD (K - 1) 0))
    omega

include h in
/-- The distance between two points is the sum of the lengths of the intervals between them. -/
theorem sum_step (hK : 2 ≤ K) {p q : ℕ} (hp : p < K) (hq : q < K) (hpq : p ≠ q) :
    ((arc (L.map Slot.pt).length ((L.map Slot.pt).idxOf p) ((L.map Slot.pt).idxOf q)).map
      (step t (L.map Slot.pt))).sum = off (t p) (t q) := by
  have key := sum_arc (P := fun i ↦ off r (t ((L.map Slot.pt).getD i 0)))
    (d := step t (L.map Slot.pt)) (fun i hi ↦ step_succ h hi) (step_last h hK)
    (idx_lt h hp) (idx_lt h hq)
  have h1 := getD_idx h hp
  have h2 := getD_idx h hq
  simp only [h1, h2] at key
  have h3 := Fifteen.off_lt r (t p)
  rw [row_length h, off_base r (t p) (t q)]
  rcases lt_trichotomy ((L.map Slot.pt).idxOf p) ((L.map Slot.pt).idxOf q) with hl | hl | hl
  · have h4 := row_sorted h hl (idx_lt h hq)
    rw [h1, h2] at h4
    simp only [hl, ↓reduceIte] at key
    split_ifs <;> omega
  · rw [hl, h2] at h1
    exact absurd h1.symm hpq
  · have h4 := row_sorted h hl (idx_lt h hp)
    rw [h1, h2] at h4
    simp only [hl.not_gt, ↓reduceIte] at key
    split_ifs <;> omega

include h in
/-- If two points stand next to each other, the interval after the first one is a unit. -/
theorem step_unit (hK : 2 ≤ K) {p q : ℕ} (hp : p < K) (hq : q < K) (h1 : off (t p) (t q) = 1) :
    step t (L.map Slot.pt) ((L.map Slot.pt).idxOf p) = 1 := by
  have hpq : p ≠ q := by
    rintro rfl
    rw [Fifteen.off_self] at h1
    omega
  have h2 := sum_step h hK hp hq hpq
  have h3 := step_pos h hK (idx_lt h hp)
  have h0 : (L.map Slot.pt).idxOf p < (L.map Slot.pt).length := by
    rw [row_length h]
    exact idx_lt h hp
  have h4 := List.le_sum_of_mem (List.mem_map_of_mem (f := step t (L.map Slot.pt))
    (start_mem_arc (q := (L.map Slot.pt).idxOf q) h0))
  omega

include h in
/-- The interval inside a domino. -/
theorem step_domino (hK : 2 ≤ K) {p q : ℕ} (hp : p < K) (hq : q < K)
    (h1 : off r (t q) = off r (t p) + 1) :
    step t (L.map Slot.pt) (min ((L.map Slot.pt).idxOf p) ((L.map Slot.pt).idxOf q)) = 1 := by
  have h2 : (L.map Slot.pt).idxOf p ≤ (L.map Slot.pt).idxOf q := by
    by_contra hcon
    have := row_sorted h (not_le.mp hcon) (idx_lt h hp)
    rw [getD_idx h hp, getD_idx h hq] at this
    omega
  rw [min_eq_left h2]
  refine step_unit h hK hp hq ?_
  rw [off_base r (t p) (t q)]
  split_ifs <;> omega

end Row

end RecLen
end PfaffianPermutation
end GraphPuzzles
