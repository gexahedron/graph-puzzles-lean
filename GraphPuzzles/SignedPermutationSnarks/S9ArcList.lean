module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 9: lists read cyclically, numbers of equal neighbours, parities
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Arc

variable {ι : Type} [DecidableEq ι]

/-! ## The labels after `r` -/

theorem cons_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hk : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr h
  have h2 : l.rotate (l.idxOf r) = r :: (l.drop (l.idxOf r + 1) ++ l.take (l.idxOf r)) := by
    rw [List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk]
    simp
  rw [labelsAfter, h2, List.tail_cons]

theorem cons_labelsAfter_perm {l : List ι} {r : ι} (h : r ∈ l) :
    (r :: labelsAfter l r).Perm l := by
  rw [cons_labelsAfter h]; exact List.rotate_perm _ _

theorem nodup_cons_labelsAfter {l : List ι} (hl : l.Nodup) {r : ι} (h : r ∈ l) :
    (r :: labelsAfter l r).Nodup :=
  (cons_labelsAfter_perm h).nodup_iff.mpr hl

theorem length_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) :
    (labelsAfter l r).length + 1 = l.length := by
  simpa using (cons_labelsAfter_perm h).length_eq

theorem getElem?_cons_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) {j : ℕ} (hj : j < l.length) :
    (r :: labelsAfter l r)[j]? = l[(j + l.idxOf r) % l.length]? := by
  rw [cons_labelsAfter h, List.getElem?_rotate hj]

/-- The first label after `r` is the next label. -/
theorem labelsAfter_eq_cons {l : List ι} {r : ι} (h : r ∈ l) (h2 : 2 ≤ l.length) :
    labelsAfter l r = cycNext l r :: (labelsAfter l r).tail := by
  have h1 := getElem?_cons_labelsAfter h (j := 1) (by omega)
  have hlen := length_labelsAfter h
  rw [cycNext, List.getD_eq_getElem?_getD, Nat.add_comm (l.idxOf r) 1, ← h1]
  cases hL : labelsAfter l r with
  | nil => simp [hL] at hlen; omega
  | cons a L => simp

/-- A label next to `r` in the cyclic order. -/
theorem cycAdj_of_head {l : List ι} (hl : l.Nodup) {r y : ι} (h : r ∈ l) {S : List ι}
    (hL : labelsAfter l r = y :: S) : Strip.CycAdj l r y := by
  have hlen := length_labelsAfter h
  have hnd := nodup_cons_labelsAfter hl h
  have hp := cons_labelsAfter_perm h
  rw [hL] at hlen hnd hp
  simp only [List.length_cons] at hlen
  have h1 := getElem?_cons_labelsAfter h (j := 1) (by omega)
  rw [hL] at h1
  have h1 : l[(1 + l.idxOf r) % l.length]? = some y := by rw [← h1]; rfl
  refine ⟨h, hp.mem_iff.mp (by simp), ?_, Or.inl ?_⟩
  · rintro rfl; simp at hnd
  · rw [Nat.add_comm]; exact (idxOf_eq_of_getElem? hl h1).symm

theorem cycAdj_of_last {l : List ι} (hl : l.Nodup) {r y : ι} (h : r ∈ l) {P : List ι}
    (hL : labelsAfter l r = P ++ [y]) : Strip.CycAdj l r y := by
  have hlen := length_labelsAfter h
  have hnd := nodup_cons_labelsAfter hl h
  have hp := cons_labelsAfter_perm h
  rw [hL] at hlen hnd hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have h1 := getElem?_cons_labelsAfter h (j := P.length + 1) (by omega)
  rw [hL] at h1
  have h1 : l[(P.length + 1 + l.idxOf r) % l.length]? = some y := by rw [← h1]; simp
  have hk : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr h
  refine ⟨h, hp.mem_iff.mp (by simp), ?_, Or.inr ?_⟩
  · rintro rfl; simp at hnd
  · rw [idxOf_eq_of_getElem? hl h1, Nat.mod_add_mod,
      show P.length + 1 + l.idxOf r + 1 = l.idxOf r + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]

omit [DecidableEq ι] in
theorem mem_dirRow {d : Bool} {l : List ι} {i : ι} : i ∈ dirRow d l ↔ i ∈ l := by
  cases d <;> simp [dirRow]

omit [DecidableEq ι] in
theorem dirRow_perm (d : Bool) (l : List ι) : (dirRow d l).Perm l := by
  cases d
  · simp [dirRow]
  · simp [dirRow]

/-! ## Numbers of consecutive equal bits -/

omit [DecidableEq ι] in
theorem eqCount_glue (R : ι → Bool) (y : ι) (S : List ι) :
    ∀ P : List ι, eqCount R (P ++ y :: S) = eqCount R (P ++ [y]) + eqCount R (y :: S)
  | [] => by simp [eqCount]
  | [a] => by simp [eqCount]
  | a :: b :: P => by
    have := eqCount_glue R y S (b :: P)
    simp only [List.cons_append, eqCount] at this ⊢
    omega

omit [DecidableEq ι] in
theorem eqCount_reverse (R : ι → Bool) : ∀ l : List ι, eqCount R l.reverse = eqCount R l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := eqCount_reverse R (b :: l)
    rw [List.reverse_cons] at this
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      eqCount_glue, this]
    simp only [eqCount, eq_comm (a := R b)]
    omega

omit [DecidableEq ι] in
/-- An edge has equal bits unless they differ; the number of the latter edges on a path is
congruent to the sum of the bits at its ends. -/
theorem eqCount_mod (R : ι → Bool) (y : ι) : ∀ (l : List ι) (x : ι),
    eqCount R (x :: l ++ [y]) % 2 = (l.length + 1 + (R x).toNat + (R y).toNat) % 2
  | [], x => by cases hx : R x <;> cases hy : R y <;> simp [eqCount, hx, hy]
  | a :: l, x => by
    have := eqCount_mod R y l a
    simp only [List.cons_append, eqCount, List.length_cons] at this ⊢
    cases hx : R x <;> cases ha : R a <;> simp [ha] at this ⊢ <;> omega

/-! ## Parities of sums of bits -/

theorem card_odd_mod (s : Finset ι) (g : ι → ℕ) :
    (s.filter fun i ↦ decide (Odd (g i)) = true).card % 2 = (∑ i ∈ s, g i) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.sum_insert ha]
    by_cases h : Odd (g a)
    · have := Nat.odd_iff.mp h
      simp only [h, decide_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha])]
      simp only [decide_eq_true_eq] at ih ⊢
      omega
    · have := Nat.not_odd_iff.mp h
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

omit [DecidableEq ι] in
theorem sum_toNat (s : Finset ι) (R : ι → Bool) :
    ∑ i ∈ s, (R i).toNat = (s.filter fun i ↦ R i = true).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by cases R i <;> simp

/-- The sum of the ranks `1, …, m` of the labels of a row. -/
theorem sum_ranks {l : List ι} (hl : l.Nodup) :
    2 * ∑ i ∈ l.toFinset, (l.idxOf i + 1) = l.length * (l.length + 1) := by
  have h : ∑ i ∈ l.toFinset, (l.idxOf i + 1) = ∑ j ∈ Finset.range l.length, (j + 1) := by
    refine Finset.sum_bij (fun i _ ↦ l.idxOf i) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hi))
    · intro i hi j hj h
      exact idxOf_injOn l (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) h
    · intro j hj
      have hj := Finset.mem_range.mp hj
      exact ⟨l[j], by simp, hl.idxOf_getElem j hj⟩
    · intros; rfl
  rw [h]
  generalize l.length = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

end S9Arc
end SignedPermutationSnarks
end GraphPuzzles
