module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Counting in test graphs: sums along paths

`pathSum g l` is the sum of `g` over the pairs of consecutive entries of `l`, and `endSum h l` the
sum of `h` over the first and the last entry.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Cnt

open TestGraph

variable {ι : Type}

/-- The sum of `g` over the pairs of consecutive entries. -/
def pathSum (g : ι → ι → ℕ) : List ι → ℕ
  | i :: j :: l => g i j + pathSum g (j :: l)
  | _ => 0

/-- The sum of `h` over the first and the last entry. -/
def endSum (h : ι → ℕ) (l : List ι) : ℕ := l.head?.elim 0 h + l.getLast?.elim 0 h

theorem consec_mem {l : List ι} {a b : ι} (h : Consec l a b) : a ∈ l ∧ b ∈ l := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

theorem consec_short {i a b : ι} : ¬ Consec [i] a b := by
  rintro ⟨j, -, h⟩
  simp at h

theorem consec_nil {a b : ι} : ¬ Consec [] a b := by
  rintro ⟨j, -, h⟩
  simp at h

theorem consec_cons {i j : ι} {l : List ι} {a b : ι} :
    Consec (i :: j :: l) a b ↔ (a = i ∧ b = j) ∨ Consec (j :: l) a b := by
  constructor
  · rintro ⟨k, h1, h2⟩
    cases k with
    | zero =>
      left
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ,
        zero_add] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    | succ k =>
      right
      exact ⟨k, by simpa using h1, by simpa using h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨k, h1, h2⟩)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨k + 1, by simpa using h1, by simpa using h2⟩

open Classical in
/-- The sum over all pairs that are consecutive in `l`. -/
theorem sum_consec (g : ι → ι → ℕ) (s : Finset ι) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ s) →
      ∑ a ∈ s, ∑ b ∈ s, (if Consec l a b then g a b else 0) = pathSum g l
  | [], _, _ => by simp [consec_nil, pathSum]
  | [i], _, _ => by simp [consec_short, pathSum]
  | i :: j :: l, hn, hs => by
    have ih := sum_consec g s (j :: l) (List.nodup_cons.1 hn).2
      fun a ha ↦ hs a (List.mem_cons_of_mem _ ha)
    have hi : i ∈ s := hs i (by simp)
    have hj : j ∈ s := hs j (by simp)
    have key : ∀ a b, (if Consec (i :: j :: l) a b then g a b else 0) =
        (if a = i then if b = j then g a b else 0 else 0) +
          if Consec (j :: l) a b then g a b else 0 := by
      intro a b
      have hd : a = i → ¬ Consec (j :: l) a b := by
        rintro rfl h
        exact (List.nodup_cons.1 hn).1 (consec_mem h).1
      rw [consec_cons]
      by_cases ha : a = i
      · have := hd ha
        by_cases hb : b = j <;> simp [ha, hb]
        simp_all
      · simp [ha]
    simp only [key, Finset.sum_add_distrib, ih, pathSum]
    congr 1
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hj h
    · intro a _ ha; simp [ha]
    · intro h; exact absurd hi h

/-- On a path, the edges and the ends give every vertex the weight `2`. -/
theorem pathSum_add (χ : ι → ℕ) : ∀ l : List ι,
    pathSum (fun a b ↦ χ a + χ b) l + endSum χ l = 2 * (l.map χ).sum
  | [] => by simp [pathSum, endSum]
  | [i] => by simp [pathSum, endSum]; omega
  | i :: j :: l => by
    have ih := pathSum_add χ (j :: l)
    simp only [pathSum, endSum, List.head?_cons, Option.elim_some, List.getLast?_cons_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

/-! ### Runs -/

/-- The number of positions where `p` begins to hold after it did not. -/
def rises (p : ι → Prop) [DecidablePred p] : List ι → ℕ
  | i :: j :: l => (if ¬ p i ∧ p j then 1 else 0) + rises p (j :: l)
  | _ => 0

/-- The number of changes of `p` along `l`. -/
theorem changes_eq (p : ι → Prop) [DecidablePred p] : ∀ (i : ι) (l : List ι),
    pathSum (fun a b ↦ if p a ↔ p b then 0 else 1) (i :: l) +
        endSum (fun a ↦ if p a then 1 else 0) (i :: l) =
      2 * ((if p i then 1 else 0) + rises p (i :: l))
  | i, [] => by by_cases hi : p i <;> simp [pathSum, endSum, rises, hi]
  | i, j :: l => by
    have ih := changes_eq p j l
    simp only [pathSum, endSum, rises, List.head?_cons, Option.elim_some,
      List.getLast?_cons_cons] at ih ⊢
    by_cases hi : p i <;> by_cases hj : p j <;> simp only [hi, hj, not_true_eq_false,
      not_false_eq_true, and_true, and_false, iff_true, iff_false,
      ↓reduceIte] at ih ⊢ <;> omega

open Classical in
theorem rises_eq (p : ι → Prop) [DecidablePred p] : ∀ (i : ι) (l : List ι),
    ∑ j ∈ Finset.range l.length, (if (∃ a ∈ (i :: l)[j + 1]?, p a) ∧ ∃ a ∈ (i :: l)[j]?, ¬ p a
      then 1 else 0) = rises p (i :: l)
  | i, [] => by simp [rises]
  | i, j :: l => by
    have ih := rises_eq p j l
    rw [List.length_cons, Finset.sum_range_succ', rises, add_comm, ← ih]
    congr 1
    simp [and_comm]

/-- The number of run starts, with the condition `c` for a start at the first position. -/
theorem starts_eq (p : ι → Prop) [DecidablePred p] (c : Prop) [Decidable c] (i : ι) (l : List ι) :
    ((Finset.range (i :: l).length).filter fun j ↦ (∃ a ∈ (i :: l)[j]?, p a) ∧
      ((j = 0 ∧ c) ∨ (j ≠ 0 ∧ ∃ a ∈ (i :: l)[j - 1]?, ¬ p a))).card =
      (if p i ∧ c then 1 else 0) + rises p (i :: l) := by
  rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', ← rises_eq, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

variable [DecidableEq ι]

theorem numRuns_eq (mk : ι → TV ι) (l : List ι) (K : Finset (TV ι)) :
    pathSum (fun a b ↦ if mk a ∈ K ↔ mk b ∈ K then 0 else 1) l +
      endSum (fun a ↦ if mk a ∈ K then 1 else 0) l = 2 * numRuns mk l K := by
  cases l with
  | nil => simp [pathSum, endSum, numRuns]
  | cons i l =>
    rw [changes_eq (fun a ↦ mk a ∈ K) i l]
    have h := starts_eq (fun a ↦ mk a ∈ K) True i l
    simp only [and_true] at h
    rw [← h, numRuns]
    congr 2
    refine Finset.filter_congr fun j _ ↦ ?_
    tauto

set_option linter.unusedSimpArgs false in
theorem numRunsA_eq (Θ : TestGraph ι) (hA : Θ.A ≠ []) (K : Finset (TV ι)) :
    pathSum (fun a b ↦ if TV.u a ∈ K ↔ TV.u b ∈ K then 0 else 1) Θ.A +
      endSum (fun a ↦ if TV.z ∈ K ↔ TV.u a ∈ K then 0 else 1) Θ.A = 2 * Θ.numRunsA K := by
  obtain ⟨i, l, hl⟩ := List.exists_cons_of_ne_nil hA
  have h1 := changes_eq (fun a ↦ TV.u a ∈ K) i l
  have h2 := starts_eq (fun a ↦ TV.u a ∈ K) (TV.z ∉ K) i l
  obtain ⟨m, hm⟩ : ∃ m, (i :: l).getLast? = some m := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  rw [numRunsA, hl, h2, hm]
  simp only [endSum, hm, List.head?_cons, Option.elim_some, Option.mem_some_iff,
    exists_eq_left'] at h1 ⊢
  by_cases hz : TV.z ∈ K <;> by_cases hi : TV.u i ∈ K <;> by_cases hj : TV.u m ∈ K <;>
    simp only [hz, hi, hj, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and,
      false_and, iff_true, iff_false, true_iff, false_iff, ↓reduceIte] at h1 ⊢ <;> omega

end S9Cnt
end SignedPermutationSnarks
end GraphPuzzles
