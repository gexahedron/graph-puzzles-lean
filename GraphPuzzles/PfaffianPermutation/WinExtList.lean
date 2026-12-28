module

public import GraphPuzzles.PfaffianPermutation.WinStatements

@[expose] public section

/-!
# Completeness of the extension of windows: lists

Facts on the list functions `inserts`, `insertAt`, `gapSorted`, `adjacent` of `WinSpecBase.lean`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinExt

open WinSpec

/-- Restricting an order to the first `L` labels renames nothing. -/
theorem pick_range (L : ℕ) (l : List ℕ) :
    (l.filter (List.range L).contains).map (List.range L).idxOf = l.filter (· < L) := by
  have h1 : l.filter (List.range L).contains = l.filter (· < L) := by
    apply List.filter_congr
    intro x _
    rw [Bool.eq_iff_iff]
    simp
  rw [h1]
  conv_rhs => rw [← List.map_id (l.filter (· < L))]
  apply List.map_congr_left
  intro x hx
  have hx' : x < L := by simpa using (List.mem_filter.mp hx).2
  have h2 := List.nodup_range (n := L)
  have h3 := h2.idxOf_getElem x (by simpa using hx')
  simpa using h3

theorem filter_eq_self {x : ℕ} {l : List ℕ} (h : ∀ z ∈ l, z < x) : l.filter (· < x) = l :=
  List.filter_eq_self.mpr fun z hz ↦ by simpa using h z hz

/-- A list in which only `x` is not below `x` arises by inserting `x`. -/
theorem mem_inserts {x : ℕ} : ∀ {l : List ℕ}, l.Nodup → (∀ z ∈ l, z ≤ x) → x ∈ l →
    l ∈ inserts x (l.filter (· < x))
  | [], _, _, h => by simp at h
  | y :: l, hn, hle, hx => by
    rw [List.nodup_cons] at hn
    by_cases hy : y = x
    · subst hy
      have h1 : l.filter (· < y) = l := filter_eq_self fun z hz ↦
        lt_of_le_of_ne (hle z (List.mem_cons_of_mem _ hz)) fun h ↦ hn.1 (h ▸ hz)
      have h2 : (y :: l).filter (· < y) = l := by simp [h1]
      rw [h2]
      cases l <;> simp [inserts]
    · have h1 : y < x := lt_of_le_of_ne (hle y List.mem_cons_self) hy
      have h2 : (y :: l).filter (· < x) = y :: l.filter (· < x) := by simp [h1]
      have h3 : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
      rw [h2, inserts]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem
        (mem_inserts hn.2 (fun z hz ↦ hle z (List.mem_cons_of_mem _ hz)) h3))

theorem insertAt_append {x y : ℕ} {b : Bool} : ∀ {p : List ℕ} (t : List ℕ), y ∉ p →
    insertAt x y b (p ++ y :: t) = p ++ (if b then y :: x :: t else x :: y :: t)
  | [], t, _ => by simp [insertAt]
  | z :: p, t, h => by
    rw [List.mem_cons, not_or] at h
    have h1 : (z == y) = false := by simpa using Ne.symm h.1
    simp only [List.cons_append, insertAt, h1, Bool.false_eq_true, ↓reduceIte]
    rw [insertAt_append t h.2]

/-- If `x` stands next to `y < x`, it is put back by `insertAt`. -/
theorem insertAt_filter {x y : ℕ} {b : Bool} {l p t : List ℕ} (hn : l.Nodup)
    (hle : ∀ z ∈ l, z ≤ x) (hy : y < x)
    (hl : l = p ++ (if b then y :: x :: t else x :: y :: t)) :
    insertAt x y b (l.filter (· < x)) = l := by
  have hp : ∀ z ∈ p, z < x ∧ z ≠ y := by
    intro z hz
    subst hl
    have h1 := (List.nodup_append.mp hn).2.2 z hz
    have h2 : z ≠ x := h1 x (by cases b <;> simp)
    exact ⟨lt_of_le_of_ne (hle z (by simp [hz])) h2, h1 y (by cases b <;> simp)⟩
  have ht : ∀ z ∈ t, z < x := by
    intro z hz
    subst hl
    have h2 : z ≠ x := by
      rintro rfl
      have h1 := (List.nodup_append.mp hn).2.1
      cases b <;> simp [hz] at h1
    exact lt_of_le_of_ne (hle z (by cases b <;> simp [hz])) h2
  have hf : l.filter (· < x) = p ++ y :: t := by
    rw [hl, List.filter_append, filter_eq_self fun z hz ↦ (hp z hz).1]
    cases b <;> simp [hy, List.filter_eq_self] <;> exact ht
  rw [hf, insertAt_append t fun h ↦ (hp y h).2 rfl, hl]

theorem gapSorted_of {codes : List ℕ} : ∀ {l : List ℕ},
    l.Pairwise (fun x y ↦ codes.getD x 0 / 2 ≤ codes.getD y 0 / 2) → gapSorted codes l = true
  | [], _ => by simp [gapSorted]
  | [_], _ => by simp [gapSorted]
  | x :: y :: l, h => by
    rw [List.pairwise_cons] at h
    rw [gapSorted, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1 y List.mem_cons_self, gapSorted_of h.2⟩

/-- In a list sorted by a key, members with consecutive keys are neighbours. -/
theorem neighbours {key : ℕ → ℕ} {l : List ℕ} (hs : l.Pairwise fun i j ↦ key i < key j)
    {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : key b = key a + 1) :
    ∃ p t, l = p ++ a :: b :: t := by
  obtain ⟨p, t, rfl⟩ := List.append_of_mem ha
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hs
  have hbt : b ∈ t := by
    rcases List.mem_append.mp hb with h | h
    · have := h3 b h a List.mem_cons_self
      omega
    · rcases List.mem_cons.mp h with h | h
      · subst h
        omega
      · exact h
  cases t with
  | nil => simp at hbt
  | cons c t =>
    rcases List.mem_cons.mp hbt with h | h
    · exact ⟨p, t, by rw [h]⟩
    · have h4 := (List.pairwise_cons.mp h2).1 b h
      have h5 := h1 c List.mem_cons_self
      omega

theorem idxOf_succ {l p t : List ℕ} {a b : ℕ} (hn : l.Nodup) (hl : l = p ++ a :: b :: t) :
    l.idxOf a + 1 = l.idxOf b := by
  subst hl
  have h1 := hn.idxOf_getElem p.length (by simp)
  have h2 := hn.idxOf_getElem (p.length + 1) (by simp)
  have e1 : (p ++ a :: b :: t)[p.length]'(by simp) = a := by simp
  have e2 : (p ++ a :: b :: t)[p.length + 1]'(by simp) = b := by simp [List.getElem_append_right]
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]

/-- The first `k` members of a list of `k + 1` members, and the last one. -/
theorem map_range_getD {α : Type} {k : ℕ} {l : List α} (d : α) (hl : l.length = k + 1) :
    (List.range k).map (fun x ↦ l.getD x d) ++ [l.getD k d] = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    rcases Nat.lt_or_ge i k with h | h
    · rw [List.getElem_append_left (by simpa using h)]
      simp [List.getD_eq_getElem?_getD, h2]
    · obtain rfl : i = k := by omega
      simp [List.getD_eq_getElem?_getD, h2]

end WinExt
end PfaffianPermutation
end GraphPuzzles
