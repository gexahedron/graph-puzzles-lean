module

public import GraphPuzzles.PfaffianPermutation.RecStatements
public import GraphPuzzles.PfaffianPermutation.WinExtList

@[expose] public section

/-!
# Merges of lists

A list is a merge of the members with a property and of the others, and the orders of the two
triples are parts of the order of six labels.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecTriple

open WinSpec

theorem merges_nil (a : List ℕ) : merges a [] = [a] := by
  cases a <;> simp [merges]

theorem nil_merges (b : List ℕ) : merges [] b = [b] := by simp [merges]

theorem cons_left {x : ℕ} {l a b : List ℕ} (h : l ∈ merges a b) : x :: l ∈ merges (x :: a) b := by
  cases b with
  | nil =>
    rw [merges_nil, List.mem_singleton] at h ⊢
    rw [h]
  | cons y b =>
    rw [merges, List.mem_append]
    exact Or.inl (List.mem_map_of_mem h)

theorem cons_right {y : ℕ} {l a b : List ℕ} (h : l ∈ merges a b) : y :: l ∈ merges a (y :: b) := by
  cases a with
  | nil =>
    rw [nil_merges, List.mem_singleton] at h ⊢
    rw [h]
  | cons x a =>
    rw [merges, List.mem_append]
    exact Or.inr (List.mem_map_of_mem h)

/-- A list is a merge of the members with a property and of the others. -/
theorem mergesStatement : Rec.MergesStatement := by
  intro l p
  induction l with
  | nil => simp [merges]
  | cons x l ih =>
    cases hx : p x with
    | true =>
      simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact cons_left ih
    | false =>
      simp only [List.filter_cons, hx, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact cons_right ih

theorem pick_left (l : List ℕ) :
    (l.filter [0, 1, 2].contains).map [0, 1, 2].idxOf = l.filter (· < 3) :=
  WinExt.pick_range 3 l

theorem pick_right {l : List ℕ} (hl : ∀ x ∈ l, x < 6) :
    ((l.filter [3, 4, 5].contains).map [3, 4, 5].idxOf).map (· + 3) =
      l.filter fun x ↦ !decide (x < 3) := by
  have h1 : l.filter [3, 4, 5].contains = l.filter fun x ↦ !decide (x < 3) := by
    refine List.filter_congr fun x hx ↦ ?_
    have := hl x hx
    interval_cases x <;> decide
  rw [h1, List.map_map]
  conv_rhs => rw [← List.map_id (l.filter _)]
  refine List.map_congr_left fun x hx ↦ ?_
  have h2 := List.mem_filter.mp hx
  have h3 := hl x h2.1
  have h4 : ¬ x < 3 := by simpa using h2.2
  interval_cases x <;> first | omega | decide

/-- A list of six members is put together from its two halves. -/
theorem halves {α : Type} (d : α) {l : List α} (hl : l.length = 6) :
    [0, 1, 2].map (fun x ↦ l.getD x d) ++ [3, 4, 5].map (fun x ↦ l.getD x d) = l := by
  match l, hl with
  | [_, _, _, _, _, _], _ => rfl

end RecTriple
end PfaffianPermutation
end GraphPuzzles
