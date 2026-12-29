module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Gluing current systems: one row

A row `A₁ ++ S ++ A₂` and the row `A₁ ++ M ++ A₂` in which the segment `S` is replaced by `M`
(one label for a contraction, no label for a deletion). Currents on the second row and on `S`
that agree at the two ends of the segment glue to currents on the first row.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Glue

variable {ι : Type} [DecidableEq ι]

/-- The glued currents. -/
def glued (p l s : ℕ) (x z : ℕ → ZMod 5) (j : ℕ) : ZMod 5 :=
  if j < p then x j else if j ≤ p + l then z (j - p) else x (j - l + s)

/-- What the glued currents satisfy on one row `l`, where `lU` is the row with the segment `S`
replaced. -/
structure RowGlued (l lU S : List ι) (x z x' : ℕ → ZMod 5) : Prop where
  zero : x' 0 = x 0
  last : x' l.length = x lU.length
  ne : ∀ j, j ≤ l.length → x' j ≠ 0
  out : ∀ i ∈ l, i ∉ S → i ∈ lU ∧
    x' (l.idxOf i) = x (lU.idxOf i) ∧ x' (l.idxOf i + 1) = x (lU.idxOf i + 1)
  inn : ∀ i ∈ S, x' (l.idxOf i) = z (S.idxOf i) ∧ x' (l.idxOf i + 1) = z (S.idxOf i + 1)

theorem rowGlued {A₁ S A₂ M : List ι} {x z : ℕ → ZMod 5}
    (hn : (A₁ ++ (S ++ A₂)).Nodup) (hU : (A₁ ++ (M ++ A₂)).Nodup)
    (h0 : z 0 = x A₁.length) (h1 : z S.length = x (A₁.length + M.length))
    (hx : ∀ j, j ≤ (A₁ ++ (M ++ A₂)).length → x j ≠ 0) (hz : ∀ j, j ≤ S.length → z j ≠ 0) :
    RowGlued (A₁ ++ (S ++ A₂)) (A₁ ++ (M ++ A₂)) S x z
      (glued A₁.length S.length M.length x z) := by
  have low : ∀ j, j ≤ A₁.length → glued A₁.length S.length M.length x z j = x j := by
    intro j hj
    unfold glued
    split_ifs with h h'
    · rfl
    · have : j = A₁.length := by omega
      subst this
      simpa using h0
    · omega
  have mid : ∀ j, j ≤ S.length →
      glued A₁.length S.length M.length x z (A₁.length + j) = z j := by
    intro j hj
    unfold glued
    split_ifs with h h'
    · omega
    · congr 1; omega
    · omega
  have high : ∀ j, glued A₁.length S.length M.length x z (A₁.length + (S.length + j)) =
      x (A₁.length + (M.length + j)) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using (mid S.length le_rfl).trans h1
    · unfold glued
      split_ifs with h h'
      · omega
      · omega
      · congr 1; omega
  simp only [List.length_append] at hx
  refine ⟨low 0 (Nat.zero_le _), ?_, ?_, ?_, ?_⟩
  · simpa only [List.length_append] using high A₂.length
  · intro j hj
    simp only [List.length_append] at hj
    rcases le_total j A₁.length with h | h
    · rw [low j h]; exact hx j (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rcases le_total k S.length with h' | h'
      · rw [mid k h']; exact hz k h'
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le h'
        rw [high k']; exact hx _ (by omega)
  · intro i hi hS
    by_cases h1 : i ∈ A₁
    · have hlt := List.idxOf_lt_length_iff.mpr h1
      rw [List.idxOf_append_of_mem h1, List.idxOf_append_of_mem h1]
      exact ⟨List.mem_append_left _ h1, low _ hlt.le, low _ hlt⟩
    · have h2 : i ∈ A₂ := by
        simp only [List.mem_append] at hi; tauto
      have hM : i ∉ M := fun h ↦
        (List.disjoint_of_nodup_append (List.nodup_append.mp hU).2.1) h h2
      rw [List.idxOf_append_of_notMem h1, List.idxOf_append_of_notMem h1,
        List.idxOf_append_of_notMem hS, List.idxOf_append_of_notMem hM]
      refine ⟨by simp [h2], high _, ?_⟩
      simpa only [Nat.add_assoc] using high (A₂.idxOf i + 1)
  · intro i hi
    have h1 : i ∉ A₁ := fun h ↦
      (List.disjoint_of_nodup_append hn) h (List.mem_append_left _ hi)
    have hlt := List.idxOf_lt_length_iff.mpr hi
    rw [List.idxOf_append_of_notMem h1, List.idxOf_append_of_mem hi]
    refine ⟨mid _ hlt.le, ?_⟩
    simpa only [Nat.add_assoc] using mid (S.idxOf i + 1) hlt

/-- A row with a segment that carries the labels of `J`. -/
theorem row_split {l : List ι} {J : Finset ι} {p : ℕ} (hp : p + J.card ≤ l.length)
    (hJ : ((l.drop p).take J.card).toFinset = J) :
    ∃ A₁ S A₂ : List ι, l = A₁ ++ (S ++ A₂) ∧ A₁.length = p ∧ S.length = J.card ∧
      ∀ i, i ∈ S ↔ i ∈ J := by
  refine ⟨l.take p, (l.drop p).take J.card, (l.drop p).drop J.card, ?_, ?_, ?_, ?_⟩
  · rw [List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [List.length_take, List.length_drop]; omega
  · intro i
    rw [← List.mem_toFinset, hJ]

section Filter

variable {A₁ S A₂ : List ι} {J : Finset ι}

theorem filter_block (hn : (A₁ ++ (S ++ A₂)).Nodup) (hS : ∀ i, i ∈ S ↔ i ∈ J) :
    (A₁ ++ (S ++ A₂)).filter (· ∈ J) = S := by
  have d1 := List.disjoint_of_nodup_append hn
  have d2 := List.disjoint_of_nodup_append (List.nodup_append.mp hn).2.1
  have e1 : A₁.filter (· ∈ J) = [] := List.filter_eq_nil_iff.mpr fun a ha h ↦
    d1 ha (List.mem_append_left _ ((hS a).mpr (by simpa using h)))
  have e2 : A₂.filter (· ∈ J) = [] := List.filter_eq_nil_iff.mpr fun a ha h ↦
    d2 ((hS a).mpr (by simpa using h)) ha
  have e3 : S.filter (· ∈ J) = S := List.filter_eq_self.mpr fun a ha ↦ by
    simpa using (hS a).mp ha
  rw [List.filter_append, List.filter_append, e1, e2, e3]
  simp

/-- The labels of a set `K` that contains all labels outside `J`. -/
theorem filter_outside {K : Finset ι} (hn : (A₁ ++ (S ++ A₂)).Nodup) (hS : ∀ i, i ∈ S ↔ i ∈ J)
    (hK : ∀ i ∈ A₁ ++ (S ++ A₂), i ∉ J → i ∈ K) :
    (A₁ ++ (S ++ A₂)).filter (· ∈ K) = A₁ ++ (S.filter (· ∈ K) ++ A₂) := by
  have d1 := List.disjoint_of_nodup_append hn
  have d2 := List.disjoint_of_nodup_append (List.nodup_append.mp hn).2.1
  have e1 : A₁.filter (· ∈ K) = A₁ := List.filter_eq_self.mpr fun a ha ↦ by
    simpa using hK a (by simp [ha]) fun h ↦ d1 ha (List.mem_append_left _ ((hS a).mpr h))
  have e2 : A₂.filter (· ∈ K) = A₂ := List.filter_eq_self.mpr fun a ha ↦ by
    simpa using hK a (by simp [ha]) fun h ↦ d2 ((hS a).mpr h) ha
  rw [List.filter_append, List.filter_append, e1, e2]

/-- A list without repetitions, filtered by the property of being the member `r`. -/
theorem filter_single {K : Finset ι} {r : ι} (hn : S.Nodup) (hr : r ∈ S)
    (hK : ∀ i ∈ S, i ∈ K ↔ i = r) : S.filter (· ∈ K) = [r] := by
  have : S.filter (· ∈ K) = S.filter (· = r) :=
    List.filter_congr fun a ha ↦ by simpa using hK a ha
  rw [this, List.filter_eq, List.count_eq_one_of_mem hn hr]
  rfl

theorem filter_none {K : Finset ι} (hK : ∀ i ∈ S, i ∉ K) : S.filter (· ∈ K) = [] :=
  List.filter_eq_nil_iff.mpr fun a ha h ↦ hK a ha (by simpa using h)

end Filter

end Glue
end SignedPermutationSnarks
end GraphPuzzles
