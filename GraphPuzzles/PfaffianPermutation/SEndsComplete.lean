module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.PfaffianPermutation.Main

@[expose] public section

/-!
# Complete states

In a complete state of a search of Section 4 of *Graph Puzzles IV.8* all gaps are empty, so the
entry number `j` of a row is the label with the position `j`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SEnds

open BergeFulkersonPermutation Search

variable {n : ℕ}

theorem cls_zero {m : ℕ} (h : cls m = 0) : m = 0 := by
  unfold cls at h; split_ifs at h <;> omega

/-- The positions of the labels of a row without open gaps are consecutive. -/
theorem fits_zero {f : ℕ → ℕ} (hf : ∀ i, f i < n) : ∀ (x : Gap) (l : List Gap),
    RowFits n f (x :: l) → (∀ u ∈ x :: l, u.w = 0) →
    f x.lab + (l.length + 1) = n ∧
      ∀ j (hj : j < (x :: l).length), f ((x :: l)[j].lab) = f x.lab + j
  | x, [], h, hw => by
    have h1 : x.w = cls (n - f x.lab - 1) := h
    have h2 := cls_zero (h1.symm.trans (hw x (by simp)))
    have h3 := hf x.lab
    refine ⟨by simp only [List.length_nil]; omega, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    rfl
  | x, y :: l, h, hw => by
    obtain ⟨h0, h1, h2⟩ := h
    have h3 := cls_zero (h1.symm.trans (hw x (by simp)))
    obtain ⟨i1, i2⟩ := fits_zero hf y l h2 fun u hu ↦ hw u (List.mem_cons_of_mem _ hu)
    refine ⟨by simp only [List.length_cons]; omega, fun j hj ↦ ?_⟩
    cases j with
    | zero => rfl
    | succ j =>
      have := i2 j (by simpa using hj)
      simp only [List.getElem_cons_succ]
      omega

/-- A row without open gaps. -/
theorem core_zero {f : Fin n → ℕ} {p : ℕ → Fin n} {k : ℕ} {l : List Gap} (hf : ∀ x, f x < n)
    (h0 : f (p 0) = 0) (h : RowCore f p k l) (hw : ∀ u ∈ l, u.w = 0) :
    l.length = n ∧ ∀ j (hj : j < l.length), f (p l[j].lab) = j := by
  obtain ⟨h1, -, h3⟩ := h
  cases l with
  | nil => simp at h1
  | cons x l =>
    have hx : x.lab = 0 := by simpa using h1
    obtain ⟨i1, i2⟩ := fits_zero (f := fun i ↦ f (p i)) (fun i ↦ hf _) x l h3 hw
    simp only [hx, h0, Nat.zero_add] at i1 i2
    exact ⟨i1, i2⟩

theorem completeStatement' : CompleteStatement := by
  intro n π p γ s h hc
  obtain ⟨ca, cb⟩ : (∀ u ∈ s.a, u.w = 0) ∧ ∀ u ∈ s.b, u.w = 0 := by
    simpa [complete] using hc
  obtain ⟨la, ha⟩ := core_zero (f := posA π p) (fun _ ↦ Fifteen.off_lt _ _) (Fifteen.off_self _)
    h.coreA ca
  obtain ⟨-, hb⟩ := core_zero (f := posB π p) (fun _ ↦ Fifteen.off_lt _ _) (Fifteen.off_self _)
    h.coreB cb
  refine ⟨by simp [stateVec, la], fun x ↦ ?_⟩
  have hj : off (p 0) x < s.a.length := by rw [la]; exact Fifteen.off_lt _ _
  have hx : p (s.a[off (p 0) x].lab) = x := Fifteen.off_inj (p 0) (ha _ hj)
  have hm : s.a[off (p 0) x].lab ∈ s.b.map Gap.lab :=
    h.coreB.2.1.mem_iff.2 (h.coreA.2.1.mem_iff.1 (List.mem_map_of_mem (List.getElem_mem hj)))
  have hi := List.idxOf_lt_length_of_mem hm
  have hg := List.getElem_idxOf hi
  have hk := hb _ (by simpa using hi)
  rw [List.getElem_map] at hg
  rw [hg, hx] at hk
  have e : (stateVec s).getD (off (p 0) x) 0 =
      (s.b.map Gap.lab).idxOf s.a[off (p 0) x].lab := by
    simp [stateVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [e, ← hk]
  rfl

end SEnds
end PfaffianPermutation
end GraphPuzzles
