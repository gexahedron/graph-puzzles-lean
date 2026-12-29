module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 5.4: current systems from increments

A strip with all ratios `1` has the current system with given increments `inc i` in both rows
as soon as the partial sums are non-zero.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace OddT

variable {ι : Type} [DecidableEq ι]

/-- The currents of a row with first current `a` and increments `inc`. -/
def cur (inc : ι → ZMod 5) (l : List ι) (a : ZMod 5) (j : ℕ) : ZMod 5 :=
  a + ((l.take j).map inc).sum

theorem cur_step (inc : ι → ZMod 5) (l : List ι) (a : ZMod 5) (i : ι) (hi : i ∈ l) :
    cur inc l a (l.idxOf i + 1) - cur inc l a (l.idxOf i) = inc i := by
  have h := List.idxOf_lt_length_iff.mpr hi
  simp only [cur, List.take_add_one, List.getElem?_eq_getElem h, List.getElem_idxOf,
    Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

theorem extends_of_inc (T : Strip ι) (hρ : ∀ i ∈ T.α, T.ρ i = 1) (inc : ι → ZMod 5)
    (a b : ZMod 5) (hinc : ∀ i ∈ T.α, inc i ≠ 0)
    (hx : ∀ j, j ≤ T.α.length → cur inc T.α a j ≠ 0)
    (hy : ∀ j, j ≤ T.β.length → cur inc T.β b j ≠ 0) :
    T.Extends a (a + (T.α.map inc).sum) b (b + (T.α.map inc).sum) := by
  have hlen : T.len = T.β.length := T.perm.length_eq
  refine ⟨cur inc T.α a, cur inc T.β b, ⟨hx, fun k hk ↦ hy k (hlen ▸ hk), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 : sg 1 = 1 := by decide
    rw [hρ i hi, h1, one_mul]
    exact (cur_step inc T.β b i (T.perm.mem_iff.mp hi)).trans (cur_step inc T.α a i hi).symm
  · intro i hi h
    exact hinc i hi ((cur_step inc T.α a i hi).symm.trans (sub_eq_zero.mpr h))
  · simp [cur]
  · simp [cur, Strip.len]
  · simp [cur]
  · rw [hlen, (T.perm.map inc).sum_eq]
    simp [cur]

/-- Currents with prescribed values are determined by their increments. -/
theorem cur_of_steps (inc : ι → ZMod 5) (l : List ι) (hl : l.Nodup) (x : ℕ → ZMod 5)
    (h : ∀ i ∈ l, x (l.idxOf i + 1) - x (l.idxOf i) = inc i) :
    ∀ j, j ≤ l.length → cur inc l (x 0) j = x j := by
  intro j
  induction j with
  | zero => intro _; simp [cur]
  | succ j ih =>
    intro hj
    have hj' : j < l.length := hj
    have h1 := h l[j] (List.getElem_mem hj')
    have h2 := cur_step inc l (x 0) l[j] (List.getElem_mem hj')
    rw [hl.idxOf_getElem] at h1 h2
    rw [ih hj'.le] at h2
    exact sub_left_inj.mp (h2.trans h1.symm)

/-- An integer between `1` and `4` is non-zero in `𝔽₅`. -/
theorem cast_ne {z : ℤ} (h1 : 1 ≤ z) (h4 : z ≤ 4) : (z : ZMod 5) ≠ 0 := by
  have : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

omit [DecidableEq ι] in
theorem cur_cast (ε : ι → ℤ) (inc : ι → ZMod 5) (l : List ι) (u : ℤ) (j : ℕ)
    (h : ∀ i ∈ l, inc i = (ε i : ZMod 5)) :
    cur inc l (u : ZMod 5) j = ((u + ((l.take j).map ε).sum : ℤ) : ZMod 5) := by
  have : (l.take j).map inc = ((l.take j).map ε).map (Int.cast : ℤ → ZMod 5) := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi ↦ h i (List.mem_of_mem_take hi)
  rw [cur, this, Int.cast_add, Int.cast_list_sum]

omit [DecidableEq ι] in
theorem cur_cons (inc : ι → ZMod 5) (r : ι) (l : List ι) (a : ZMod 5) (j : ℕ) :
    cur inc (r :: l) a (j + 1) = cur inc l (a + inc r) j := by
  simp [cur, add_assoc]

omit [DecidableEq ι] in
theorem cur_append_left (inc : ι → ZMod 5) (l l' : List ι) (a : ZMod 5) (j : ℕ)
    (h : j ≤ l.length) : cur inc (l ++ l') a j = cur inc l a j := by
  simp [cur, List.take_append_of_le_length h]

omit [DecidableEq ι] in
theorem cur_append_right (inc : ι → ZMod 5) (l l' : List ι) (a : ZMod 5) (j : ℕ) :
    cur inc (l ++ l') a (l.length + j) = cur inc l' (cur inc l a l.length) j := by
  simp [cur, List.take_append, add_assoc, List.take_of_length_le]

end OddT
end SignedPermutationSnarks
end GraphPuzzles
