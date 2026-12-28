module

public import GraphPuzzles.PfaffianPermutation.WinStatements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Colourings of the restriction to the anchors

A list of colours that passes the test `proper` is a Tait colouring of the graph of the anchors.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinGraph

open WinSpec Win

/-- `colour` is injective on the colours `1, 2, 3`. -/
theorem colour_ne {a b : ℕ} (ha : a = 1 ∨ a = 2 ∨ a = 3) (hb : b = 1 ∨ b = 2 ∨ b = 3)
    (h : a ≠ b) : colour a ≠ colour b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl h | decide

theorem rainbow_iff {a b c : ℕ} (h : rainbow a b c = true) :
    (a = 1 ∨ a = 2 ∨ a = 3) ∧ (b = 1 ∨ b = 2 ∨ b = 3) ∧ (c = 1 ∨ c = 2 ∨ c = 3) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simpa [rainbow, and_assoc] using h

/-- The test `properRow` at one anchor. -/
theorem row_at {spokes anchors links : List ℕ} (h : properRow spokes anchors links = true)
    {j : ℕ} (hj : j < anchors.length) :
    rainbow (spokes.getD anchors[j] 0) (links.getD j 0)
      (links.getD ((j + anchors.length - 1) % anchors.length) 0) = true :=
  List.all_eq_true.mp h (anchors[j], j) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hj]))

/-- The index before `j + 1` is `j`. -/
theorem pred_succ {m : ℕ} (j : Fin (m + 1)) : ((j + 1).val + (m + 1) - 1) % (m + 1) = j.val := by
  have hj := j.isLt
  rw [Fin.val_add_one]
  split_ifs with h
  · rw [h, Fin.val_last, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show j.val + 1 + (m + 1) - 1 = j.val + (m + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

/-- One row: `a j` is the anchor with the index `j`. -/
theorem row_proper {m : ℕ} {spokes anchors links : List ℕ} (a : Fin (m + 1) → ℕ)
    (hl : anchors = List.ofFn a) (h : properRow spokes anchors links = true) (j : Fin (m + 1)) :
    (links.getD j.val 0 = 1 ∨ links.getD j.val 0 = 2 ∨ links.getD j.val 0 = 3) ∧
    colour (spokes.getD (a j) 0) ≠ colour (links.getD j.val 0) ∧
    colour (spokes.getD (a (j + 1)) 0) ≠ colour (links.getD j.val 0) ∧
    colour (links.getD j.val 0) ≠ colour (links.getD (j + 1).val 0) := by
  subst hl
  have key : ∀ i : Fin (m + 1), rainbow (spokes.getD (a i) 0) (links.getD i.val 0)
      (links.getD ((i.val + (m + 1) - 1) % (m + 1)) 0) = true := by
    intro i
    have h1 := row_at h (j := i.val) (by rw [List.length_ofFn]; exact i.isLt)
    simpa only [List.getElem_ofFn, List.length_ofFn] using h1
  obtain ⟨a1, a2, -, a4, -, -⟩ := rainbow_iff (key j)
  have h2 := key (j + 1)
  rw [pred_succ] at h2
  obtain ⟨b1, b2, b3, -, b5, b6⟩ := rainbow_iff h2
  exact ⟨a2, colour_ne a1 a2 a4, colour_ne b1 b3 b5, colour_ne b3 b2 b6.symm⟩

theorem colouringStatement : Win.ColouringStatement := by
  intro m q c h
  have hlen : (rowList q).length = m + 1 := List.length_ofFn
  rw [Colouring.proper, Bool.and_eq_true, hlen] at h
  have hr : List.range (m + 1) = List.ofFn fun j : Fin (m + 1) ↦ j.val :=
    List.ext_getElem (by rw [List.length_range, List.length_ofFn]) fun i _ _ ↦ by
      rw [List.getElem_range, List.getElem_ofFn]
  have hA := row_proper (m := m) (fun j ↦ j.val) hr h.1
  have hB := row_proper (m := m) (fun j ↦ (q j).val) rfl h.2
  refine ⟨⟨fun j ↦ (hA j).2, fun j ↦ (hB j).2⟩, fun gaps hg ↦ ?_⟩
  obtain ⟨x, hx, hg⟩ := List.any_eq_true.mp hg
  have hx : x = 1 ∨ x = 2 ∨ x = 3 := by simpa using hx
  refine ⟨colour x, fun j ↦ ?_⟩
  have h1 := List.all_eq_true.mp hg j.val (List.mem_range.mpr j.isLt)
  rw [Bool.and_eq_true] at h1
  constructor
  · intro hb
    have h2 := h1.1
    rw [hb, Bool.not_true, Bool.false_or, bne_iff_ne] at h2
    exact colour_ne hx (hA j).1 h2.symm
  · intro hb
    have h2 := h1.2
    rw [hb, Bool.not_true, Bool.false_or, bne_iff_ne] at h2
    exact colour_ne hx (hB j).1 h2.symm

end WinGraph
end PfaffianPermutation
end GraphPuzzles
