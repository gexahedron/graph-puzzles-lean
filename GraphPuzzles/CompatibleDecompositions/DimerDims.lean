module

public import GraphPuzzles.CompatibleDecompositions.OddWeights
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# `dim B_ij = 5` and `dim B_ijk = 6` (Section 3)

For distinct positions `x, y` the dimer space `B_{xy} = span {p ⊗ p⋆}` has dimension `5`
(the six generators satisfy the single relation (2.2)), and for distinct `x, y, z` the triple
space `B_{xyz} = span {p ⊗ p⋆ ⊗ p}` has dimension `6`.  As in the paper we evaluate the
generators at the coordinates `e_a ⊗ e_b` (`e_a ⊗ e_b ⊗ e_c`), here the multi-indices `idx2`
(`idx3`) selecting `a` at `x` and `b` at `y` (and `c` at `z`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule Module

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The coordinate `e_a ⊗ e_b` at the positions `x, y`. -/
def idx2 (x y : α) (a b : Fin 3) : Idx α := fun i ↦
  if i = x then some a else if i = y then some b else none

/-- The coordinate `e_a ⊗ e_b ⊗ e_c` at the positions `x, y, z`. -/
def idx3 (x y z : α) (a b c : Fin 3) : Idx α := fun i ↦
  if i = x then some a else if i = y then some b else if i = z then some c else none

theorem sel_idx2 {x y : α} (hxy : x ≠ y) (a b : Fin 3) : sel (idx2 x y a b) = {x, y} := by
  ext i
  simp only [mem_sel, idx2, mem_insert, mem_singleton]
  by_cases hx : i = x
  · simp [hx]
  · by_cases hy : i = y
    · subst hy; simp [Ne.symm hxy]
    · simp [hx, hy]

theorem sel_idx3 {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a b c : Fin 3) :
    sel (idx3 x y z a b c) = {x, y, z} := by
  ext i
  simp only [mem_sel, idx3, mem_insert, mem_singleton]
  by_cases hx : i = x
  · simp [hx]
  · by_cases hy : i = y
    · subst hy; simp [Ne.symm hxy]
    · by_cases hz : i = z
      · subst hz; simp [Ne.symm hxz, Ne.symm hyz]
      · simp [hx, hy, hz]

theorem wedge_idx2 {x y : α} (hxy : x ≠ y) (q : α → Palette) (a b : Fin 3) :
    wedge (F := F) {x, y} q (idx2 x y a b) = pc (q x) a * pc (q y) b := by
  simp only [wedge]
  rw [ite_eq_left (sel_idx2 hxy a b), prod_insert (by simpa using hxy), prod_singleton]
  simp [idx2, Ne.symm hxy]

theorem wedge_idx3 {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (q : α → Palette)
    (a b c : Fin 3) :
    wedge (F := F) {x, y, z} q (idx3 x y z a b c) = pc (q x) a * pc (q y) b * pc (q z) c := by
  simp only [wedge]
  rw [ite_eq_left (sel_idx3 hxy hxz hyz a b c), prod_insert (by simp [hxy, hxz]),
    prod_insert (by simpa using hyz), prod_singleton]
  simp [idx3, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, mul_assoc]

theorem dgen_idx2 {x y : α} (hxy : x ≠ y) (p : Palette) (a b : Fin 3) :
    dgen (F := F) x y p (idx2 x y a b) = pc p a * pc p.compl b := by
  rw [dgen_eq_wedge hxy p (fun i ↦ if i = x then p else p.compl) (by simp) (by simp [Ne.symm hxy]),
    wedge_idx2 hxy]
  simp [Ne.symm hxy]

theorem tgen_idx3 {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p : Palette)
    (a b c : Fin 3) :
    tgen (F := F) x y z p (idx3 x y z a b c) = pc p a * pc p.compl b * pc p c := by
  rw [tgen_eq_wedge hxy hxz hyz p (fun i ↦ if i = y then p.compl else p) (by simp [hxy])
    (by simp) (by simp [Ne.symm hyz]), wedge_idx3 hxy hxz hyz]
  simp [hxy, Ne.symm hyz]

/-- A chain supported on `{x, y}` is determined by its values at the coordinates `e_a ⊗ e_b`. -/
theorem eq_of_isDsp_pair {x y : α} {T T' : Ch F α} (hT : IsDsp {x, y} T)
    (hT' : IsDsp {x, y} T') (h : ∀ a b, T (idx2 x y a b) = T' (idx2 x y a b)) : T = T' := by
  funext m
  by_cases hm : sel m = {x, y}
  · have hx : m x ≠ none := mem_sel.mp (by rw [hm]; simp)
    have hy : m y ≠ none := mem_sel.mp (by rw [hm]; simp)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hx
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hy
    have : m = idx2 x y a b := by
      funext i
      simp only [idx2]
      by_cases hix : i = x
      · rw [ite_eq_left hix, hix, ha]
      · by_cases hiy : i = y
        · rw [ite_eq_right hix, ite_eq_left hiy, hiy, hb]
        · rw [ite_eq_right hix, ite_eq_right hiy]
          exact notMem_sel.mp (by rw [hm]; simp [hix, hiy])
    rw [this]; exact h a b
  · have h1 : T m = 0 := by by_contra h0; exact hm (hT m h0)
    have h2 : T' m = 0 := by by_contra h0; exact hm (hT' m h0)
    rw [h1, h2]

/-! ### The six palettes -/

/-- The palettes `12, 13, 14, 23, 24` (colours `0, 1, 2, 3` of `Fin 4`); with `34` they are all
six. -/
def pal5 : Fin 5 → Palette :=
  ![⟨{0, 1}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{0, 3}, rfl⟩, ⟨{1, 2}, rfl⟩, ⟨{1, 3}, rfl⟩]

/-- The palette `34`. -/
def pal34 : Palette := ⟨{2, 3}, rfl⟩

/-- All six palettes. -/
def pal6 : Fin 6 → Palette :=
  ![⟨{0, 1}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{0, 3}, rfl⟩, ⟨{1, 2}, rfl⟩, ⟨{1, 3}, rfl⟩, ⟨{2, 3}, rfl⟩]

theorem pal5_or : ∀ p : Palette, p = pal34 ∨ ∃ i, pal5 i = p := by decide

theorem pal6_surj : ∀ p : Palette, ∃ i, pal6 i = p := by decide

variable [CharP F 2]

theorem two_eq_zero_F : (2 : F) = 0 := by
  have := CharP.cast_eq_zero F 2; exact_mod_cast this

/-- The relation (2.2) among the dimer generators: the generator of `34` is the sum of the
other five. -/
theorem dgen_pal34 {x y : α} (hxy : x ≠ y) :
    dgen (F := F) x y pal34 = ∑ i, dgen x y (pal5 i) := by
  have hmem : ∀ p, dgen (F := F) x y p ∈ (dsp {x, y} : Submodule F (Ch F α)) :=
    fun p ↦ dimerSp_le hxy (subset_span ⟨p, rfl⟩)
  refine eq_of_isDsp_pair (hmem _) (sum_mem fun i _ ↦ hmem _) fun a b ↦ ?_
  rw [Finset.sum_apply]
  simp only [dgen_idx2 hxy, Fin.sum_univ_five]
  have h2 := two_eq_zero_F (F := F)
  fin_cases a <;> fin_cases b <;>
    simp [pc, pal5, pal34, Palette.compl] <;>
    rw [one_add_one_eq_two, h2]

/-- The five generators other than `34` are linearly independent. -/
theorem dgen_pal5_linearIndependent {x y : α} (hxy : x ≠ y) :
    LinearIndependent F fun i ↦ dgen (F := F) x y (pal5 i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ a b : Fin 3, ∑ i, g i * (pc (pal5 i) a * pc (pal5 i).compl b) = (0 : F) := by
    intro a b
    have := congrFun hg (idx2 x y a b)
    rw [Finset.sum_apply] at this
    simpa [dgen_idx2 hxy] using this
  have e20 := ev 2 0
  have e21 := ev 2 1
  have e01 := ev 0 1
  have e10 := ev 1 0
  have e02 := ev 0 2
  simp [Fin.sum_univ_five, pc, pal5, Palette.compl] at e20 e21 e01 e10 e02
  have g2 : g 2 = 0 := by rw [e21, zero_add] at e01; exact e01
  have g4 : g 4 = 0 := by rw [e20, zero_add] at e10; exact e10
  have g0 : g 0 = 0 := by rw [g2, add_zero] at e02; exact e02
  intro i
  fin_cases i
  exacts [g0, e21, g2, e20, g4]

/-- **`dim B_ij = 5`.** -/
theorem finrank_dimerSp {x y : α} (hxy : x ≠ y) :
    finrank F (dimerSp x y : Submodule F (Ch F α)) = 5 := by
  have heq : (dimerSp x y : Submodule F (Ch F α)) =
      span F (Set.range fun i ↦ dgen (F := F) x y (pal5 i)) := by
    apply le_antisymm
    · rw [dimerSp, span_le]
      rintro _ ⟨p, rfl⟩
      rcases pal5_or p with rfl | ⟨i, rfl⟩
      · show dgen x y pal34 ∈ _
        rw [dgen_pal34 hxy]
        exact sum_mem fun i _ ↦ subset_span ⟨i, rfl⟩
      · exact subset_span ⟨i, rfl⟩
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨pal5 i, rfl⟩
  rw [heq, finrank_span_eq_card (dgen_pal5_linearIndependent hxy), Fintype.card_fin]

/-- The six triple generators are linearly independent. -/
theorem tgen_linearIndependent {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    LinearIndependent F fun i ↦ tgen (F := F) x y z (pal6 i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ a b c : Fin 3,
      ∑ i, g i * (pc (pal6 i) a * pc (pal6 i).compl b * pc (pal6 i) c) = (0 : F) := by
    intro a b c
    have := congrFun hg (idx3 x y z a b c)
    rw [Finset.sum_apply] at this
    simpa [tgen_idx3 hxy hxz hyz] using this
  have e102 := ev 1 0 2
  have e012 := ev 0 1 2
  have e021 := ev 0 2 1
  have e010 := ev 0 1 0
  have e101 := ev 1 0 1
  have e202 := ev 2 0 2
  simp [Fin.sum_univ_six, pc, pal6, Palette.compl] at e102 e012 e021 e010 e101 e202
  have g2 : g 2 = 0 := by rw [e012, zero_add] at e010; exact e010
  have g4 : g 4 = 0 := by rw [e102, zero_add] at e101; exact e101
  have g5 : g 5 = 0 := by rw [e102, zero_add] at e202; exact e202
  intro i
  fin_cases i
  exacts [e021, e012, g2, e102, g4, g5]

/-- **`dim B_ijk = 6`.** -/
theorem finrank_tripSp {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    finrank F (tripSp x y z : Submodule F (Ch F α)) = 6 := by
  have heq : (tripSp x y z : Submodule F (Ch F α)) =
      span F (Set.range fun i ↦ tgen (F := F) x y z (pal6 i)) := by
    rw [tripSp]
    congr 1
    ext T
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨i, rfl⟩ := pal6_surj p
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨pal6 i, rfl⟩
  rw [heq, finrank_span_eq_card (tgen_linearIndependent hxy hxz hyz), Fintype.card_fin]

end CompatibleDecompositions
end GraphPuzzles
