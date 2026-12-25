module

public import GraphPuzzles.CompatibleDecompositions.PathTools

@[expose] public section

/-!
# Wedges of faces

`wedge I p` is the chain `⋀_{i ∈ I} p_i`: it is supported on the coordinates selecting exactly
`I`, with the product of the palette coordinates as value.  Products of wedges on disjoint sets
are wedges (`mulB_wedge`), the unit is the empty wedge, `D_x` is spanned by the palettes.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The wedge `⋀_{i ∈ I} p_i` of the palettes `p i` at the positions of `I`. -/
def wedge (I : Finset α) (p : α → Palette) : Ch F α := fun m ↦
  if sel m = I then ∏ i ∈ I, (m i).elim 0 (pc (p i)) else 0

theorem wedge_isDsp (I : Finset α) (p : α → Palette) : IsDsp I (wedge (F := F) I p) := by
  intro m hm
  simp only [wedge] at hm
  split_ifs at hm with h
  · exact h
  · exact absurd rfl hm

theorem wedge_congr {I : Finset α} {p q : α → Palette} (h : ∀ i ∈ I, p i = q i) :
    wedge (F := F) I p = wedge I q := by
  funext m
  simp only [wedge]
  split_ifs
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [h i hi]
  · rfl

theorem sel_eq_empty_iff {m : Idx α} : sel m = ∅ ↔ ∀ i, m i = none := by
  constructor
  · intro h i; by_contra hi; have : i ∈ sel m := mem_sel.mpr hi; rw [h] at this; simp at this
  · intro h; ext i; simp [mem_sel, h i]

theorem wedge_empty (p : α → Palette) : wedge (F := F) ∅ p = one := by
  funext m
  simp only [wedge, one, Finset.prod_empty, sel_eq_empty_iff]

theorem wedge_singleton (x : α) (p : α → Palette) :
    wedge (F := F) {x} p = palAt x (p x) := by
  funext m
  simp only [wedge, palAt, vecAt, Finset.prod_singleton]
  by_cases h : sel m = {x}
  · have hk : ∀ k, k ≠ x → m k = none := by
      intro k hk
      by_contra hk'
      have : k ∈ sel m := mem_sel.mpr hk'
      rw [h, Finset.mem_singleton] at this
      exact hk this
    rw [ite_eq_left h, ite_eq_left hk]
  · rw [ite_eq_right h]
    split_ifs with h'
    · have hx : m x = none := by
        by_contra hx
        apply h
        ext k
        simp only [mem_sel, Finset.mem_singleton]
        constructor
        · intro hk; by_contra hkx; exact hk (h' k hkx)
        · rintro rfl; exact hx
      rw [hx]; rfl
    · rfl

theorem mulB_wedge {I J : Finset α} (hIJ : Disjoint I J) (p q : α → Palette) :
    mulB I (wedge (F := F) I p) (wedge J q) =
      wedge (I ∪ J) (fun i ↦ if i ∈ I then p i else q i) := by
  funext m
  rw [mulB_apply]
  simp only [wedge, sel_restr, sel_restrN]
  have key : ((sel m).filter (· ∈ I) = I ∧ (sel m).filter (· ∉ I) = J) ↔ sel m = I ∪ J := by
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h1, ← h2, Finset.filter_union_filter_not_eq]
    · intro h
      rw [h]
      refine ⟨?_, ?_⟩
      · ext i; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      · ext i
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hi⟩
          · exact absurd h hi
          · exact h
        · intro h; exact ⟨Or.inr h, Finset.disjoint_right.mp hIJ h⟩
  by_cases h : sel m = I ∪ J
  · obtain ⟨h1, h2⟩ := key.mpr h
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h, Finset.prod_union hIJ]
    congr 1
    · apply Finset.prod_congr rfl; intro i hi; simp [restr, hi]
    · apply Finset.prod_congr rfl; intro i hi
      have hiI : i ∉ I := Finset.disjoint_right.mp hIJ hi
      simp [restrN, hiI]
  · rw [ite_eq_right h]
    by_cases h1 : (sel m).filter (· ∈ I) = I
    · have h2 : ¬ (sel m).filter (· ∉ I) = J := fun h2 ↦ h (key.mp ⟨h1, h2⟩)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem dgen_eq_wedge {x y : α} (hxy : x ≠ y) (r : Palette) (p : α → Palette)
    (hpx : p x = r) (hpy : p y = r.compl) : dgen (F := F) x y r = wedge {x, y} p := by
  subst hpx
  rw [dgen, ← hpy, ← wedge_singleton x p, ← wedge_singleton y p,
    mulB_wedge (Finset.disjoint_singleton.mpr hxy)]
  apply wedge_congr
  intro i _
  split_ifs with h
  · rfl
  · rfl

/-- `D_x` is spanned by the palettes at `x`. -/
theorem dsp_eq_span_palAt (x : α) :
    (dsp {x} : Submodule F (Ch F α)) = span F (Set.range (palAt x)) := by
  apply le_antisymm
  · intro T hT
    rw [eq_vecAt_of_isDsp hT]
    have hv : (fun a ↦ T (single x a)) =
        ∑ a : Fin 3, T (single x a) • pc (⟨{a.castSucc, 3}, by
          rw [Finset.card_pair]; exact Fin.castSucc_ne_last a⟩ : Palette) := by
      funext b
      simp only [Finset.sum_apply, Pi.smul_apply, pc, smul_eq_mul, Finset.mem_insert,
        Finset.mem_singleton, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        rw [ite_eq_right]
        rintro (h | h)
        · exact hab (Fin.castSucc_injective _ h).symm
        · exact Fin.castSucc_ne_last b h
      · simp
    rw [hv, vecAt_sum]
    exact sum_mem fun a _ ↦ by rw [vecAt_smul]; exact smul_mem _ _ (subset_span ⟨_, rfl⟩)
  · rw [span_le]; rintro _ ⟨q, rfl⟩; exact palAt_isDsp x q

theorem dsp_eq_span_wedge (x : α) :
    (dsp {x} : Submodule F (Ch F α)) = span F {T | ∃ p, T = wedge {x} p} := by
  rw [dsp_eq_span_palAt]
  congr 1
  ext T
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨fun _ ↦ q, by rw [wedge_singleton]⟩
  · rintro ⟨p, rfl⟩; exact ⟨p x, by rw [wedge_singleton]⟩

theorem unitSp_eq_span_wedge :
    (unitSp : Submodule F (Ch F α)) = span F {T | ∃ p, T = wedge ∅ p} := by
  rw [unitSp]
  congr 1
  ext T
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl; exact ⟨fun _ ↦ ⟨{0, 3}, by decide⟩, by rw [wedge_empty]⟩
  · rintro ⟨p, rfl⟩; rw [wedge_empty]

theorem map₂_span_wedge {B : Finset α} {S P : Set (Ch F α)} :
    map₂ (mulB B) (span F S) (span F P) = span F (Set.image2 (fun s t ↦ mulB B s t) S P) :=
  Submodule.map₂_span_span _ _ _ _

end CompatibleDecompositions
end GraphPuzzles
