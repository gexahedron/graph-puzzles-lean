module

public import GraphPuzzles.CompatibleDecompositions.Ambient
public import GraphPuzzles.CompatibleDecompositions.Palette
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.CharP.Basic

@[expose] public section

/-!
# Tools for the local complexes (Section 3)

* `secCut C D` keeps the coordinates whose selected positions meet `C` in exactly `D`;
  products of block chains with chains avoiding `C ∖ B'` are kept or killed according to
  `B' ∩ C = D` (`secCut_mulB`).
* Subspace forms of the block and cone lemmas (`bound_blockSp`, `bound_coneSp`).
* The unit chain `one`, vectors at a position (`vecAt`), palette coordinates `pc`, the value
  of a functional `ev`, potentials `pot`, the types *zero*, *weak*, *strong* of a functional
  and the enlarged weight `wt` (`w̃` in the paper).
* **Lemma 3.2** (`lem:strong-surj`), in the form `strong_span`: at a strong position the
  complements of the palettes with nonzero value span `D`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule Module

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Section cuts -/

/-- Keep the coordinates whose selected positions meet `C` exactly in `D`. -/
abbrev secCut (C D : Finset α) : Ch F α →ₗ[F] Ch F α := cut fun m ↦ sel m ∩ C = D

theorem secCut_self (B : Finset α) :
    (secCut B B : Ch F α →ₗ[F] Ch F α) = cut (fun m ↦ B ⊆ sel m) := by
  apply LinearMap.ext; intro T; funext m
  simp only [cut_apply, Finset.inter_eq_right]

theorem secCut_mulB {B' C D : Finset α} {w T : Ch F α} (hw : IsDsp B' w)
    (hT : SuppOff (C \ B') T) :
    secCut C D (mulB B' w T) = if B' ∩ C = D then mulB B' w T else 0 := by
  funext m
  rw [cut_apply]
  by_cases h0 : mulB B' w T m = 0
  · split_ifs <;> simp [h0]
  · have hw0 : w (restr B' m) ≠ 0 := left_ne_zero_of_mul h0
    have hT0 : T (restrN B' m) ≠ 0 := right_ne_zero_of_mul h0
    have hs := hw _ hw0
    rw [sel_restr] at hs
    have key : sel m ∩ C = B' ∩ C := by
      ext i
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hi, hiC⟩
        refine ⟨?_, hiC⟩
        by_contra hiB
        have := hT _ hT0 i (Finset.mem_sdiff.mpr ⟨hiC, hiB⟩)
        simp only [restrN, hiB, ite_false] at this
        exact mem_sel.mp hi this
      · rintro ⟨hiB, hiC⟩
        refine ⟨?_, hiC⟩
        rw [← hs] at hiB
        exact (Finset.mem_filter.mp hiB).1
    rw [key]
    split_ifs <;> simp

theorem secCut_of_suppIn {S C D : Finset α} (hSC : Disjoint S C) {T : Ch F α}
    (hT : SuppIn S T) : secCut C D T = if D = ∅ then T else 0 := by
  funext m
  rw [cut_apply]
  by_cases h0 : T m = 0
  · split_ifs <;> simp [h0]
  · have key : sel m ∩ C = ∅ := by
      ext i
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hi hiC
      have := hT m h0 i (Finset.disjoint_right.mp hSC hiC)
      exact mem_sel.mp hi this
    rw [key]
    by_cases hD : D = ∅
    · subst hD; simp
    · rw [ite_eq_right (Ne.symm hD), ite_eq_right hD]; rfl

theorem map₂_le_comap_secCut {B' C D : Finset α} {W P M : Submodule F (Ch F α)}
    (hW : W ≤ dsp B') (hP : P ≤ offSp (C \ B')) (h : B' ∩ C = D → map₂ (mulB B') W P ≤ M) :
    map₂ (mulB B') W P ≤ M.comap (secCut C D) := by
  rw [map₂_le]
  intro w hw T hT
  rw [mem_comap, secCut_mulB (hW hw) (hP hT)]
  split_ifs with hD
  · exact h hD (apply_mem_map₂ _ hw hT)
  · exact zero_mem _

theorem le_comap_secCut_of_inSp {S C D : Finset α} (hSC : Disjoint S C)
    {Y M : Submodule F (Ch F α)} (hY : Y ≤ inSp S) (h : D = ∅ → Y ≤ M) :
    Y ≤ M.comap (secCut C D) := by
  intro T hT
  rw [mem_comap, secCut_of_suppIn hSC (hY hT)]
  split_ifs with hD
  · exact h hD hT
  · exact zero_mem _

/-! ### Subspace forms of the block and cone lemmas -/

section SubspaceForms

variable [CharP F 2] {χ : Fnl F α}

theorem span_range_subtype_basis {W : Submodule F (Ch F α)} {ι : Type*} (b : Basis ι F W) :
    span F (Set.range fun k ↦ (b k : Ch F α)) = W := by
  have : (Set.range fun k ↦ (b k : Ch F α)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]

/-- **Block lemma** for a subspace `W ≤ ⨂_{i ∈ B} D_i`. -/
theorem bound_blockSp {B : Finset α} {W W' : Submodule F (Ch F α)} (hW : W ≤ dsp B)
    (hW' : W' ≤ inSp B) (hdisj : Disjoint W W')
    {P P' A : Submodule F (Ch F α)} (hP : P ≤ offSp B) (hPP' : P' ≤ P)
    (hPg : Graded P) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ w ∈ W, ∀ T ∈ P, mulB B (bd χ w) T ∈ A)
    (hA2 : ∀ w ∈ W, ∀ T ∈ P', mulB B w T ∈ A)
    (hA3 : A ≤ (map₂ (mulB B) W' ⊤ ⊔ map₂ (mulB B) W P').comap (secCut B B))
    {c : ℕ} (hc : Bound χ P P' c) :
    Bound χ (A ⊔ map₂ (mulB B) W P) A (c + 6 * B.card) := by
  classical
  let b := Basis.ofVectorSpace F W
  have : Fintype (Basis.ofVectorSpaceIndex F W) := FiniteDimensional.fintypeBasisIndex b
  have hspan := span_range_subtype_basis b
  have hli : LinearIndependent F fun k ↦ (b k : Ch F α) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hmem : ∀ k, (b k : Ch F α) ∈ W := fun k ↦ (b k).2
  have := bound_block (χ := χ) (B := B) hli (fun k ↦ hW (hmem k)) (W' := W')
    (fun T hT ↦ hW' hT) (by rw [hspan]; exact hdisj) (fun T hT ↦ hP hT) hPP' hPg hAg hAc
    (fun k T hT ↦ hA1 _ (hmem k) T hT) (fun k T hT ↦ hA2 _ (hmem k) T hT)
    (fun T hT ↦ by
      have := hA3 hT
      rw [mem_comap, secCut_self] at this
      rw [hspan]; exact this) hc
  rwa [hspan] at this

/-- **Cone lemma** for subspaces `W₁ ≤ ⨂_{B₁} D_i`, `W₂ ≤ ⨂_{B₂} D_i` and a linear map `f`
mapping `W₂` isomorphically onto `W₁` that agrees with `∂` on `W₂ ⊗ P₂` modulo `A`. -/
theorem bound_coneSp {B1 B2 : Finset α} (hB : B1 ⊆ B2) (hcard : B2.card = B1.card + 1)
    {W1 W2 W1' W2' : Submodule F (Ch F α)} (hW1 : W1 ≤ dsp B1) (hW2 : W2 ≤ dsp B2)
    (hW1' : W1' ≤ inSp B1) (hW2' : W2' ≤ inSp B2)
    (hd1 : Disjoint W1 W1') (hd2 : Disjoint W2 W2')
    (f : Ch F α →ₗ[F] Ch F α) (hfinj : Disjoint W2 (LinearMap.ker f)) (hfW : W2.map f = W1)
    {P1 P2 A : Submodule F (Ch F α)} (hP1 : P1 ≤ offSp B2) (hP21 : P2 ≤ P1)
    (hP1g : Graded P1) (hP2g : Graded P2) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ w ∈ W1, ∀ T ∈ P1, mulB B1 (bd χ w) T ∈ A)
    (hA2 : ∀ w ∈ W2, ∀ T ∈ P2, mulB B2 (bd χ w) T - mulB B1 (f w) T ∈ A)
    (hA3 : A ≤ (map₂ (mulB B2) W2' ⊤).comap (secCut B2 B2))
    (hA4 : A ≤ (map₂ (mulB B1) W1' ⊤).comap (secCut B2 B1))
    {c : ℕ} (hc : Bound χ P1 P2 c) :
    Bound χ (A ⊔ map₂ (mulB B1) W1 P1 ⊔ map₂ (mulB B2) W2 P2) A (c + 6 * B1.card) := by
  classical
  let b := Basis.ofVectorSpace F W2
  have : Fintype (Basis.ofVectorSpaceIndex F W2) := FiniteDimensional.fintypeBasisIndex b
  have hspan2 := span_range_subtype_basis b
  have hli2 : LinearIndependent F fun k ↦ (b k : Ch F α) :=
    b.linearIndependent.map' W2.subtype (Submodule.ker_subtype W2)
  have hmem2 : ∀ k, (b k : Ch F α) ∈ W2 := fun k ↦ (b k).2
  have hspan1 : span F (Set.range (f ∘ fun k ↦ (b k : Ch F α))) = W1 := by
    rw [Set.range_comp, Submodule.span_image, hspan2, hfW]
  have hli1 : LinearIndependent F (f ∘ fun k ↦ (b k : Ch F α)) :=
    hli2.map (by rw [hspan2]; exact hfinj)
  have hmem1 : ∀ k, f (b k : Ch F α) ∈ W1 := fun k ↦ hfW ▸ mem_map_of_mem (hmem2 k)
  have := bound_cone (χ := χ) hB hcard hli1 hli2 (fun k ↦ hW1 (hmem1 k))
    (fun k ↦ hW2 (hmem2 k)) (W1' := W1') (W2' := W2') (fun T hT ↦ hW1' hT)
    (fun T hT ↦ hW2' hT) (by rw [hspan1]; exact hd1) (by rw [hspan2]; exact hd2)
    (fun T hT ↦ hP1 hT) hP21 hP1g hP2g hAg hAc
    (fun k T hT ↦ hA1 _ (hmem1 k) T hT) (fun k T hT ↦ hA2 _ (hmem2 k) T hT)
    (fun T hT ↦ by
      have := hA3 hT
      rw [mem_comap, secCut_self] at this
      exact this) (fun T hT ↦ hA4 hT) hc
  rwa [hspan1, hspan2] at this

end SubspaceForms

/-! ### The unit chain and vectors at a position -/

/-- The unit `1` in degree `0`. -/
def one : Ch F α := fun m ↦ if ∀ i, m i = none then 1 else 0

/-- The span of the unit: the local complex of the empty path. -/
def unitSp : Submodule F (Ch F α) := span F {one}

theorem one_isDsp : IsDsp ∅ (one : Ch F α) := by
  intro m hm
  simp only [one] at hm
  split_ifs at hm with h
  · ext i; simp [mem_sel, h i]
  · exact absurd rfl hm

theorem bd_one (χ : Fnl F α) : bd χ (one : Ch F α) = 0 :=
  (one_isDsp.isHom (F := F)).bd_zero

theorem mulB_empty (S T : Ch F α) : mulB ∅ S T = S (fun _ ↦ none) • T := by
  funext m
  simp only [mulB_apply, Pi.smul_apply, smul_eq_mul]
  congr 2

theorem mulB_one (T : Ch F α) : mulB ∅ one T = T := by
  rw [mulB_empty]; simp [one]

theorem unitSp_le_dsp : (unitSp : Submodule F (Ch F α)) ≤ dsp ∅ := by
  rw [unitSp, span_le, Set.singleton_subset_iff]; exact one_isDsp

theorem dsp_empty_le_unitSp : (dsp ∅ : Submodule F (Ch F α)) ≤ unitSp := by
  intro T hT
  have : T = T (fun _ ↦ none) • one := by
    funext m
    simp only [Pi.smul_apply, one, smul_eq_mul]
    split_ifs with h
    · rw [mul_one]; congr; funext i; exact h i
    · rw [mul_zero]
      by_contra h'
      have := hT m h'
      apply h; intro i
      by_contra hi
      have : i ∈ sel m := mem_sel.mpr hi
      rw [‹sel m = ∅›] at this; simp at this
  rw [this]; exact smul_mem _ _ (subset_span rfl)

theorem unitSp_eq : (unitSp : Submodule F (Ch F α)) = dsp ∅ :=
  le_antisymm unitSp_le_dsp dsp_empty_le_unitSp

theorem map₂_unitSp (P : Submodule F (Ch F α)) : map₂ (mulB ∅) unitSp P = P := by
  apply le_antisymm
  · rw [map₂_le]
    intro s hs T hT
    rw [mulB_empty]; exact smul_mem _ _ hT
  · intro T hT
    rw [← mulB_one T]
    exact apply_mem_map₂ _ (subset_span rfl) hT

/-- The single multi-index selecting the coordinate `a` at `x`. -/
def single (x : α) (a : Fin 3) : Idx α := Function.update (fun _ ↦ none) x (some a)

/-- The vector `v ∈ D_x` (given by its coordinates) as a chain. -/
def vecAt (x : α) (v : Fin 3 → F) : Ch F α :=
  fun m ↦ if ∀ k, k ≠ x → m k = none then (m x).elim 0 v else 0

theorem vecAt_single (x : α) (v : Fin 3 → F) (a : Fin 3) : vecAt x v (single x a) = v a := by
  have hs : ∀ k, k ≠ x → single x a k = none := by
    intro k hk
    rw [single, Function.update_of_ne hk]
  rw [vecAt, ite_eq_left hs]
  simp [single]

theorem vecAt_isDsp (x : α) (v : Fin 3 → F) : IsDsp {x} (vecAt x v) := by
  intro m hm
  simp only [vecAt] at hm
  split_ifs at hm with h
  · ext k
    simp only [mem_sel, Finset.mem_singleton]
    constructor
    · intro hk; by_contra hkx; exact hk (h k hkx)
    · rintro rfl
      intro hx; rw [hx] at hm; exact hm rfl
  · exact absurd rfl hm

theorem vecAt_add (x : α) (v v' : Fin 3 → F) : vecAt x (v + v') = vecAt x v + vecAt x v' := by
  funext m
  simp only [vecAt, Pi.add_apply]
  split_ifs
  · cases m x <;> simp
  · simp

theorem vecAt_smul (x : α) (c : F) (v : Fin 3 → F) : vecAt x (c • v) = c • vecAt x v := by
  funext m
  simp only [vecAt, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · cases m x <;> simp
  · simp

theorem vecAt_zero (x : α) : vecAt x (0 : Fin 3 → F) = 0 := by
  have := vecAt_smul x (0 : F) (0 : Fin 3 → F); simpa using this

/-- The linear map `D ≅ F³ → D_x`. -/
def vecAtₗ (x : α) : (Fin 3 → F) →ₗ[F] Ch F α where
  toFun := vecAt x
  map_add' := vecAt_add x
  map_smul' := vecAt_smul x

theorem eq_vecAt_of_isDsp {x : α} {T : Ch F α} (hT : IsDsp {x} T) :
    T = vecAt x (fun a ↦ T (single x a)) := by
  funext m
  simp only [vecAt]
  split_ifs with h
  · rcases hmx : m x with _ | a
    · simp only [Option.elim]
      by_contra h'
      have := hT m h'
      have hx : x ∈ sel m := this ▸ Finset.mem_singleton_self x
      exact mem_sel.mp hx hmx
    · simp only [Option.elim]
      congr
      funext k
      by_cases hk : k = x
      · subst hk; simp [single, hmx]
      · simp [single, Function.update_of_ne hk, h k hk]
  · by_contra h'
    have := hT m h'
    apply h
    intro k hk
    by_contra hk'
    have : k ∈ sel m := mem_sel.mpr hk'
    rw [‹sel m = {x}›, Finset.mem_singleton] at this
    exact hk this

/-- The value of a functional (given by its values on `e_1, e_2, e_3`) on a vector. -/
def ev (c v : Fin 3 → F) : F := ∑ a, c a * v a

theorem ev_add (c v v' : Fin 3 → F) : ev c (v + v') = ev c v + ev c v' := by
  simp [ev, mul_add, Finset.sum_add_distrib]

theorem ev_smul (c : Fin 3 → F) (t : F) (v : Fin 3 → F) : ev c (t • v) = t * ev c v := by
  simp [ev, Finset.mul_sum, mul_left_comm]

theorem bd_vecAt (χ : Fnl F α) (x : α) (v : Fin 3 → F) :
    bd χ (vecAt x v) = ev (χ x) v • one := by
  funext m
  rw [bd_apply, Finset.sum_eq_single x]
  · simp only [Pi.smul_apply, one, smul_eq_mul, ev]
    by_cases hall : ∀ i, m i = none
    · rw [ite_eq_left (hall x), ite_eq_left hall, mul_one]
      apply Finset.sum_congr rfl; intro a _
      congr 1
      simp only [vecAt]
      rw [ite_eq_left (fun k hk ↦ by rw [Function.update_of_ne hk]; exact hall k)]
      simp
    · rw [ite_eq_right hall, mul_zero]
      split_ifs with hx
      · apply Finset.sum_eq_zero; intro a _
        simp only [vecAt]
        rw [ite_eq_right, mul_zero]
        intro hk
        apply hall
        intro i
        by_cases hi : i = x
        · subst hi; exact hx
        · have := hk i hi; rwa [Function.update_of_ne hi] at this
      · rfl
  · intro i _ hix
    split_ifs with h
    · apply Finset.sum_eq_zero; intro a _
      simp only [vecAt]
      rw [ite_eq_right, mul_zero]
      intro hk
      have := hk i hix
      simp at this
    · rfl
  · simp

end CompatibleDecompositions
end GraphPuzzles
