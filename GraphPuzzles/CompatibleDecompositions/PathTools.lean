module

public import GraphPuzzles.CompatibleDecompositions.PathCx
public import GraphPuzzles.CompatibleDecompositions.Cones

@[expose] public section

/-!
# Tools for the proof of Proposition 3.3

* section cuts of block chains, and their vanishing on chains avoiding a selected position;
* the contraction maps `ctr χ C D = secCut C D ∘ ∂`, the boundary of the dimer generators
  `p ⊗ p⋆`, and **Lemma 3.2** in the form `(B_{xy}).map ι = D` at a strong position;
* complements of kernels; subcomplex criteria for blocks and cones;
* `H₀ = 0` when a functional is nonzero, and the tensor product with a single position
  (`bound_tensor_single`, the case `P_{\{0\}} ⊗ P_2` in Step 2 of the paper).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule Module

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Section cuts -/

theorem secCut_isDsp {B C D : Finset α} {w : Ch F α} (hw : IsDsp B w) :
    secCut C D w = if B ∩ C = D then w else 0 := by
  funext m
  rw [cut_apply]
  by_cases h0 : w m = 0
  · by_cases hc : B ∩ C = D <;> simp [hc, h0]
  · have hs : sel m = B := hw m h0
    by_cases hc : B ∩ C = D <;> simp [hc, hs]

theorem secCut_of_suppOff {x : α} {C D : Finset α} (hxD : x ∈ D) {T : Ch F α}
    (hT : SuppOff {x} T) : secCut C D T = 0 := by
  funext m
  rw [cut_apply, Pi.zero_apply]
  split_ifs with h
  · by_contra h0
    have := hT m h0 x (Finset.mem_singleton_self x)
    have hx : x ∈ sel m ∩ C := h ▸ hxD
    exact mem_sel.mp (Finset.mem_inter.mp hx).1 this
  · rfl

theorem le_comap_secCut_of_offSp {x : α} {C D : Finset α} (hxD : x ∈ D)
    {Y M : Submodule F (Ch F α)} (hY : Y ≤ offSp {x}) : Y ≤ M.comap (secCut C D) := by
  intro T hT
  rw [mem_comap, secCut_of_suppOff hxD (hY hT)]; exact zero_mem _

theorem offSp_mono {S S' : Finset α} (h : S ⊆ S') :
    (offSp S' : Submodule F (Ch F α)) ≤ offSp S := fun _ hT ↦ SuppOff.mono h hT

theorem map₂_le_offSp {B S : Finset α} {W P : Submodule F (Ch F α)} (hW : W ≤ inSp B)
    (hP : P ≤ offSp S) (hBS : Disjoint B S) : map₂ (mulB B) W P ≤ offSp S := by
  rw [map₂_le]
  intro w hw t ht m hm i hi
  rw [mulB_apply] at hm
  have h1 := hW hw (restr B m) (left_ne_zero_of_mul hm)
  have h2 := hP ht (restrN B m) (right_ne_zero_of_mul hm) i hi
  have hiB : i ∉ B := Finset.disjoint_right.mp hBS hi
  simpa [restrN, hiB] using h2

theorem unitSp_le_offSp (S : Finset α) : (unitSp : Submodule F (Ch F α)) ≤ offSp S :=
  (unitSp_le_inSp ∅).trans (inSp_le_offSp (Finset.disjoint_empty_right S))

theorem pathCx_le_offSp' {L : List α} {S : Finset α} (h : Disjoint S L.toFinset) :
    (pathCx L : Submodule F (Ch F α)) ≤ offSp S :=
  (pathCx_le_inSp L).trans (inSp_le_offSp h)

/-! ### Dimer generators and contractions -/

/-- The generator `p ⊗ p⋆` of `B_{xy}`. -/
def dgen (x y : α) (p : Palette) : Ch F α := mulB {x} (palAt x p) (palAt y p.compl)

theorem dimerSp_eq (x y : α) :
    (dimerSp x y : Submodule F (Ch F α)) = span F (Set.range (dgen x y)) := rfl

theorem palAt_suppOff {x y : α} (h : x ≠ y) (p : Palette) :
    SuppOff {x} (palAt (F := F) y p) :=
  (palAt_isDsp y p).suppIn.suppOff (Finset.disjoint_singleton.mpr h)

theorem coeffAt_vecAt (x : α) (v : Fin 3 → F) : coeffAt x (vecAt x v) = v :=
  funext (vecAt_single x v)

theorem bd_dgen (χ : Fnl F α) {x y : α} (hxy : x ≠ y) (p : Palette) :
    bd χ (dgen x y p) = ev (χ x) (pc p) • palAt y p.compl +
      ev (χ y) (pc p.compl) • palAt x p := by
  rw [dgen, bd_mulB_single χ (palAt_isDsp x p) (palAt_suppOff hxy _)]
  simp only [palAt, coeffAt_vecAt, bd_vecAt, map_smul,
    mulB_one_right (vecAt_isDsp x _).suppIn]

/-- The contraction `secCut C D ∘ ∂`. -/
def ctr (χ : Fnl F α) (C D : Finset α) : Ch F α →ₗ[F] Ch F α := secCut C D ∘ₗ bd χ

theorem ctr_apply (χ : Fnl F α) (C D : Finset α) (w : Ch F α) :
    ctr χ C D w = secCut C D (bd χ w) := rfl

theorem pair_inter_left {x y : α} (_hxy : x ≠ y) : ({x} : Finset α) ∩ {x, y} = {x} := by
  ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]; tauto

theorem pair_inter_right {x y : α} : ({y} : Finset α) ∩ {x, y} = {y} := by
  ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]; tauto

theorem singleton_ne_singleton {x y : α} (hxy : x ≠ y) : ({x} : Finset α) ≠ {y} :=
  fun h ↦ hxy (Finset.singleton_inj.mp h)

theorem ctr_dgen_left (χ : Fnl F α) {x y : α} (hxy : x ≠ y) (p : Palette) :
    ctr χ {x, y} {x} (dgen x y p) = ev (χ y) (pc p.compl) • palAt x p := by
  rw [ctr_apply, bd_dgen χ hxy, map_add, map_smul, map_smul,
    secCut_isDsp (palAt_isDsp y _), secCut_isDsp (palAt_isDsp x _), pair_inter_right,
    pair_inter_left hxy, ite_eq_right (singleton_ne_singleton hxy.symm), ite_eq_left rfl, smul_zero,
    zero_add]

theorem ctr_dgen_right (χ : Fnl F α) {x y : α} (hxy : x ≠ y) (p : Palette) :
    ctr χ {x, y} {y} (dgen x y p) = ev (χ x) (pc p) • palAt y p.compl := by
  rw [ctr_apply, bd_dgen χ hxy, map_add, map_smul, map_smul,
    secCut_isDsp (palAt_isDsp y _), secCut_isDsp (palAt_isDsp x _), pair_inter_right,
    pair_inter_left hxy, ite_eq_left rfl, ite_eq_right (singleton_ne_singleton hxy), smul_zero, add_zero]

theorem vecAt_sum {ι : Type*} (s : Finset ι) (x : α) (v : ι → Fin 3 → F) :
    vecAt x (∑ i ∈ s, v i) = ∑ i ∈ s, vecAt x (v i) :=
  map_sum (vecAtₗ x) v s

theorem vecAt_mem_span_of {x : α} {S : Set (Ch F α)} (v : Fin 3 → F) {ι : Type*} [Fintype ι]
    (l : ι → F) (g : ι → Fin 3 → F) (hv : v = ∑ i, l i • g i)
    (hg : ∀ i, l i ≠ 0 → vecAt x (g i) ∈ span F S) : vecAt x v ∈ span F S := by
  rw [hv, vecAt_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [vecAt_smul]
  by_cases hl : l i = 0
  · rw [hl, zero_smul]; exact zero_mem _
  · exact smul_mem _ _ (hg i hl)

/-- **Lemma 3.2**, contraction at `y`: if `y` is strong, `ι_{χ_y} : B_{xy} → D_x` is onto. -/
theorem dimerSp_map_ctr_left [CharP F 2] (χ : Fnl F α) {x y : α} (hxy : x ≠ y)
    (hy : IsStrong (χ y)) : (dimerSp x y).map (ctr χ {x, y} {x}) = dsp {x} := by
  rw [dimerSp_eq, map_span]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, ctr_dgen_left χ hxy]
    exact smul_mem _ _ (palAt_isDsp x p)
  · intro T hT
    rw [eq_vecAt_of_isDsp hT]
    obtain ⟨l, hl0, hv⟩ := strong_span hy (fun a ↦ T (single x a))
    refine vecAt_mem_span_of _ l (fun p ↦ pc p.compl) hv fun q hq ↦ ?_
    have hne : ev (χ y) (pc q) ≠ 0 := fun h ↦ hq (hl0 q h)
    have : vecAt x (pc q.compl) = (ev (χ y) (pc q))⁻¹ • ctr χ {x, y} {x} (dgen x y q.compl) := by
      rw [ctr_dgen_left χ hxy, Palette.compl_compl, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rfl
    rw [this]
    exact smul_mem _ _ (subset_span ⟨_, ⟨q.compl, rfl⟩, rfl⟩)

/-- **Lemma 3.2**, contraction at `x`: if `x` is strong, `ι_{χ_x} : B_{xy} → D_y` is onto. -/
theorem dimerSp_map_ctr_right [CharP F 2] (χ : Fnl F α) {x y : α} (hxy : x ≠ y)
    (hx : IsStrong (χ x)) : (dimerSp x y).map (ctr χ {x, y} {y}) = dsp {y} := by
  rw [dimerSp_eq, map_span]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, ctr_dgen_right χ hxy]
    exact smul_mem _ _ (palAt_isDsp y _)
  · intro T hT
    rw [eq_vecAt_of_isDsp hT]
    obtain ⟨l, hl0, hv⟩ := strong_span hx (fun a ↦ T (single y a))
    refine vecAt_mem_span_of _ l (fun p ↦ pc p.compl) hv fun q hq ↦ ?_
    have hne : ev (χ x) (pc q) ≠ 0 := fun h ↦ hq (hl0 q h)
    have : vecAt y (pc q.compl) = (ev (χ x) (pc q))⁻¹ • ctr χ {x, y} {y} (dgen x y q) := by
      rw [ctr_dgen_right χ hxy, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rfl
    rw [this]
    exact smul_mem _ _ (subset_span ⟨_, ⟨q, rfl⟩, rfl⟩)

/-! ### The boundary of a dimer chain -/

theorem bd_pair_eq (χ : Fnl F α) {x y : α} (hxy : x ≠ y) {w : Ch F α} (hw : IsDsp {x, y} w) :
    bd χ w = ctr χ {x, y} {x} w + ctr χ {x, y} {y} w := by
  funext m
  simp only [Pi.add_apply, ctr_apply, cut_apply]
  by_cases h0 : bd χ w m = 0
  · simp [h0]
  · obtain ⟨i, hi, hsel⟩ := hw.bd_sel m h0
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have : sel m = {y} := by rw [hsel, Finset.erase_insert (by simpa using hxy)]
      rw [this, pair_inter_right, ite_eq_right (singleton_ne_singleton hxy.symm), ite_eq_left rfl, zero_add]
    · have : sel m = {x} := by
        rw [hsel, Finset.erase_insert_of_ne hxy, Finset.erase_singleton, Finset.insert_empty]
      rw [this, pair_inter_left hxy, ite_eq_left rfl, ite_eq_right (singleton_ne_singleton hxy), add_zero]

theorem ctr_pair_mem {x y z : α} (χ : Fnl F α) {w : Ch F α} (hw : IsDsp {x, y} w) :
    ctr χ {x, y} {z} w ∈ (dsp {z} : Submodule F (Ch F α)) := by
  intro m hm
  rw [ctr_apply, cut_apply] at hm
  split_ifs at hm with h
  · obtain ⟨i, hi, hsel⟩ := hw.bd_sel m hm
    rw [← h, Finset.inter_eq_left.mpr]
    rw [hsel]; exact Finset.erase_subset _ _
  · exact absurd rfl hm

theorem mulB_pair_bd (χ : Fnl F α) {x y : α} (hxy : x ≠ y) {w T : Ch F α}
    (hw : IsDsp {x, y} w) (hT : SuppOff {x, y} T) :
    mulB {x, y} (bd χ w) T =
      mulB {x} (ctr χ {x, y} {x} w) T + mulB {y} (ctr χ {x, y} {y} w) T := by
  rw [bd_pair_eq χ hxy hw, map_add, LinearMap.add_apply,
    mulB_congr (by simp) (ctr_pair_mem χ hw).suppIn hT,
    mulB_congr (by simp) (ctr_pair_mem χ hw).suppIn hT]

theorem mulB_single_bd {x : α} (χ : Fnl F α) {w T : Ch F α} (hw : IsDsp {x} w)
    (hT : SuppOff {x} T) : mulB {x} (bd χ w) T = ev (χ x) (coeffAt x w) • T := by
  rw [bd_isDsp_single χ hw, map_smul, LinearMap.smul_apply, mulB_one_left hT]

/-! ### Complements of kernels -/

/-- A complement `L` in `B` of the preimage `B ∩ f⁻¹(I)`: `f` is injective on `L`, its image
meets `I` only in `0`, and `f(B) ≤ f(L) + I`. -/
theorem exists_split_rel (f : Ch F α →ₗ[F] Ch F α) (B I : Submodule F (Ch F α)) :
    ∃ L : Submodule F (Ch F α), L ≤ B ∧ (B ⊓ I.comap f) ⊔ L = B ∧
      Disjoint (B ⊓ I.comap f) L ∧ Disjoint L (LinearMap.ker f) ∧ Disjoint (L.map f) I ∧
      B.map f ≤ L.map f ⊔ I := by
  obtain ⟨L', hL'⟩ := Submodule.exists_isCompl ((B ⊓ I.comap f).comap B.subtype)
  have hK : ∀ v ∈ B ⊓ I.comap f, v ∈ L'.map B.subtype → v = 0 := by
    intro v hv hvL
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hvL
    have : u ∈ (B ⊓ I.comap f).comap B.subtype := hv
    have := (disjoint_def.mp hL'.disjoint) u this hu
    rw [this]; rfl
  refine ⟨L'.map B.subtype, map_subtype_le _ _, ?_, disjoint_def.mpr hK, ?_, ?_, ?_⟩
  · have e : B ⊓ I.comap f = ((B ⊓ I.comap f).comap B.subtype).map B.subtype := by
      rw [map_comap_subtype, ← inf_assoc, inf_idem]
    rw [e, ← Submodule.map_sup, hL'.sup_eq_top, map_subtype_top]
  · rw [disjoint_def]
    intro v hvL hvk
    refine hK v ⟨map_subtype_le _ _ hvL, ?_⟩ hvL
    show f v ∈ I
    rw [LinearMap.mem_ker.mp hvk]; exact zero_mem _
  · rw [disjoint_def]
    intro v hvL hvI
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hvL
    rw [hK u ⟨map_subtype_le _ _ hu, hvI⟩ hu, map_zero]
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
    have hbtop : (⟨b, hb⟩ : B) ∈ (⊤ : Submodule F B) := trivial
    rw [← hL'.sup_eq_top] at hbtop
    obtain ⟨k, hk, l, hl, hkl⟩ := mem_sup.mp hbtop
    have hfk : f (k : Ch F α) ∈ I := (mem_inf.mp hk).2
    have : b = (k : Ch F α) + (l : Ch F α) := by rw [← Submodule.coe_add, hkl]
    rw [this, map_add, add_comm]
    exact add_mem_sup (mem_map_of_mem (mem_map_of_mem hl)) hfk

theorem exists_split (f : Ch F α →ₗ[F] Ch F α) (B : Submodule F (Ch F α)) :
    ∃ L : Submodule F (Ch F α), L ≤ B ∧ (B ⊓ LinearMap.ker f) ⊔ L = B ∧
      Disjoint (B ⊓ LinearMap.ker f) L ∧ Disjoint L (LinearMap.ker f) ∧ L.map f = B.map f := by
  obtain ⟨L, h1, h2, h3, h4, -, h6⟩ := exists_split_rel f B ⊥
  have e : (⊥ : Submodule F (Ch F α)).comap f = LinearMap.ker f := rfl
  rw [e] at h2 h3
  exact ⟨L, h1, h2, h3, h4, le_antisymm (map_mono h1) (by simpa using h6)⟩

/-! ### Subcomplex criteria -/

theorem isSubcx_block {χ : Fnl F α} {B : Finset α} {W P A : Submodule F (Ch F α)}
    (hW : W ≤ dsp B) (hP : P ≤ offSp B) (hAc : IsSubcx χ A) (hPc : IsSubcx χ P)
    (hA1 : ∀ w ∈ W, ∀ T ∈ P, mulB B (bd χ w) T ∈ A ⊔ map₂ (mulB B) W P) :
    IsSubcx χ (A ⊔ map₂ (mulB B) W P) := by
  intro T hT
  refine (sup_le (fun a ha ↦ mem_comap.mpr (mem_sup_left (hAc a ha)))
    (map₂_le_comap_bd χ fun w hw t ht ↦ ?_)) hT
  rw [bd_mulB χ (hW hw).suppIn (hP ht)]
  exact add_mem (hA1 w hw t ht) (mem_sup_right (apply_mem_map₂ _ hw (hPc t ht)))

theorem isSubcx_cone {χ : Fnl F α} {B1 B2 : Finset α} (hB : B1 ⊆ B2)
    {W1 W2 P1 P2 A : Submodule F (Ch F α)} (hW1 : W1 ≤ dsp B1) (hW2 : W2 ≤ dsp B2)
    (hP1 : P1 ≤ offSp B2) (hP21 : P2 ≤ P1) (hAc : IsSubcx χ A) (hP1c : IsSubcx χ P1)
    (hP2c : IsSubcx χ P2) (f : Ch F α →ₗ[F] Ch F α) (hfW : ∀ w ∈ W2, f w ∈ W1)
    (hA1 : ∀ w ∈ W1, ∀ T ∈ P1, mulB B1 (bd χ w) T ∈ A)
    (hA2 : ∀ w ∈ W2, ∀ T ∈ P2, mulB B2 (bd χ w) T - mulB B1 (f w) T ∈ A) :
    IsSubcx χ (A ⊔ map₂ (mulB B1) W1 P1 ⊔ map₂ (mulB B2) W2 P2) := by
  have h1 : IsSubcx χ (A ⊔ map₂ (mulB B1) W1 P1) :=
    isSubcx_block hW1 (hP1.trans (offSp_mono hB)) hAc hP1c
      fun w hw T hT ↦ mem_sup_left (hA1 w hw T hT)
  refine isSubcx_block hW2 (hP21.trans hP1) h1 hP2c fun w hw T hT ↦ ?_
  have : mulB B2 (bd χ w) T = (mulB B2 (bd χ w) T - mulB B1 (f w) T) + mulB B1 (f w) T := by
    abel
  rw [this]
  exact mem_sup_left (add_mem (mem_sup_left (hA2 w hw T hT))
    (mem_sup_right (apply_mem_map₂ _ (hfW w hw) (hP21 hT))))

theorem unitSp_subcx (χ : Fnl F α) : IsSubcx χ (unitSp : Submodule F (Ch F α)) := by
  intro T hT; rw [(unitSp_le_dsp hT).isHom.bd_zero]; exact zero_mem _

/-! ### Degree zero -/

theorem eq_smul_one_of_isHom_zero {z : Ch F α} (hz : IsHom 0 z) :
    z = z (fun _ ↦ none) • one := by
  funext m
  simp only [Pi.smul_apply, one, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · congr 1; funext i; exact h i
  · by_contra hne
    apply h
    have := hz m hne
    rw [deg, Finset.card_eq_zero] at this
    intro i
    by_contra hi
    have : i ∈ sel m := mem_sel.mpr hi
    simp_all

theorem exists_ev_eq_one {c : Fin 3 → F} (hc : c ≠ 0) : ∃ v : Fin 3 → F, ev c v = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  refine ⟨Pi.single a (c a)⁻¹, ?_⟩
  rw [ev, Finset.sum_eq_single a (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ a) h), Pi.single_eq_same, mul_inv_cancel₀ ha]

theorem vecAt_mem_pathCx {x : α} (v : Fin 3 → F) :
    ∀ L : List α, x ∈ L → vecAt x v ∈ (pathCx L : Submodule F (Ch F α))
  | [], h => absurd h List.not_mem_nil
  | y :: L, h => by
    rcases List.mem_cons.mp h with rfl | h
    · have := pathCx_single_le (F := F) x L
        (apply_mem_map₂ _ (vecAt_isDsp x v) (one_mem_pathCx L.tail))
      rwa [mulB_one_right (vecAt_isDsp x v).suppIn] at this
    · exact pathCx_tail_le y L (vecAt_mem_pathCx v L h)

/-- `H₀(P) = 0` as soon as one functional on the path is nonzero. -/
theorem exactRel_zero_pathCx (χ : Fnl F α) {L : List α} {x : α} (hx : x ∈ L)
    (hχ : χ x ≠ 0) : ExactRel χ (pathCx L) ⊥ 0 := by
  intro z _ hz _
  obtain ⟨v, hv⟩ := exists_ev_eq_one hχ
  refine ⟨z (fun _ ↦ none) • vecAt x v, smul_mem _ _ (vecAt_mem_pathCx v L hx), ?_⟩
  rw [map_smul, bd_vecAt, hv, one_smul, ← eq_smul_one_of_isHom_zero hz, sub_self]
  exact zero_mem _

theorem bound_six_pathCx (χ : Fnl F α) {L : List α} {x : α} (hx : x ∈ L)
    (hχ : χ x ≠ 0) {c : ℕ} (hc : c ≤ 6) : Bound χ (pathCx L) ⊥ c := by
  intro j hj
  obtain rfl : j = 0 := by omega
  exact exactRel_zero_pathCx χ hx hχ

/-! ### The tensor product with one position -/

theorem one_ne_zero' : (one : Ch F α) ≠ 0 := by
  intro h; have := congrFun h (fun _ ↦ none); simp [one] at this

/-- For a complex `Y` avoiding `x` with `χ_x ≠ 0`, the complex `Y + D_x ⊗ Y = P_{\{x\}} ⊗ Y`
satisfies `6μ ≥ 6μ(Y) + 6`: it is the cone of the identity of `Y` on a vector `d` with
`χ_x(d) = 1`, plus `ker χ_x ⊗ Y`. -/
theorem bound_tensor_single [CharP F 2] (χ : Fnl F α) {x : α} (hχ : χ x ≠ 0)
    {Y : Submodule F (Ch F α)} (hY : Y ≤ offSp {x}) (hYg : Graded Y) (hYc : IsSubcx χ Y)
    {c : ℕ} (hc : Bound χ Y ⊥ c) :
    Bound χ (Y ⊔ map₂ (mulB {x}) (dsp {x}) Y) ⊥ (c + 6) := by
  obtain ⟨v, hv⟩ := exists_ev_eq_one hχ
  set d : Ch F α := vecAt x v with hd_def
  have hd : d ∈ (dsp {x} : Submodule F (Ch F α)) := vecAt_isDsp x v
  have hbdd : bd χ d = one := by rw [hd_def, bd_vecAt, hv, one_smul]
  set Wd : Submodule F (Ch F α) := span F {d} with hWd_def
  set K : Submodule F (Ch F α) := dsp {x} ⊓ LinearMap.ker (bd χ) with hK_def
  have hWd : Wd ≤ dsp {x} := span_le.mpr (Set.singleton_subset_iff.mpr hd)
  have hK : K ≤ dsp {x} := inf_le_left
  have hsplit : (dsp {x} : Submodule F (Ch F α)) = Wd ⊔ K := by
    apply le_antisymm
    · intro w hw
      have hbw : bd χ w = ev (χ x) (coeffAt x w) • one := bd_isDsp_single χ hw
      have e : w = ev (χ x) (coeffAt x w) • d + (w - ev (χ x) (coeffAt x w) • d) := by abel
      rw [e]
      refine add_mem (mem_sup_left (smul_mem _ _ (subset_span rfl)))
        (mem_sup_right (mem_inf.mpr ⟨sub_mem hw (smul_mem _ _ hd), ?_⟩))
      rw [LinearMap.mem_ker, map_sub, map_smul, hbdd, hbw, sub_self]
    · exact sup_le hWd hK
  have hdisj : Disjoint K Wd := by
    rw [disjoint_def]
    intro w hwK hwd
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp hwd
    have : bd χ (t • d) = 0 := (mem_inf.mp hwK).2
    rw [map_smul, hbdd, smul_eq_zero] at this
    rcases this with rfl | h
    · exact zero_smul _ _
    · exact absurd h one_ne_zero'
  have hmapd : Wd.map (bd χ) = unitSp := by
    rw [hWd_def, map_span, Set.image_singleton, hbdd]; rfl
  -- the cone of the identity of `Y`
  have hcone := bound_coneSpC (χ := χ) (C := {x}) (B1 := ∅) (B2 := {x})
    (Finset.empty_subset _) subset_rfl (by simp) (W1 := unitSp) (W2 := Wd) (W1' := ⊥) (W2' := ⊥)
    unitSp_le_dsp hWd bot_le bot_le disjoint_bot_right disjoint_bot_right (bd χ)
    (disjoint_def.mpr fun w hwd hwk ↦ disjoint_def.mp hdisj w ⟨hWd hwd, hwk⟩ hwd) hmapd (P1 := Y) (P2 := Y) (A := ⊥) hY le_rfl hYg hYg graded_bot
    (isSubcx_bot χ)
    (fun w hw T _ ↦ by
      rw [(unitSp_le_dsp hw).isHom.bd_zero, map_zero, LinearMap.zero_apply]; exact zero_mem _)
    (fun w hw T hT ↦ by
      rw [bd_isDsp_single χ (hWd hw), map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, mulB_one_left (hY hT), mulB_one, sub_self]; exact zero_mem _)
    bot_le bot_le (bound_self χ Y (c + 6))
  rw [bot_sup_eq, map₂_unitSp] at hcone
  set E := Y ⊔ map₂ (mulB {x}) Wd Y with hE_def
  have hEg : Graded E := hYg.sup (graded_map₂ hWd hYg)
  have hEc : IsSubcx χ E := isSubcx_block hWd hY hYc hYc fun w hw T hT ↦ mem_sup_left (by
    rw [mulB_single_bd χ (hWd hw) (hY hT)]; exact smul_mem _ _ hT)
  have hblock := bound_blockSpC (χ := χ) (C := {x}) (B := {x}) subset_rfl (W := K) (W' := Wd)
    hK (hWd.trans (dsp_le_inSp _)) hdisj (P := Y) (P' := ⊥) (A := E) hY bot_le hYg hEg hEc
    (fun w hw T _ ↦ by
      rw [show bd χ w = 0 from (mem_inf.mp hw).2, map_zero, LinearMap.zero_apply]
      exact zero_mem _)
    (fun w _ T hT ↦ by rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _)
    (sup_le (le_comap_secCut_of_offSp (Finset.mem_singleton_self x) hY)
      (map₂_le_comap_secCut hWd (hY.trans (offSp_mono Finset.sdiff_subset))
        fun _ ↦ le_sup_of_le_left (map₂_le_map₂ le_rfl le_top))) hc
  have htot : Y ⊔ map₂ (mulB {x}) (dsp {x}) Y = E ⊔ map₂ (mulB {x}) K Y := by
    rw [hsplit, map₂_sup_left, hE_def, sup_assoc]
  rw [htot]
  have hEle : E ≤ E ⊔ map₂ (mulB {x}) K Y := le_sup_left
  simp only [Finset.card_singleton, mul_one] at hblock
  exact Bound.trans bot_le hEg (hEg.sup (graded_map₂ hK hYg)) hEle
    (hcone.mono (by omega)) hblock

end CompatibleDecompositions
end GraphPuzzles
