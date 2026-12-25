module

public import GraphPuzzles.CompatibleDecompositions.FaceLocal
public import GraphPuzzles.CompatibleDecompositions.Kunneth
public import GraphPuzzles.CompatibleDecompositions.Configs

@[expose] public section

/-!
# The complex `U` of allowed faces (Section 6)

`faceSp T F S` is the span over a field `F` of the wedges `⋀_{i ∈ I} p_i` of the allowed faces
with selected positions in `S`.  For `S = univ` it is the complex `U_F` of Section 6, and for a
component `C` of `Γ` it is the local chain space `𝒞_C` of Section 3.  It is graded and closed
under every contraction differential (every subset of a face is a face), and for a component
`C` disjoint from `S` it is the product `faceSp (C ∪ S) = 𝒞_C ⊗ faceSp S`
(`faceSp_union`).  Iterating and applying the Künneth lower bound gives
`6μ(U_F) ≥ Σ_C c_C` from local bounds `6μ(𝒞_C) ≥ c_C` (`bound_faceSp_univ`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Submodule

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

/-! ### Boundaries of wedges -/

section Wedge

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The contraction of a wedge deletes each factor in turn. -/
theorem wedge_bd_sum (χ : Fnl F α) (I : Finset α) (p : α → Palette) :
    bd χ (wedge I p) = ∑ t ∈ I, ev (χ t) (pc (p t)) • wedge (I.erase t) p := by
  induction I using Finset.induction_on with
  | empty =>
    rw [wedge_empty, bd_one, sum_empty]
  | insert x I hx ih =>
    have hsplit : wedge (F := F) (insert x I) p = mulB {x} (palAt x (p x)) (wedge I p) := by
      rw [wedge_split_single (mem_insert_self x I), erase_insert hx, wedge_singleton]
    have hoff : SuppOff {x} (wedge (F := F) I p) :=
      (wedge_isDsp I p).suppIn.suppOff (disjoint_singleton_left.mpr hx)
    rw [hsplit, bd_mulB χ (palAt_isDsp x _).suppIn hoff, palAt, bd_vecAt, map_smul,
      LinearMap.smul_apply, mulB_one_left hoff, ih, map_sum, sum_insert hx, erase_insert hx]
    congr 1
    refine sum_congr rfl fun t ht ↦ ?_
    have htx : t ≠ x := fun e ↦ hx (e ▸ ht)
    have hxI : x ∉ I.erase t := fun h ↦ hx (mem_of_mem_erase h)
    rw [map_smul, erase_insert_of_ne htx.symm]
    congr 1
    rw [wedge_split_single (mem_insert_self x _), erase_insert hxI, wedge_singleton, palAt]

/-- A span of wedges is graded. -/
theorem graded_span_wedges (Φ : Finset α → (α → Palette) → Prop) :
    Graded (span F {w | ∃ I p, Φ I p ∧ w = wedge I p} : Submodule F (Ch F α)) := by
  intro j w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, p, h, rfl⟩ := hx
    by_cases hj : j = I.card
    · subst hj; rw [(wedge_isDsp I p).isHom.hp_eq]; exact subset_span ⟨I, p, h, rfl⟩
    · rw [(wedge_isDsp I p).isHom.hp_of_ne hj]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ c hx

/-- A span of wedges of a family closed under deleting positions is a subcomplex. -/
theorem subcx_span_wedges (χ : Fnl F α) {Φ : Finset α → (α → Palette) → Prop}
    (hΦ : ∀ I p, Φ I p → ∀ t ∈ I, Φ (I.erase t) p) :
    IsSubcx χ (span F {w | ∃ I p, Φ I p ∧ w = wedge I p}) := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, p, h, rfl⟩ := hx
    rw [wedge_bd_sum]
    exact sum_mem fun t ht ↦ smul_mem _ _ (subset_span ⟨_, p, hΦ I p h t ht, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ c hx

theorem span_wedges_le_inSp {Φ : Finset α → (α → Palette) → Prop} {S : Finset α}
    (hΦ : ∀ I p, Φ I p → I ⊆ S) :
    (span F {w | ∃ I p, Φ I p ∧ w = wedge I p} : Submodule F (Ch F α)) ≤ inSp S := by
  rw [span_le]
  rintro _ ⟨I, p, h, rfl⟩
  exact (wedge_isDsp I p).suppIn.mono (hΦ I p h)

end Wedge

namespace TransitionSystem

variable (F : Type*) [Field F]

/-- The span of the wedges of the allowed faces with selected positions in `S`. -/
def faceSp (S : Finset E) : Submodule F (Ch F E) :=
  span F {w | ∃ I p, (I ⊆ S ∧ T.IsFace I p) ∧ w = wedge I p}

variable {T F}

theorem wedge_mem_faceSp {S I : Finset E} {p : E → Palette} (hIS : I ⊆ S) (h : T.IsFace I p) :
    wedge I p ∈ T.faceSp F S :=
  subset_span ⟨I, p, ⟨hIS, h⟩, rfl⟩

theorem faceSp_graded (S : Finset E) : Graded (T.faceSp F S) :=
  graded_span_wedges _

theorem faceSp_subcx (χ : Fnl F E) (S : Finset E) : IsSubcx χ (T.faceSp F S) :=
  subcx_span_wedges χ fun _ _ h _ _ ↦ ⟨(erase_subset _ _).trans h.1, h.2.erase _⟩

theorem faceSp_le_inSp (S : Finset E) : T.faceSp F S ≤ inSp S :=
  span_wedges_le_inSp fun _ _ h ↦ h.1

theorem faceSp_mono {S S' : Finset E} (h : S ⊆ S') : T.faceSp F S ≤ T.faceSp F S' := by
  rw [faceSp, span_le]
  rintro _ ⟨I, p, ⟨hI, hF⟩, rfl⟩
  exact wedge_mem_faceSp (hI.trans h) hF

theorem faceSp_empty : T.faceSp F ∅ = unitSp := by
  apply le_antisymm
  · rw [faceSp, span_le]
    rintro _ ⟨I, p, ⟨hI, -⟩, rfl⟩
    rw [subset_empty.mp hI, wedge_empty]
    exact subset_span rfl
  · rw [unitSp, span_le, Set.singleton_subset_iff]
    rw [← wedge_empty (F := F) (fun _ : E ↦ (⟨{0, 1}, by decide⟩ : Palette))]
    exact wedge_mem_faceSp subset_rfl (isFace_empty _)

/-- `faceSp (C ∪ S) = 𝒞_C ⊗ faceSp S` for a closed set `C` disjoint from `S`. -/
theorem faceSp_union {C S : Finset E} (hC : T.IsClosed C) (hCS : Disjoint C S) :
    T.faceSp F (C ∪ S) = map₂ (mulB C) (T.faceSp F C) (T.faceSp F S) := by
  apply le_antisymm
  · rw [faceSp, span_le]
    rintro _ ⟨I, p, ⟨hI, hF⟩, rfl⟩
    have e1 : wedge (F := F) I p = mulB (I ∩ C) (wedge (I ∩ C) p) (wedge (I \ C) p) := by
      rw [mulB_wedge (Finset.disjoint_left.mpr fun x hx hx' ↦
        (mem_sdiff.mp hx').2 (mem_inter.mp hx).2)]
      have : I ∩ C ∪ I \ C = I := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      rw [this]
      apply wedge_congr
      intro i _
      split_ifs <;> rfl
    have hoff : SuppOff C (wedge (F := F) (I \ C) p) :=
      (wedge_isDsp _ p).suppIn.suppOff (Finset.disjoint_left.mpr fun x hx hx' ↦
        (mem_sdiff.mp hx').2 hx)
    rw [e1, ← mulB_congr inter_subset_right (wedge_isDsp _ p).suppIn hoff]
    refine apply_mem_map₂ _ (wedge_mem_faceSp inter_subset_right (hF.subset inter_subset_left))
      (wedge_mem_faceSp ?_ (hF.subset sdiff_subset))
    intro x hx
    obtain ⟨hxI, hxC⟩ := mem_sdiff.mp hx
    rcases mem_union.mp (hI hxI) with h | h
    · exact absurd h hxC
    · exact h
  · rw [faceSp, faceSp, map₂_span_span, span_le]
    rintro _ ⟨_, ⟨J, p, ⟨hJ, hFJ⟩, rfl⟩, _, ⟨K, q, ⟨hK, hFK⟩, rfl⟩, rfl⟩
    have hKC : Disjoint K C := (hCS.mono_right hK).symm
    have hoff : SuppOff C (wedge (F := F) K q) := (wedge_isDsp _ q).suppIn.suppOff hKC.symm
    show mulB C (wedge J p) (wedge K q) ∈ _
    rw [mulB_congr hJ (wedge_isDsp _ p).suppIn hoff,
      mulB_wedge (hKC.symm.mono_left hJ)]
    exact wedge_mem_faceSp (union_subset_union hJ hK) (hFJ.union_closed hC hFK hJ hKC)

/-! ### The global bound from the local bounds -/

variable (T) in
/-- The components of `Γ`. -/
noncomputable def comps : Finset (Finset E) := univ.image T.comp

theorem mem_comps {C : Finset E} : C ∈ T.comps ↔ ∃ e, T.comp e = C := by
  simp [comps]

theorem disjoint_of_mem_comps {C C' : Finset E} (hC : C ∈ T.comps) (hC' : C' ∈ T.comps)
    (hne : C ≠ C') : Disjoint C C' := by
  obtain ⟨e, rfl⟩ := mem_comps.mp hC
  obtain ⟨e', rfl⟩ := mem_comps.mp hC'
  rw [Finset.disjoint_left]
  intro x hx hx'
  apply hne
  rw [← T.comp_eq_of_mem hx, ← T.comp_eq_of_mem hx']

theorem sup_comps_eq_univ : T.comps.sup id = (univ : Finset E) := by
  apply eq_univ_of_forall
  intro x
  exact mem_sup.mpr ⟨T.comp x, mem_comps.mpr ⟨x, rfl⟩, T.mem_comp_self x⟩

theorem isClosed_of_mem_comps {C : Finset E} (hC : C ∈ T.comps) : T.IsClosed C := by
  obtain ⟨e, rfl⟩ := mem_comps.mp hC
  exact isClosed_comp e

variable [CharP F 2]

/-- **Künneth over the components.**  Local bounds `6μ(𝒞_C) ≥ c_C` give
`6μ(faceSp (⋃ 𝒮)) ≥ Σ_{C ∈ 𝒮} c_C`. -/
theorem bound_faceSp_sup (χ : Fnl F E) (c : Finset E → ℕ)
    (hloc : ∀ C ∈ T.comps, Bound χ (T.faceSp F C) ⊥ (c C)) :
    ∀ 𝒮 ⊆ T.comps, Bound χ (T.faceSp F (𝒮.sup id)) ⊥ (∑ C ∈ 𝒮, c C) := by
  intro 𝒮
  induction 𝒮 using Finset.induction_on with
  | empty => intro _; simp only [sum_empty]; exact bound_zero χ _ _
  | insert C 𝒮 hC ih =>
    intro hsub
    have hCm : C ∈ T.comps := hsub (mem_insert_self C 𝒮)
    have hsub' : 𝒮 ⊆ T.comps := (subset_insert C 𝒮).trans hsub
    have hdisj : Disjoint C (𝒮.sup id) := by
      rw [Finset.disjoint_sup_right]
      intro C' hC'
      exact disjoint_of_mem_comps hCm (hsub' hC') (fun h ↦ hC (h ▸ hC'))
    rw [sup_insert, id, sum_insert hC]
    change Bound χ (T.faceSp F (C ∪ 𝒮.sup id)) ⊥ _
    rw [faceSp_union (isClosed_of_mem_comps hCm) hdisj]
    exact bound_tensor χ (faceSp_le_inSp C)
      ((faceSp_le_inSp _).trans (fun _ hT ↦ SuppIn.suppOff hdisj hT))
      (faceSp_graded C) (faceSp_graded _) (faceSp_subcx χ C) (faceSp_subcx χ _)
      (hloc C hCm) (ih hsub')

/-- `6μ(U_F) ≥ Σ_C c_C` over all components of `Γ`. -/
theorem bound_faceSp_univ (χ : Fnl F E) (c : Finset E → ℕ)
    (hloc : ∀ C ∈ T.comps, Bound χ (T.faceSp F C) ⊥ (c C)) :
    Bound χ (T.faceSp F univ) ⊥ (∑ C ∈ T.comps, c C) := by
  have := bound_faceSp_sup χ c hloc T.comps subset_rfl
  rwa [sup_comps_eq_univ] at this

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
