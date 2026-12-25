module

public import GraphPuzzles.GoldenIdentity.Basic
public import GraphPuzzles.Planarity.Contract
public import GraphPuzzles.FlowPolynomial.Flows

@[expose] public section

/-!
# Rotation systems under relabelling, deletion and contraction

The planarity lane proves that planarity is preserved by relabelling, deletion and contraction,
as existential statements.  For the golden identity we need to know the rotation of the new graph
away from the deleted or contracted edge, so we redo the constructions at the level of rotation
systems:

* `transportRot R ρ` carries a rotation system along a flowpoly relabelling `R` (an edge
  bijection with orientation changes and a vertex map injective on ends);
* `deleteRot ρ f` is the rotation of `deleteEdge G f` (splice out the two darts of `f`);
* `contractRot ρ f hf` is the rotation of flowpoly's `contractEdge G f` (merge the rotations at
  the ends of `f`; planarity through the dual map, Mohar–Thomassen §3.3, following
  `Planarity.IsPlanar.contract`).

All three preserve planarity of the map (`IsPlanarMap rot endFlip`), and the new rotation agrees
with the old one at darts not at an end of the edge.
-/

namespace GraphPuzzles.GoldenIdentity

open GraphPuzzles LoopMultigraph FlowPolynomial Planarity Equiv

set_option linter.unusedSectionVars false

/-! ### Transport along a relabelling -/

section Transport

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
  [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
  {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂}

/-- The bijection of darts of a relabelling. -/
def relabelDart (R : Relabel G₁ G₂) : HalfEdge E₁ ≃ HalfEdge E₂ where
  toFun h := (R.edge h.1, if R.flip h.1 then Fin.rev h.2 else h.2)
  invFun h := (R.edge.symm h.1, if R.flip (R.edge.symm h.1) then Fin.rev h.2 else h.2)
  left_inv h := by
    rcases h with ⟨e, i⟩
    by_cases hf : R.flip e <;> simp [hf]
  right_inv h := by
    rcases h with ⟨e, i⟩
    by_cases hf : R.flip (R.edge.symm e) <;> simp [hf]

@[simp] theorem relabelDart_apply (R : Relabel G₁ G₂) (h : HalfEdge E₁) :
    relabelDart R h = (R.edge h.1, if R.flip h.1 then Fin.rev h.2 else h.2) := rfl

theorem vertex_relabelDart (R : Relabel G₁ G₂) (h : HalfEdge E₁) :
    G₂.vertex (relabelDart R h) = R.vert (G₁.vertex h) := by
  rcases h with ⟨e, i⟩
  change G₂.endAt (R.edge e) _ = _
  rw [R.endAt_edge]
  by_cases hf : R.flip e <;> simp [hf, LoopMultigraph.vertex]

theorem relabelDart_endFlip (R : Relabel G₁ G₂) (h : HalfEdge E₁) :
    relabelDart R (endFlip E₁ h) = endFlip E₂ (relabelDart R h) := by
  rcases h with ⟨e, i⟩
  by_cases hf : R.flip e <;> simp [hf]

/-- Transport of a rotation system along a relabelling. -/
def transportRot (R : Relabel G₁ G₂) (ρ : RotationSystem G₁) : RotationSystem G₂ where
  rot := (relabelDart R).permCongr ρ.rot
  vertex_rot h := by
    simp only [permCongr_apply]
    rw [vertex_relabelDart, ρ.vertex_rot, ← vertex_relabelDart, apply_symm_apply]
  sameCycle h h' hh := by
    have hk : G₁.vertex ((relabelDart R).symm h) = G₁.vertex ((relabelDart R).symm h') := by
      have := hh
      rw [← apply_symm_apply (relabelDart R) h, ← apply_symm_apply (relabelDart R) h',
        vertex_relabelDart, vertex_relabelDart] at this
      exact R.inj _ _ _ _ this
    have := (sameCycle_permCongr_iff (relabelDart R) ρ.rot _ _).mpr (ρ.sameCycle _ _ hk)
    simpa using this

theorem transportRot_apply (R : Relabel G₁ G₂) (ρ : RotationSystem G₁) (h : HalfEdge E₁) :
    (transportRot R ρ).rot (relabelDart R h) = relabelDart R (ρ.rot h) := by
  change (relabelDart R).permCongr ρ.rot (relabelDart R h) = _
  rw [permCongr_apply, symm_apply_apply]

theorem isPlanarMap_transportRot (R : Relabel G₁ G₂) {ρ : RotationSystem G₁}
    (hρ : IsPlanarMap ρ.rot (endFlip E₁)) :
    IsPlanarMap (transportRot R ρ).rot (endFlip E₂) := by
  have hflip : endFlip E₂ = (relabelDart R).permCongr (endFlip E₁) := by
    refine Equiv.ext fun h ↦ ?_
    simp only [permCongr_apply]
    rw [relabelDart_endFlip, apply_symm_apply]
  change IsPlanarMap ((relabelDart R).permCongr ρ.rot) _
  rw [hflip, isPlanarMap_permCongr_iff]
  exact hρ

end Transport

/-! ### Deletion -/

section Delete

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- A dart of `G - f` as a dart of `G`. -/
def liftDart (f : E) (h : HalfEdge {x // x ≠ f}) : HalfEdge E := (h.1.1, h.2)

theorem liftDart_injective (f : E) : Function.Injective (liftDart f) := by
  rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ h
  simp only [liftDart, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem liftDart_endFlip (f : E) (h : HalfEdge {x // x ≠ f}) :
    liftDart f (endFlip _ h) = endFlip E (liftDart f h) := rfl

/-- The darts off `f`. -/
def offDartEquiv (f : E) : HalfEdge {x // x ≠ f} ≃ {h : HalfEdge E // h.1 ≠ f} where
  toFun h := ⟨(h.1.1, h.2), h.1.2⟩
  invFun h := (⟨h.1.1, h.2⟩, h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem fst_ne_iff (f : E) (z : HalfEdge E) : z.1 ≠ f ↔ z ≠ (f, 0) ∧ z ≠ (f, 1) := by
  rcases z with ⟨g, j⟩
  constructor
  · intro h; exact ⟨fun h' ↦ h (congrArg Prod.fst h'), fun h' ↦ h (congrArg Prod.fst h')⟩
  · rintro ⟨h1, h2⟩ rfl
    fin_cases j
    · exact h1 rfl
    · exact h2 rfl

theorem f0_ne_f1 (f : E) : ((f, 0) : HalfEdge E) ≠ (f, 1) := by
  simp [Prod.ext_iff]

/-- A permutation fixing `(f,0)` and `(f,1)` preserves the darts off `f`. -/
theorem off_invariant (f : E) (π : Perm (HalfEdge E)) (h0 : π (f, 0) = (f, 0))
    (h1 : π (f, 1) = (f, 1)) (z : HalfEdge E) : (π z).1 ≠ f ↔ z.1 ≠ f := by
  rw [fst_ne_iff, fst_ne_iff]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun h ↦ a (h ▸ h0), fun h ↦ b (h ▸ h1)⟩
  · rintro ⟨a, b⟩
    exact ⟨fun h ↦ a (π.injective (h.trans h0.symm)), fun h ↦ b (π.injective (h.trans h1.symm))⟩

/-- Build a rotation system of a graph on the darts off `f` from a permutation `π` of the darts
of `G` that fixes the darts of `f`. -/
def offRot (f : E) (π : Perm (HalfEdge E)) (h0 : π (f, 0) = (f, 0)) (h1 : π (f, 1) = (f, 1)) :
    Perm (HalfEdge {x // x ≠ f}) :=
  (offDartEquiv f).symm.permCongr (π.subtypePerm (off_invariant f π h0 h1))

theorem liftDart_offRot (f : E) (π : Perm (HalfEdge E)) (h0 : π (f, 0) = (f, 0))
    (h1 : π (f, 1) = (f, 1)) (h : HalfEdge {x // x ≠ f}) :
    liftDart f (offRot f π h0 h1 h) = π (liftDart f h) := rfl

theorem sameCycle_offRot (f : E) (π : Perm (HalfEdge E)) (h0 : π (f, 0) = (f, 0))
    (h1 : π (f, 1) = (f, 1)) {h h' : HalfEdge {x // x ≠ f}}
    (hh : π.SameCycle (liftDart f h) (liftDart f h')) : (offRot f π h0 h1).SameCycle h h' := by
  have h2 : (π.subtypePerm (off_invariant f π h0 h1)).SameCycle (offDartEquiv f h)
      (offDartEquiv f h') := by
    rw [Perm.sameCycle_subtypePerm]; exact hh
  have := (sameCycle_permCongr_iff (offDartEquiv f).symm _ _ _).mpr h2
  rwa [symm_apply_apply, symm_apply_apply] at this

theorem isPlanarMap_offRot (f : E) {π : Perm (HalfEdge E)} (h0 : π (f, 0) = (f, 0))
    (h1 : π (f, 1) = (f, 1)) (hp : IsPlanarMap π (endFlip E)) :
    IsPlanarMap (offRot f π h0 h1) (endFlip _) := by
  classical
  have hαS : ∀ z : HalfEdge E, (endFlip E z).1 ≠ f ↔ z.1 ≠ f := fun _ ↦ Iff.rfl
  have hres := ((isPlanarMap_iff_restrict (S := fun z : HalfEdge E ↦ z.1 ≠ f) endFlip_endFlip
    (off_invariant f π h0 h1) hαS).mp hp).1
  have hflip : endFlip {x // x ≠ f} =
      (offDartEquiv f).symm.permCongr ((endFlip E).subtypePerm hαS) := by
    refine Equiv.ext fun h ↦ ?_
    rfl
  unfold offRot
  rw [hflip, isPlanarMap_permCongr_iff]
  exact hres

/-- The spliced rotation used for deletion. -/
def delPerm (ρ : RotationSystem G) (f : E) : Perm (HalfEdge E) :=
  spliceList ρ.rot [(f, 0), (f, 1)]

theorem delPerm_fix0 (ρ : RotationSystem G) (f : E) : delPerm ρ f (f, 0) = (f, 0) :=
  spliceList_apply_mem _ _ _ (by simp)

theorem delPerm_fix1 (ρ : RotationSystem G) (f : E) : delPerm ρ f (f, 1) = (f, 1) :=
  spliceList_apply_mem _ _ _ (by simp)

/-- The rotation system of `G - f`. -/
def deleteRot (ρ : RotationSystem G) (f : E) : RotationSystem (FlowPolynomial.deleteEdge G f) where
  rot := offRot f (delPerm ρ f) (delPerm_fix0 ρ f) (delPerm_fix1 ρ f)
  vertex_rot h := by
    change G.vertex (liftDart f (offRot f (delPerm ρ f) (delPerm_fix0 ρ f) (delPerm_fix1 ρ f) h)) =
      G.vertex (liftDart f h)
    rw [liftDart_offRot]
    exact spliceList_invariant ρ.rot _ G.vertex ρ.vertex_rot _
  sameCycle h h' hh := by
    apply sameCycle_offRot
    have hu : liftDart f h ∉ [(f, 0), (f, 1)] := by
      have := (fst_ne_iff f (liftDart f h)).mp h.1.2
      simp [this.1, this.2]
    have hw : liftDart f h' ∉ [(f, 0), (f, 1)] := by
      have := (fst_ne_iff f (liftDart f h')).mp h'.1.2
      simp [this.1, this.2]
    unfold delPerm
    rw [sameCycle_spliceList_iff _ _ hu hw]
    exact ρ.sameCycle _ _ hh

theorem liftDart_deleteRot (ρ : RotationSystem G) (f : E) (h : HalfEdge {x // x ≠ f}) :
    liftDart f ((deleteRot ρ f).rot h) = delPerm ρ f (liftDart f h) := rfl

/-- Away from `f`, the rotation of `G - f` is the rotation of `G`. -/
theorem deleteRot_apply (ρ : RotationSystem G) (f : E) (h : HalfEdge {x // x ≠ f})
    (hne : (ρ.rot (liftDart f h)).1 ≠ f) :
    liftDart f ((deleteRot ρ f).rot h) = ρ.rot (liftDart f h) := by
  rw [liftDart_deleteRot]
  have hz := (fst_ne_iff f (liftDart f h)).mp h.1.2
  have hr := (fst_ne_iff f _).mp hne
  change splice (splice ρ.rot (f, 0)) (f, 1) (liftDart f h) = _
  rw [splice_splice_apply _ (f0_ne_f1 f) hz.1 hz.2]
  simp [hr.1, hr.2]

theorem isPlanarMap_deleteRot {ρ : RotationSystem G} (hρ : IsPlanarMap ρ.rot (endFlip E))
    (f : E) : IsPlanarMap (deleteRot ρ f).rot (endFlip _) :=
  isPlanarMap_offRot f (delPerm_fix0 ρ f) (delPerm_fix1 ρ f)
    (isPlanarMap_spliceList endFlip_endFlip hρ _)

end Delete

/-! ### Contraction -/

section Contract

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- The merged rotation used for contraction: `ρ * (f₀ f₁)` with the darts of `f` spliced out. -/
def conPerm (ρ : RotationSystem G) (f : E) : Perm (HalfEdge E) :=
  spliceList (ρ.rot * swap ((f, 0) : HalfEdge E) (f, 1)) [(f, 0), (f, 1)]

theorem conPerm_fix0 (ρ : RotationSystem G) (f : E) : conPerm ρ f (f, 0) = (f, 0) :=
  spliceList_apply_mem _ _ _ (by simp)

theorem conPerm_fix1 (ρ : RotationSystem G) (f : E) : conPerm ρ f (f, 1) = (f, 1) :=
  spliceList_apply_mem _ _ _ (by simp)

theorem contractVertex_vertex_mul_swap (ρ : RotationSystem G) (f : E)
    (hf : G.endAt f 0 ≠ G.endAt f 1) (z : HalfEdge E) :
    contractVertex G f (G.vertex ((ρ.rot * swap ((f, 0) : HalfEdge E) (f, 1)) z)) =
      contractVertex G f (G.vertex z) := by
  have hb : contractVertex G f (G.endAt f 1) = G.endAt f 1 := by
    unfold contractVertex; rw [ite_eq_right (Ne.symm hf)]
  have ha : contractVertex G f (G.endAt f 0) = G.endAt f 1 := by
    unfold contractVertex; rw [ite_eq_left rfl]
  by_cases h0 : z = (f, 0)
  · subst h0
    simp only [Perm.mul_apply, swap_apply_left]
    rw [ρ.vertex_rot]
    exact hb.trans ha.symm
  by_cases h1 : z = (f, 1)
  · subst h1
    simp only [Perm.mul_apply, swap_apply_right]
    rw [ρ.vertex_rot]
    exact ha.trans hb.symm
  simp only [Perm.mul_apply, swap_apply_of_ne_of_ne h0 h1]
  rw [ρ.vertex_rot]

/-- The rotation system of flowpoly's contraction `G / f` (vertex type kept, the end `0` of `f`
becomes isolated). -/
def contractRot (ρ : RotationSystem G) (f : E) (hf : G.endAt f 0 ≠ G.endAt f 1) :
    RotationSystem (FlowPolynomial.contractEdge G f) where
  rot := offRot f (conPerm ρ f) (conPerm_fix0 ρ f) (conPerm_fix1 ρ f)
  vertex_rot h := by
    change contractVertex G f (G.vertex (liftDart f
      (offRot f (conPerm ρ f) (conPerm_fix0 ρ f) (conPerm_fix1 ρ f) h))) =
      contractVertex G f (G.vertex (liftDart f h))
    rw [liftDart_offRot]
    exact spliceList_invariant _ _ (fun z ↦ contractVertex G f (G.vertex z))
      (contractVertex_vertex_mul_swap ρ f hf) _
  sameCycle h h' hh := by
    apply sameCycle_offRot
    have hu : liftDart f h ∉ [(f, 0), (f, 1)] := by
      have := (fst_ne_iff f (liftDart f h)).mp h.1.2
      simp [this.1, this.2]
    have hw : liftDart f h' ∉ [(f, 0), (f, 1)] := by
      have := (fst_ne_iff f (liftDart f h')).mp h'.1.2
      simp [this.1, this.2]
    have hnab : ¬ ρ.rot.SameCycle (f, 0) (f, 1) := by
      rw [ρ.sameCycle_iff]; exact hf
    unfold conPerm
    rw [sameCycle_spliceList_iff _ _ hu hw, sameCycle_mul_swap_iff _ hnab]
    have hh' : contractVertex G f (G.vertex (liftDart f h)) =
        contractVertex G f (G.vertex (liftDart f h')) := hh
    have key : ∀ y y' : V, contractVertex G f y = contractVertex G f y' →
        y = y' ∨ (y = G.endAt f 0 ∧ y' = G.endAt f 1) ∨ (y = G.endAt f 1 ∧ y' = G.endAt f 0) := by
      intro y y' hy
      unfold contractVertex at hy
      by_cases h1 : y = G.endAt f 0 <;> by_cases h2 : y' = G.endAt f 0 <;>
        simp only [h1, h2, ite_true, ite_false] at hy
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (Or.inl ⟨h1, hy.symm⟩)
      · exact Or.inr (Or.inr ⟨hy, h2⟩)
      · exact Or.inl hy
    rcases key _ _ hh' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ((ρ.sameCycle_iff _ _).mpr h1)
    · exact Or.inr (Or.inl ⟨(ρ.sameCycle_iff _ _).mpr h1, (ρ.sameCycle_iff _ _).mpr h2⟩)
    · exact Or.inr (Or.inr ⟨(ρ.sameCycle_iff _ _).mpr h1, (ρ.sameCycle_iff _ _).mpr h2⟩)

theorem liftDart_contractRot (ρ : RotationSystem G) (f : E) (hf : G.endAt f 0 ≠ G.endAt f 1)
    (h : HalfEdge {x // x ≠ f}) :
    liftDart f ((contractRot ρ f hf).rot h) = conPerm ρ f (liftDart f h) := rfl

/-- Away from the ends of `f`, the rotation of `G / f` is the rotation of `G`. -/
theorem contractRot_apply (ρ : RotationSystem G) (f : E) (hf : G.endAt f 0 ≠ G.endAt f 1)
    (h : HalfEdge {x // x ≠ f}) (h0 : G.vertex (liftDart f h) ≠ G.endAt f 0)
    (h1 : G.vertex (liftDart f h) ≠ G.endAt f 1) :
    liftDart f ((contractRot ρ f hf).rot h) = ρ.rot (liftDart f h) := by
  rw [liftDart_contractRot]
  have hz := (fst_ne_iff f (liftDart f h)).mp h.1.2
  set z := liftDart f h
  have hτ : (ρ.rot * swap ((f, 0) : HalfEdge E) (f, 1)) z = ρ.rot z := by
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne hz.1 hz.2]
  have hr0 : ρ.rot z ≠ (f, 0) := fun h ↦ h0 (by rw [← ρ.vertex_rot z, h]; rfl)
  have hr1 : ρ.rot z ≠ (f, 1) := fun h ↦ h1 (by rw [← ρ.vertex_rot z, h]; rfl)
  change splice (splice (ρ.rot * swap ((f, 0) : HalfEdge E) (f, 1)) (f, 0)) (f, 1) z = _
  rw [splice_splice_apply _ (f0_ne_f1 f) hz.1 hz.2, hτ]
  simp [hr0, hr1]

theorem isPlanarMap_contractRot {ρ : RotationSystem G} (hρ : IsPlanarMap ρ.rot (endFlip E))
    (f : E) (hf : G.endAt f 0 ≠ G.endAt f 1) :
    IsPlanarMap (contractRot ρ f hf).rot (endFlip _) := by
  classical
  set σ := ρ.rot
  set α := endFlip E
  set a : HalfEdge E := (f, 0)
  set b : HalfEdge E := (f, 1)
  have hab : a ≠ b := f0_ne_f1 f
  have hαa : α a = b := rfl
  have hαb : α b = a := rfl
  set ψ := splice (splice (σ * α) a) b
  set σc := ψ * α
  have hψ : IsPlanarMap ψ α :=
    isPlanarMap_splice endFlip_endFlip
      (isPlanarMap_splice endFlip_endFlip ((isPlanarMap_dual_iff endFlip_endFlip).mpr hρ) a) b
  have hσc : IsPlanarMap σc α := (isPlanarMap_dual_iff endFlip_endFlip).mpr hψ
  set τ := σ * swap a b
  have hSab : ∀ z : HalfEdge E, z.1 ≠ f ↔ z ≠ a ∧ z ≠ b := fun z ↦ fst_ne_iff f z
  have hφτ : ∀ z : HalfEdge E, z.1 ≠ f → (σ * α) (α z) = τ z := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hSab z).mp hz
    simp [τ, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, α]
  have hφτa : (σ * α) a = τ a := by simp [τ, Perm.mul_apply, α, a, b]
  have hφτb : (σ * α) b = τ b := by simp [τ, Perm.mul_apply, α, a, b]
  have hφτab : ∀ w, (w = a ∨ w = b) → (σ * α) w = τ w := by
    rintro w (rfl | rfl)
    · exact hφτa
    · exact hφτb
  have hagree : ∀ z : HalfEdge E, z.1 ≠ f → σc z = conPerm ρ f z := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hSab z).mp hz
    have h3 : α z ≠ a := fun h ↦ h2 (by rw [← endFlip_endFlip z]; exact congrArg α h)
    have h4 : α z ≠ b := fun h ↦ h1 (by rw [← endFlip_endFlip z]; exact congrArg α h)
    change splice (splice (σ * α) a) b (α z) = splice (splice τ a) b z
    rw [splice_splice_apply _ hab h3 h4, splice_splice_apply _ hab h1 h2, hφτ z hz]
    by_cases k1 : τ z ≠ a ∧ τ z ≠ b
    · simp [k1]
    · have k1' : τ z = a ∨ τ z = b := by tauto
      rw [hφτab _ k1']
      by_cases k2 : τ (τ z) ≠ a ∧ τ (τ z) ≠ b
      · simp [k1, k2]
      · have k2' : τ (τ z) = a ∨ τ (τ z) = b := by tauto
        simp only [k1, k2, ite_false]
        rw [hφτab _ k2']
  have hσca : σc a = b := by
    change ψ (α a) = b
    rw [hαa]; exact splice_splice_apply_right _ a b
  have hσcb : σc b = a := by
    change ψ (α b) = a
    rw [hαb]; exact splice_splice_apply_left _ hab
  have hσcS : ∀ z : HalfEdge E, (σc z).1 ≠ f ↔ z.1 ≠ f := by
    intro z
    rw [hSab, hSab]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ h2 (h ▸ hσca), fun h ↦ h1 (h ▸ hσcb)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ h2 (σc.injective (h.trans hσcb.symm)),
        fun h ↦ h1 (σc.injective (h.trans hσca.symm))⟩
  have hαS : ∀ z : HalfEdge E, (α z).1 ≠ f ↔ z.1 ≠ f := fun _ ↦ Iff.rfl
  have hres := ((isPlanarMap_iff_restrict (S := fun z : HalfEdge E ↦ z.1 ≠ f) endFlip_endFlip
    hσcS hαS).mp hσc).1
  have heq : σc.subtypePerm hσcS =
      (conPerm ρ f).subtypePerm (p := fun z : HalfEdge E ↦ z.1 ≠ f)
        (off_invariant f _ (conPerm_fix0 ρ f) (conPerm_fix1 ρ f)) := by
    refine Equiv.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
    simp [hagree z hz]
  rw [heq] at hres
  have hflip : endFlip {x // x ≠ f} =
      (offDartEquiv f).symm.permCongr ((endFlip E).subtypePerm hαS) := by
    refine Equiv.ext fun h ↦ ?_
    rfl
  change IsPlanarMap (offRot f (conPerm ρ f) (conPerm_fix0 ρ f) (conPerm_fix1 ρ f)) _
  unfold offRot
  rw [hflip, isPlanarMap_permCongr_iff]
  exact hres

end Contract

end GraphPuzzles.GoldenIdentity
