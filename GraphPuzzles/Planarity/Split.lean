module

public import GraphPuzzles.Planarity.Minor

@[expose] public section

/-!
# Vertex splitting

The inverse of contracting an edge `e = xy`: if the contracted multigraph `G / e` has a planar
rotation system in which the half-edges coming from `x` form one interval of the rotation at the
merged vertex (and those from `y` the complementary interval), then `G` is planar.  In the dual
map this is the insertion of the dual edge `e*` through the face of `G / e` dual to the merged
vertex (Mohar–Thomassen, §3.2, contraction and splitting as dual operations).

We also record that a permutation of half-edges preserving vertices, with as many cycles as there
are non-isolated vertices, is already a rotation system (`sameCycle_of_numCycles_le`), and that
exchanging two parallel edges transports a planar rotation system (`RotationSystem.conj`).
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A permutation of the half-edges that preserves vertices and has at most as many cycles as
there are non-isolated vertices permutes the half-edges at every vertex cyclically. -/
theorem sameCycle_of_numCycles_le {G : LoopMultigraph V E} (σ : Perm (HalfEdge E))
    (hσ : ∀ h, G.vertex (σ h) = G.vertex h)
    (hc : numCycles σ + numIsolated G ≤ Fintype.card V) {h h' : HalfEdge E}
    (hh : G.vertex h = G.vertex h') : σ.SameCycle h h' := by
  classical
  have hstep : ∀ {a b : HalfEdge E}, σ.SameCycle a b → G.vertex a = G.vertex b := fun hab ↦
    SameCycle.of_steps (R := fun a b ↦ G.vertex a = G.vertex b)
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ (fun z ↦ (hσ z).symm) hab
  let f : Quotient (Perm.SameCycle.setoid σ) → {w // ¬ IsIsolated G w} :=
    Quotient.lift (fun h ↦ ⟨G.vertex h, fun hw ↦ hw h rfl⟩)
      (fun a b hab ↦ Subtype.ext (hstep hab))
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    unfold IsIsolated at hw
    push Not at hw
    obtain ⟨h, rfl⟩ := hw
    exact ⟨Quotient.mk _ h, rfl⟩
  have h1 : Nat.card {w // ¬ IsIsolated G w} + numIsolated G = Fintype.card V := by
    unfold numIsolated
    rw [add_comm, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_eq_fintype_card]
  have hcard : Nat.card (Quotient (Perm.SameCycle.setoid σ)) ≤
      Nat.card {w // ¬ IsIsolated G w} := by
    unfold numCycles at hc; omega
  have hbij := hsurj.bijective_of_nat_card_le hcard
  exact Quotient.exact (hbij.1 (a₁ := Quotient.mk _ h) (a₂ := Quotient.mk _ h') (Subtype.ext hh))

theorem numCycles_of_forall_sameCycle {D : Type*} [Finite D] (π : Perm D) (x : D)
    (h : ∀ y, π.SameCycle x y) : numCycles π = 1 := by
  unfold numCycles
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨Quotient.mk _ x⟩⟩
  induction a using Quotient.inductionOn with | h a => ?_
  induction b using Quotient.inductionOn with | h b => ?_
  exact Quotient.sound ((h a).symm.trans (h b))

/-! ### Conjugating a rotation system -/

/-- Transport of a rotation system along a permutation of half-edges that preserves vertices and
commutes with the end reversal (for instance, the exchange of two parallel edges). -/
def RotationSystem.conj {G : LoopMultigraph V E} (ρ : RotationSystem G) (θ : Perm (HalfEdge E))
    (hθ : ∀ h, G.vertex (θ h) = G.vertex h) : RotationSystem G where
  rot := θ.permCongr ρ.rot
  vertex_rot h := by
    simp only [Equiv.permCongr_apply, hθ, ρ.vertex_rot]
    rw [← hθ (θ.symm h), apply_symm_apply]
  sameCycle h h' hh := by
    have key := (sameCycle_permCongr_iff θ ρ.rot (θ.symm h) (θ.symm h')).mpr
      (ρ.sameCycle _ _ (by rw [← hθ (θ.symm h), ← hθ (θ.symm h'), apply_symm_apply,
        apply_symm_apply, hh]))
    simpa using key

theorem RotationSystem.conj_rot_apply {G : LoopMultigraph V E} (ρ : RotationSystem G)
    (θ : Perm (HalfEdge E)) (hθ : ∀ h, G.vertex (θ h) = G.vertex h) (h : HalfEdge E) :
    (ρ.conj θ hθ).rot (θ h) = θ (ρ.rot h) := by
  simp [RotationSystem.conj]

theorem RotationSystem.isPlanarMap_conj {G : LoopMultigraph V E} {ρ : RotationSystem G}
    (hρ : IsPlanarMap ρ.rot (endFlip E)) (θ : Perm (HalfEdge E))
    (hθ : ∀ h, G.vertex (θ h) = G.vertex h) (hθα : ∀ h, θ (endFlip E h) = endFlip E (θ h)) :
    IsPlanarMap (ρ.conj θ hθ).rot (endFlip E) := by
  have hα : θ.permCongr (endFlip E) = endFlip E := by
    refine Equiv.ext fun h ↦ ?_
    simp only [Equiv.permCongr_apply]
    rw [hθα, apply_symm_apply]
  change IsPlanarMap (θ.permCongr ρ.rot) (endFlip E)
  rw [← hα, isPlanarMap_permCongr_iff]
  exact hρ

/-! ### Splitting the merged vertex of a contraction -/

section Split

variable (G : LoopMultigraph V E) (e : E) (i : Fin 2)
  (he : G.endAt e i ≠ G.endAt e (Fin.rev i))

/-- A half-edge of `G / e` as a half-edge of `G`. -/
def liftDart (h : HalfEdge {f // f ≠ e}) : HalfEdge E := (h.1.1, h.2)

variable {G e i he}

theorem contract_vertex (h : HalfEdge {f // f ≠ e}) :
    (contract G e i he).vertex h = mergeVertex he (G.vertex (liftDart e h)) := rfl

/-- **Vertex splitting.** Let `ρ` be a planar rotation system of `G / e`.  If, at the merged
vertex, the half-edges from the end `rev i` of `e` follow each other in the rotation, except for
one change `u ↦ ρ u` from `rev i` to `i` and one change `w ↦ ρ w` back, then `G` is planar. -/
theorem isPlanar_of_split (ρ : RotationSystem (contract G e i he))
    (hρ : IsPlanarMap ρ.rot (endFlip _)) (u w : HalfEdge {f // f ≠ e})
    (hu : G.vertex (liftDart e u) = G.endAt e (Fin.rev i))
    (hu' : G.vertex (liftDart e (ρ.rot u)) = G.endAt e i)
    (hw : G.vertex (liftDart e w) = G.endAt e i)
    (hw' : G.vertex (liftDart e (ρ.rot w)) = G.endAt e (Fin.rev i))
    (hother : ∀ h, h ≠ u → h ≠ w →
      G.vertex (liftDart e (ρ.rot h)) = G.vertex (liftDart e h)) :
    IsPlanar G := by
  classical
  set x := G.endAt e i with hx
  set y := G.endAt e (Fin.rev i) with hy
  set α := endFlip E with hα
  let S : HalfEdge E → Prop := fun h ↦ h.1 ≠ e
  have hαS : ∀ h, S (α h) ↔ S h := fun h ↦ Iff.rfl
  let ε : HalfEdge {f // f ≠ e} ≃ {h : HalfEdge E // S h} :=
    { toFun := fun h ↦ ⟨(h.1.1, h.2), h.1.2⟩
      invFun := fun h ↦ (⟨h.1.1, h.2⟩, h.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let τ₂ : Perm {h : HalfEdge E // ¬ S h} :=
    α.subtypePerm (p := fun h ↦ ¬ S h) fun h ↦ not_congr (hαS h)
  set σt : Perm (HalfEdge E) := Perm.subtypeCongr (ε.permCongr ρ.rot) τ₂ with hσt
  set a : HalfEdge E := (e, i) with ha
  set b : HalfEdge E := (e, Fin.rev i) with hb
  have hab : a ≠ b := by
    simp only [a, b, ne_eq, Prod.mk.injEq, true_and]
    fin_cases i <;> decide
  have hSa : ¬ S a := fun h ↦ h rfl
  have hSb : ¬ S b := fun h ↦ h rfl
  have hαa : α a = b := rfl
  have hαb : α b = a := by simp [α, a, b]
  have hσtS : ∀ (h : HalfEdge E) (hh : S h), σt h = liftDart e (ρ.rot (ε.symm ⟨h, hh⟩)) := by
    intro h hh
    simp [σt, Perm.subtypeCongr.left_apply _ _ hh, ε, liftDart]
  have hσtN : ∀ (h : HalfEdge E), ¬ S h → σt h = α h := by
    intro h hh
    simp [σt, Perm.subtypeCongr.right_apply _ _ hh, τ₂]
  have hσta : σt a = b := by rw [hσtN a hSa, hαa]
  have hσtb : σt b = a := by rw [hσtN b hSb, hαb]
  have hlift : ∀ h, liftDart e h = (ε h).1 := fun h ↦ rfl
  have hσtl : ∀ h, σt (liftDart e h) = liftDart e (ρ.rot h) := by
    intro h
    rw [hσtS _ (h.1.2)]
    rfl
  have hSl : ∀ h, S (liftDart e h) := fun h ↦ h.1.2
  set lu := liftDart e u
  set lw := liftDart e w
  have hxy : x ≠ y := he
  have hlulw : lu ≠ lw := by
    intro h; apply hxy; rw [← hw, ← hu, h]
  -- the planar map `σt`
  have hσtSS : ∀ h, S (σt h) ↔ S h := by
    intro h
    by_cases hh : S h
    · rw [hσtS h hh]; exact iff_of_true (hSl _) hh
    · rw [hσtN h hh]; exact hαS h
  have hres₁ : σt.subtypePerm hσtSS = ε.permCongr ρ.rot := by
    refine Equiv.ext fun ⟨h, hh⟩ ↦ Subtype.ext ?_
    simp [hσtS h hh, Equiv.permCongr_apply, ε, liftDart]
  have hres₂ : σt.subtypePerm (p := fun x ↦ ¬ S x) (fun x ↦ not_congr (hσtSS x)) = τ₂ := by
    refine Equiv.ext fun ⟨h, hh⟩ ↦ Subtype.ext ?_
    simp [hσtN h hh, τ₂]
  have hflip₁ : α.subtypePerm hαS = ε.permCongr (endFlip _) :=
    Equiv.ext fun ⟨h, hh⟩ ↦ Subtype.ext rfl
  have hnotS : ∀ h : {h : HalfEdge E // ¬ S h}, h = ⟨a, hSa⟩ ∨ h = ⟨b, hSb⟩ := by
    rintro ⟨⟨f, j⟩, hf⟩
    simp only [S, ne_eq, not_not] at hf
    subst hf
    have : j = i ∨ j = Fin.rev i := by fin_cases i <;> fin_cases j <;> simp
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hpt : IsPlanarMap σt α := by
    refine (isPlanarMap_iff_restrict S endFlip_endFlip hσtSS hαS).mpr ⟨?_, ?_⟩
    · rw [hres₁, hflip₁, isPlanarMap_permCongr_iff]; exact hρ
    · rw [hres₂]
      exact isPlanarMap_loop τ₂ ⟨a, hSa⟩ ⟨b, hSb⟩ (fun h ↦ hab (congrArg Subtype.val h)) hnotS
        (Subtype.ext hαa)
  have hφ : IsPlanarMap (σt * α) α := (isPlanarMap_dual_iff endFlip_endFlip).mpr hpt
  have hφa : (σt * α) a = a := by rw [Perm.mul_apply, hαa, hσtb]
  have hφb : (σt * α) b = b := by rw [Perm.mul_apply, hαb, hσta]
  have hsc : σt.SameCycle lw lu := by
    have h1 : ρ.rot.SameCycle w u := ρ.sameCycle _ _ (by
      rw [contract_vertex, contract_vertex]
      change mergeVertex he (G.vertex lw) = mergeVertex he (G.vertex lu)
      rw [hw, hu]; exact (mergeVertex_eq_iff he _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have key := (sameCycle_permCongr_iff ε ρ.rot w u).mpr h1
    rw [← hres₁] at key
    exact Perm.sameCycle_subtypePerm.mp key
  have hlua : lu ≠ a := fun h ↦ hSa (h ▸ hSl u)
  have hlub : lu ≠ b := fun h ↦ hSb (h ▸ hSl u)
  have hlwa : lw ≠ a := fun h ↦ hSa (h ▸ hSl w)
  have hlwb : lw ≠ b := fun h ↦ hSb (h ▸ hSl w)
  have hins := isPlanarMap_insert endFlip_endFlip hφ (p := a) (q := b) (c₁ := α lw)
    (c₂ := α lu) hab hαa hφa hφb
    ⟨fun h ↦ hSa (h ▸ (hαS _).mpr (hSl w)), fun h ↦ hSb (h ▸ (hαS _).mpr (hSl w))⟩
    ⟨fun h ↦ hSa (h ▸ (hαS _).mpr (hSl u)), fun h ↦ hSb (h ▸ (hαS _).mpr (hSl u))⟩
    (by rw [dual_face endFlip_endFlip, hα, endFlip_endFlip, endFlip_endFlip]; exact hsc)
  set σG := σt * swap lw b * swap lu a with hσG
  have hσGα : σG * α = σt * α * swap (α lw) a * swap (α lu) b := by
    rw [hσG, mul_swap_mul_eq, mul_swap_mul_eq]
    simp only [inv_apply_of_involutive endFlip_endFlip, hα]
    rw [← hα, hαa, hαb]
  have hpG : IsPlanarMap σG α :=
    (isPlanarMap_dual_iff endFlip_endFlip).mp (by rw [hσGα]; exact hins)
  -- values of `σG`
  have hG_u : σG lu = b := by
    rw [hσG, Perm.mul_apply, Perm.mul_apply, swap_apply_left,
      swap_apply_of_ne_of_ne hlwa.symm hab, hσta]
  have hG_a : σG a = liftDart e (ρ.rot u) := by
    rw [hσG, Perm.mul_apply, Perm.mul_apply, swap_apply_right,
      swap_apply_of_ne_of_ne hlulw hlub, hσtl]
  have hG_w : σG lw = a := by
    rw [hσG, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hlulw.symm hlwa,
      swap_apply_left, hσtb]
  have hG_b : σG b = liftDart e (ρ.rot w) := by
    rw [hσG, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hlub.symm hab.symm,
      swap_apply_right, hσtl]
  have hG_o : ∀ h, h ≠ lu → h ≠ a → h ≠ lw → h ≠ b → σG h = σt h := by
    intro h h1 h2 h3 h4
    rw [hσG, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2,
      swap_apply_of_ne_of_ne h3 h4]
  have hva : G.vertex a = x := rfl
  have hvb : G.vertex b = y := rfl
  have hv : ∀ h, G.vertex (σG h) = G.vertex h := by
    intro h
    by_cases h1 : h = lu
    · rw [h1, hG_u, hvb, hu]
    by_cases h2 : h = a
    · rw [h2, hG_a, hva, hu']
    by_cases h3 : h = lw
    · rw [h3, hG_w, hva, hw]
    by_cases h4 : h = b
    · rw [h4, hG_b, hvb, hw']
    rw [hG_o h h1 h2 h3 h4]
    have hS : S h := by
      intro hh
      rcases hnotS ⟨h, fun h' ↦ h' hh⟩ with h5 | h5
      · exact h2 (congrArg Subtype.val h5)
      · exact h4 (congrArg Subtype.val h5)
    have hh : h = liftDart e (ε.symm ⟨h, hS⟩) := rfl
    rw [hh, hσtl]
    refine hother _ (fun h5 ↦ h1 ?_) (fun h5 ↦ h3 ?_)
    · rw [hh, h5]
    · rw [hh, h5]
  -- counting the vertex cycles
  have c₁ : numCycles σt = numCycles ρ.rot + 1 := by
    rw [numCycles_restrict_add S hσtSS, hres₁, hres₂, numCycles_permCongr,
      numCycles_of_forall_sameCycle τ₂ ⟨a, hSa⟩]
    intro z
    rcases hnotS z with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, Subtype.ext (by simp [τ₂, hαa])⟩
  have n1 : ¬ σt.SameCycle lw b := fun h ↦ hSb ((sameCycle_closed S hσtSS h).mp (hSl w))
  have c₂ := numCycles_eq_numCycles_mul_swap_add_one σt n1
  have n2 : (σt * swap lw b).SameCycle lu a :=
    (sameCycle_mul_swap_iff σt n1 lu a).mpr
      (Or.inr (Or.inl ⟨hsc.symm, ⟨1, by simp [hσta]⟩⟩))
  have c₃ := numCycles_mul_swap_eq_add_one (σt * swap lw b) n2 hlua
  have c₄ := ρ.numCycles_add_numIsolated
  have c₅ : Fintype.card {z // z ≠ G.endAt e (Fin.rev i)} + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun z : V ↦ z = G.endAt e (Fin.rev i))
    have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
    simp only [Fintype.card_subtype_eq] at h1
    rw [show Fintype.card {z // z ≠ G.endAt e (Fin.rev i)} = Fintype.card V - 1 from h1]
    omega
  have c₆ : numIsolated G ≤ numIsolated (contract G e i he) := by
    unfold numIsolated
    refine Nat.card_le_card_of_injective
      (fun z ↦ ⟨⟨z.1, fun hz ↦ z.2 lu (hu.trans hz.symm)⟩, ?_⟩) ?_
    · intro h hh
      rw [contract_vertex] at hh
      unfold mergeVertex at hh
      split_ifs at hh with h5
      · exact z.2 lw (hw.trans (congrArg Subtype.val hh))
      · exact z.2 _ (congrArg Subtype.val hh)
    · intro z z' hz
      exact Subtype.ext (congrArg (fun t ↦ t.1.1) hz)
  have hcount : numCycles σG + numIsolated G ≤ Fintype.card V := by
    rw [hσG, c₃]
    omega
  exact isPlanar_iff_map.mpr
    ⟨⟨σG, hv, fun h h' hh ↦ sameCycle_of_numCycles_le σG hv hcount hh⟩, hpG⟩

end Split

end GraphPuzzles.Planarity
