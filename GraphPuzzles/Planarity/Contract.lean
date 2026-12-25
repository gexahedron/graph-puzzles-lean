module

public import GraphPuzzles.Planarity.Closure

@[expose] public section

/-!
# Contraction of an edge

Contracting a non-loop edge `e = uv` of a planar multigraph gives a planar multigraph
(Mohar–Thomassen, §3.3: contraction is deletion in the dual map).  In the map, the contracted
rotation is obtained by splicing the two darts of `e` out of their faces in the dual map and
dualising back; on the remaining darts it agrees with the rotation obtained by merging the
rotations at `u` and `v` (`σ * swap a b`) and splicing out the two darts of `e`.  The first
description gives planarity, the second the rotation-system axioms.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

section MapLevel

variable {D : Type*} [DecidableEq D]

/-- Splicing is a first-return map. -/
theorem splice_apply_eq (σ : Perm D) {x z : D} (hz : z ≠ x) :
    splice σ x z = if σ z = x then σ x else σ z := by
  split_ifs with h
  · have : z = σ⁻¹ x := by rw [← h]; simp
    subst this
    exact splice_apply_prev σ x
  · have hzy : z ≠ σ⁻¹ x := by
      intro h'
      apply h
      rw [h']
      simp
    exact splice_apply_of_ne σ hz hzy

/-- Splicing two darts: the first exit from `{a, b}`. -/
theorem splice_splice_apply (π : Perm D) {a b z : D} (hab : a ≠ b) (hza : z ≠ a)
    (hzb : z ≠ b) :
    splice (splice π a) b z =
      if π z ≠ a ∧ π z ≠ b then π z
      else if π (π z) ≠ a ∧ π (π z) ≠ b then π (π z) else π (π (π z)) := by
  rw [splice_apply_eq _ hzb, splice_apply_eq _ hza, splice_apply_eq _ hab.symm]
  by_cases h1 : π z = a
  · have h2 : π a ≠ a := fun h ↦ hza (π.injective (h1.trans h.symm))
    have h3 : π b ≠ a := fun h ↦ hzb (π.injective (h1.trans h.symm))
    by_cases h4 : π a = b
    · simp [h1, h4, h3, hab]
    · simp [h1, h4, h2, hab]
  · by_cases h5 : π z = b
    · have h6 : π b ≠ b := fun h ↦ hzb (π.injective (h5.trans h.symm))
      by_cases h7 : π b = a
      · simp [h5, h7, hab, hab.symm]
      · simp [h5, h6, h7, hab.symm]
    · simp [h1, h5]

theorem splice_splice_apply_left (π : Perm D) {a b : D} (hab : a ≠ b) :
    splice (splice π a) b a = a :=
  splice_apply_fixed _ (splice_apply_self π a) hab

theorem splice_splice_apply_right (π : Perm D) (a b : D) : splice (splice π a) b b = b :=
  splice_apply_self _ b

end MapLevel

section Contract

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Identify `v` with `u`. -/
def mergeVertex {u v : V} (huv : u ≠ v) (w : V) : {x // x ≠ v} :=
  if h : w = v then ⟨u, huv⟩ else ⟨w, h⟩

omit [Fintype V] in
theorem mergeVertex_eq_iff {u v : V} (huv : u ≠ v) (w w' : V) :
    mergeVertex huv w = mergeVertex huv w' ↔
      w = w' ∨ (w = u ∧ w' = v) ∨ (w = v ∧ w' = u) := by
  unfold mergeVertex
  by_cases hw : w = v <;> by_cases hw' : w' = v
  all_goals simp [hw, hw', Subtype.ext_iff]
  tauto

/-- Contraction of a non-loop edge `e`: its end `Fin.rev i` is identified with its end `i`. -/
def contract (G : LoopMultigraph V E) (e : E) (i : Fin 2)
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) :
    LoopMultigraph {x // x ≠ G.endAt e (Fin.rev i)} {f // f ≠ e} :=
  ⟨fun f j ↦ mergeVertex he (G.endAt f.1 j)⟩

/-- **Contraction closure.** Contracting a non-loop edge of a planar multigraph gives a planar
multigraph. -/
theorem IsPlanar.contract {G : LoopMultigraph V E} (hG : IsPlanar G) (e : E) (i : Fin 2)
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) : IsPlanar (Planarity.contract G e i he) := by
  classical
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hG
  set σ := ρ.rot
  set α := endFlip E
  set a : HalfEdge E := (e, i)
  set b : HalfEdge E := (e, Fin.rev i)
  have hab : a ≠ b := by
    simp only [a, b, ne_eq, Prod.mk.injEq, true_and]
    fin_cases i <;> decide
  have hαa : α a = b := rfl
  have hαb : α b = a := by simp [α, a, b]
  -- the contracted rotation, via the dual map
  set ψ := splice (splice (σ * α) a) b
  set σc := ψ * α
  have hψ : IsPlanarMap ψ α :=
    isPlanarMap_splice endFlip_endFlip
      (isPlanarMap_splice endFlip_endFlip ((isPlanarMap_dual_iff endFlip_endFlip).mpr hρ) a) b
  have hσc : IsPlanarMap σc α := (isPlanarMap_dual_iff endFlip_endFlip).mpr hψ
  -- the merged rotation
  set τ := σ * swap a b
  set σd := splice (splice τ a) b
  let S : HalfEdge E → Prop := fun h ↦ h.1 ≠ e
  have hSab : ∀ z, S z ↔ z ≠ a ∧ z ≠ b := by
    rintro ⟨f, j⟩
    simp only [S, a, b, ne_eq, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨fun h' ↦ h h'.1, fun h' ↦ h h'.1⟩
    · rintro ⟨h1, h2⟩ rfl
      fin_cases i <;> fin_cases j <;> simp_all
  have hαS : ∀ z, S z → α z ≠ a ∧ α z ≠ b := fun z hz ↦ (hSab _).mp hz
  -- agreement of the two constructions off `{a, b}`
  have hφτ : ∀ z, S z → (σ * α) (α z) = τ z := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hSab z).mp hz
    simp [τ, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, α]
  have hφτa : (σ * α) a = τ a := by simp [τ, Perm.mul_apply, α, a, b]
  have hφτb : (σ * α) b = τ b := by simp [τ, Perm.mul_apply, α, a, b]
  have hφτab : ∀ w, (w = a ∨ w = b) → (σ * α) w = τ w := by
    rintro w (rfl | rfl)
    · exact hφτa
    · exact hφτb
  have hagree : ∀ z, S z → σc z = σd z := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hSab z).mp hz
    obtain ⟨h3, h4⟩ := hαS z hz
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
  -- `σc` permutes `{a, b}`
  have hσca : σc a = b := by
    change ψ (α a) = b
    rw [hαa]; exact splice_splice_apply_right _ a b
  have hσcb : σc b = a := by
    change ψ (α b) = a
    rw [hαb]; exact splice_splice_apply_left _ hab
  have hσcS : ∀ z, S (σc z) ↔ S z := by
    intro z
    rw [hSab, hSab]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h ↦ h2 (h ▸ hσca), fun h ↦ h1 (h ▸ hσcb)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h ↦ h2 (σc.injective (h.trans hσcb.symm)), fun h ↦
        h1 (σc.injective (h.trans hσca.symm))⟩
  have hσdS : ∀ z, S (σd z) ↔ S z := by
    intro z
    by_cases hz : S z
    · rw [← hagree z hz]; exact hσcS z
    · have : z = a ∨ z = b := by
        rw [hSab] at hz; tauto
      rcases this with rfl | rfl
      · rw [splice_splice_apply_left _ hab]
      · rw [splice_splice_apply_right]
  have hαS' : ∀ z, S (α z) ↔ S z := fun z ↦ Iff.rfl
  have hres := ((isPlanarMap_iff_restrict S endFlip_endFlip hσcS hαS').mp hσc).1
  have heq : σc.subtypePerm hσcS = σd.subtypePerm hσdS := by
    refine Equiv.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
    simp [hagree z hz]
  rw [heq] at hres
  -- the merged vertex function
  set g : HalfEdge E → {x // x ≠ G.endAt e (Fin.rev i)} := fun h ↦ mergeVertex he (G.vertex h)
  have hgτ : ∀ z, g (τ z) = g z := by
    intro z
    by_cases hza : z = a
    · subst hza
      simp only [τ, Perm.mul_apply, swap_apply_left, g]
      rw [ρ.vertex_rot]
      exact (mergeVertex_eq_iff he _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    by_cases hzb : z = b
    · subst hzb
      simp only [τ, Perm.mul_apply, swap_apply_right, g]
      rw [ρ.vertex_rot]
      exact (mergeVertex_eq_iff he _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    simp only [τ, Perm.mul_apply, swap_apply_of_ne_of_ne hza hzb, g]
    rw [ρ.vertex_rot]
  have hgd : ∀ z, g (σd z) = g z := fun z ↦
    spliceList_invariant τ [a, b] g hgτ z
  have hnab : ¬ σ.SameCycle a b := by
    rw [ρ.sameCycle_iff]; exact he
  -- identification of half-edges
  let ε : HalfEdge {f // f ≠ e} ≃ {h : HalfEdge E // S h} :=
    { toFun := fun h ↦ ⟨(h.1.1, h.2), h.1.2⟩
      invFun := fun h ↦ (⟨h.1.1, h.2⟩, h.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine isPlanar_of_map (Planarity.contract G e i he) _ _ hres ε (fun h ↦ rfl) ?_ ?_
  · intro h
    exact hgd (ε h).1
  · intro h h' hh
    rw [Perm.sameCycle_subtypePerm]
    have hu : (ε h).1 ∉ [a, b] := by
      have := (hSab _).mp (ε h).2; simp [this.1, this.2]
    have hw : (ε h').1 ∉ [a, b] := by
      have := (hSab _).mp (ε h').2; simp [this.1, this.2]
    change (spliceList τ [a, b]).SameCycle _ _
    rw [sameCycle_spliceList_iff _ _ hu hw, sameCycle_mul_swap_iff σ hnab]
    have hh' : mergeVertex he (G.vertex (ε h).1) = mergeVertex he (G.vertex (ε h').1) := hh
    rw [mergeVertex_eq_iff] at hh'
    rcases hh' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ((ρ.sameCycle_iff _ _).mpr h1)
    · exact Or.inr (Or.inl ⟨(ρ.sameCycle_iff _ _).mpr h1, (ρ.sameCycle_iff _ _).mpr h2⟩)
    · exact Or.inr (Or.inr ⟨(ρ.sameCycle_iff _ _).mpr h1, (ρ.sameCycle_iff _ _).mpr h2⟩)

end Contract

end GraphPuzzles.Planarity
