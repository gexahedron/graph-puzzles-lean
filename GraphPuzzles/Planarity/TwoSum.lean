module

public import GraphPuzzles.Planarity.Insert
public import GraphPuzzles.Graph.Bridgeless

@[expose] public section

/-!
# Bridges and faces; gluing along a two-edge cut

In a planar map the two sides of an edge that is not a bridge lie on different faces
(Mohar–Thomassen, *Graphs on Surfaces*, Proposition 2.1.5 for plane graphs, here proved
combinatorially: deleting such an edge would raise the Euler defect).

The **2-sum** of `G₁` along an edge `f₁` and `G₂` along an edge `f₂` deletes `f₁` and `f₂` and
joins the end `0` of `f₁` to the end `0` of `f₂` and the end `1` of `f₁` to the end `1` of `f₂`.
If `G₁`, `G₂` are planar and `f₁` is not a bridge of `G₁`, the 2-sum is planar: in the map
language the four darts of `f₁, f₂` are re-paired, which merges two pairs of faces and one pair of
components.  This is the gluing step of gp5_4 (proof of Theorem `thm:golden`, 3-edge-connectivity).
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

section Bridge

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `e` is not a bridge: every two-colouring of the vertices that is constant along the other
edges is constant along `e`.  `LoopMultigraph.IsBridgeless G` says this for every edge. -/
def NotBridge (G : LoopMultigraph V E) (e : E) : Prop :=
  ∀ c : V → Bool, (∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1)) →
    c (G.endAt e 0) = c (G.endAt e 1)

theorem isBridgeless_iff_notBridge (G : LoopMultigraph V E) :
    G.IsBridgeless ↔ ∀ e, NotBridge G e := Iff.rfl

/-- Adjacency along the edges other than `e`. -/
def AdjOff (G : LoopMultigraph V E) (e : E) (a b : V) : Prop :=
  ∃ f, f ≠ e ∧ G.endAt f 0 = a ∧ G.endAt f 1 = b

theorem NotBridge.eqvGen {G : LoopMultigraph V E} {e : E} (he : NotBridge G e) :
    EqvGen (AdjOff G e) (G.endAt e 0) (G.endAt e 1) := by
  classical
  have := he (fun v ↦ decide (EqvGen (AdjOff G e) (G.endAt e 0) v)) (fun f hf ↦ by
    have hr : EqvGen (AdjOff G e) (G.endAt f 0) (G.endAt f 1) := EqvGen.rel _ _ ⟨f, hf, rfl, rfl⟩
    simp only [decide_eq_decide]
    exact ⟨fun h ↦ EqvGen.trans _ _ _ h hr, fun h ↦ EqvGen.trans _ _ _ h (EqvGen.symm _ _ hr)⟩)
  have h0 : EqvGen (AdjOff G e) (G.endAt e 0) (G.endAt e 0) := EqvGen.refl _
  rw [decide_eq_true h0] at this
  exact of_decide_eq_true this.symm

/-- Darts at vertices joined avoiding `e` are joined, as soon as the darts at each vertex and the
two darts of each other edge are joined. -/
theorem darts_of_adjOff {D : Type*} (G : LoopMultigraph V E) (e : E) {r : D → D → Prop}
    (hr : Equivalence r) (vD : D → V) (T : D → Prop) (d : E → Fin 2 → D)
    (hdT : ∀ f, f ≠ e → ∀ i, T (d f i)) (hdv : ∀ f i, f ≠ e → vD (d f i) = G.endAt f i)
    (hd : ∀ f, f ≠ e → r (d f 0) (d f 1)) (hv : ∀ x y, T x → T y → vD x = vD y → r x y)
    (x₀ : D) {a b : V} (hab : EqvGen (AdjOff G e) a b) :
    (∀ x, T x → vD x = a → r x₀ x) ↔ (∀ x, T x → vD x = b → r x₀ x) := by
  induction hab with
  | rel a b h =>
    obtain ⟨f, hf, rfl, rfl⟩ := h
    constructor
    · intro hQ x hx hxv
      have h0 := hQ (d f 0) (hdT f hf 0) (hdv f 0 hf)
      exact hr.trans (hr.trans h0 (hd f hf))
        (hv _ _ (hdT f hf 1) hx ((hdv f 1 hf).trans hxv.symm))
    · intro hQ x hx hxv
      have h1 := hQ (d f 1) (hdT f hf 1) (hdv f 1 hf)
      exact hr.trans (hr.trans h1 (hr.symm (hd f hf)))
        (hv _ _ (hdT f hf 0) hx ((hdv f 0 hf).trans hxv.symm))
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

variable {G : LoopMultigraph V E}

/-- At a vertex of degree one the edge is a bridge. -/
theorem RotationSystem.rot_ne_of_notBridge (ρ : RotationSystem G) {e : E} (he : NotBridge G e)
    (i : Fin 2) : ρ.rot (e, i) ≠ (e, i) := by
  intro hfix
  classical
  have honly : ∀ x : HalfEdge E, G.vertex x = G.vertex (e, i) → x = (e, i) := fun x hx ↦
    sameCycle_of_fixed hfix (ρ.sameCycle x (e, i) hx)
  have key := he (fun v ↦ decide (v = G.vertex (e, i))) (fun f hf ↦ by
    have h0 : G.endAt f 0 ≠ G.vertex (e, i) := fun h ↦ hf (congrArg Prod.fst (honly (f, 0) h))
    have h1 : G.endAt f 1 ≠ G.vertex (e, i) := fun h ↦ hf (congrArg Prod.fst (honly (f, 1) h))
    simp [h0, h1])
  have hrev : G.endAt e (Fin.rev i) ≠ G.vertex (e, i) := fun h ↦
    endFlip_ne (e, i) (honly (endFlip E (e, i)) h)
  have k0 : ∀ j, decide (G.endAt e j = G.vertex (e, i)) = decide (j = i) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [LoopMultigraph.vertex]
    · have : j = Fin.rev i := by
        fin_cases i <;> fin_cases j <;> simp_all
      subst this
      simp [hrev, hj]
  rw [k0, k0] at key
  fin_cases i <;> simp at key

/-- **Both sides of an edge that is not a bridge lie on different faces** of a planar map. -/
theorem RotationSystem.not_sameCycle_of_notBridge (ρ : RotationSystem G)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) {e : E} (he : NotBridge G e) :
    ¬ (ρ.rot * endFlip E).SameCycle (e, 0) (e, 1) := by
  intro hsame
  set σ := ρ.rot with hσ
  set α := endFlip E with hα
  set h : HalfEdge E := (e, 0) with hh
  have hαh : α h = (e, 1) := rfl
  have hne : α h ≠ h := endFlip_ne h
  have hαα : ∀ x, α (α x) = x := endFlip_endFlip
  have hinv : ∀ x, α⁻¹ x = α x := inv_apply_of_involutive hαα
  rw [← hαh] at hsame
  -- degenerate cases
  by_cases d1 : σ (α h) = h
  · have hfix : (σ * α) h = h := d1
    exact hne (sameCycle_of_fixed hfix hsame.symm)
  by_cases d2 : σ h = α h
  · have hfix : (σ * α) (α h) = α h := by
      change σ (α (α h)) = α h
      rw [hαα, d2]
    exact hne (sameCycle_of_fixed hfix hsame).symm
  have d3 : σ h ≠ h := ρ.rot_ne_of_notBridge he 0
  have d4 : σ (α h) ≠ α h := ρ.rot_ne_of_notBridge he 1
  -- first splice
  set σ₁ := splice σ h with hσ₁
  have c1 : numCycles σ₁ = numCycles σ + 1 := numCycles_splice σ d3
  have eφ₁ : σ₁ * α = σ * α * swap (α h) (α (σ⁻¹ h)) := by
    rw [hσ₁, splice_mul, hinv, hinv]
  have hb₁ : (σ * α) (α (σ⁻¹ h)) = h := by
    change σ (α (α (σ⁻¹ h))) = h
    rw [hαα]; simp
  have s1 : (σ * α).SameCycle (α h) (α (σ⁻¹ h)) :=
    hsame.symm.trans (Perm.SameCycle.symm (⟨1, by simpa using hb₁⟩ :
      (σ * α).SameCycle (α (σ⁻¹ h)) h))
  have n1 : α h ≠ α (σ⁻¹ h) := by
    intro heq
    apply d3
    have : h = σ⁻¹ h := α.injective heq
    conv_lhs => rw [this]
    simp
  have f1 : numCycles (σ₁ * α) = numCycles (σ * α) + 1 := by
    rw [eφ₁]; exact numCycles_mul_swap_eq_add_one _ s1 n1
  -- second splice
  have hσ₁αh : σ₁ (α h) = σ (α h) := by
    refine splice_apply_of_ne σ hne ?_
    intro heq
    apply d1
    rw [heq]; simp
  have d5 : σ₁ (α h) ≠ α h := by rw [hσ₁αh]; exact d4
  set σ₂ := splice σ₁ (α h) with hσ₂
  have c2 : numCycles σ₂ = numCycles σ₁ + 1 := numCycles_splice σ₁ d5
  have eφ₂ : σ₂ * α = σ₁ * α * swap h (α (σ₁⁻¹ (α h))) := by
    rw [hσ₂, splice_mul, hinv, hinv, hαα]
  have hb₂ : (σ₁ * α) (α (σ₁⁻¹ (α h))) = α h := by
    change σ₁ (α (α (σ₁⁻¹ (α h)))) = α h
    rw [hαα]; simp
  have hφ₁ : (σ₁ * α) (α h) = h := by
    change σ₁ (α (α h)) = h
    rw [hαα, hσ₁, splice_apply_self]
  have s2 : (σ₁ * α).SameCycle h (α (σ₁⁻¹ (α h))) :=
    (Perm.SameCycle.symm (⟨1, by simpa using hφ₁⟩ : (σ₁ * α).SameCycle (α h) h)).trans
      (Perm.SameCycle.symm (⟨1, by simpa using hb₂⟩ : (σ₁ * α).SameCycle (α (σ₁⁻¹ (α h))) (α h)))
  have n2 : h ≠ α (σ₁⁻¹ (α h)) := by
    intro heq
    apply d5
    have : α h = σ₁⁻¹ (α h) := by
      have := congrArg α heq
      rwa [hαα] at this
    conv_lhs => rw [this]
    simp
  have f2 : numCycles (σ₂ * α) = numCycles (σ₁ * α) + 1 := by
    rw [eφ₂]; exact numCycles_mul_swap_eq_add_one _ s2 n2
  -- Euler counts force two new components
  have hp₁ : IsPlanarMap σ₁ α := isPlanarMap_splice hαα hρ h
  have hp₂ : IsPlanarMap σ₂ α := isPlanarMap_splice hαα hp₁ (α h)
  have o1 := numOrbits_splice_cases σ α h
  have o2 := numOrbits_splice_cases σ₁ α (α h)
  have E0 : numCycles σ + numCycles (σ * α) = numCycles α + 2 * numOrbits σ α := hρ
  have E2 : numCycles σ₂ + numCycles (σ₂ * α) = numCycles α + 2 * numOrbits σ₂ α := hp₂
  have r1 : numOrbits (splice σ h) α = numOrbits σ₁ α := rfl
  have r2 : numOrbits (splice σ₁ (α h)) α = numOrbits σ₂ α := rfl
  rw [r1] at o1
  rw [r2] at o2
  have hsplit : ¬ EqvGen (mapStep σ₁ α) h (σ h) := by
    rcases o1 with ⟨_, h1⟩ | ⟨h1, _⟩
    · exfalso
      rcases o2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · exact h1
  -- but `e` is not a bridge
  apply hsplit
  have hr := EqvGen.equivalence (mapStep σ₁ α)
  have hv : ∀ x y : HalfEdge E, x ≠ h → y ≠ h → G.vertex x = G.vertex y →
      EqvGen (mapStep σ₁ α) x y := fun x y hx hy hxy ↦
    orbit_of_sameCycle_left ((sameCycle_splice_iff σ hx hy).mpr (ρ.sameCycle x y hxy))
  have key := (darts_of_adjOff G e hr G.vertex (· ≠ h) (fun f i ↦ (f, i))
    (fun f hf i heq ↦ hf (congrArg Prod.fst heq)) (fun _ _ _ ↦ rfl)
    (fun f _ ↦ EqvGen.rel _ _ (Or.inr rfl)) hv (σ h) he.eqvGen).mp
    (fun x hx hxv ↦ hv _ _ d3 hx ((ρ.vertex_rot h).trans hxv.symm)) (α h) hne rfl
  exact EqvGen.symm _ _ (EqvGen.trans _ _ _ key (EqvGen.rel _ _ (Or.inr (hαα h).symm)))

end Bridge

/-! ### Counting quotients -/

theorem natCard_quotient_add_one_le {D : Type*} [Finite D] (r r' : Setoid D) (a b : D)
    (hle : ∀ x y, r x y → r' x y) (hab : r' a b) (hnot : ¬ r a b) :
    Nat.card (Quotient r') + 1 ≤ Nat.card (Quotient r) := by
  classical
  set qb : Quotient r := Quotient.mk r b
  let g : {q : Quotient r // q ≠ qb} → Quotient r' := fun q ↦ Quotient.map id hle q.1
  have hg : Function.Surjective g := by
    intro q
    induction q using Quotient.inductionOn with | h x => ?_
    by_cases hx : Quotient.mk r x = qb
    · refine ⟨⟨Quotient.mk r a, fun h ↦ hnot (Quotient.exact h)⟩, ?_⟩
      change Quotient.mk r' a = Quotient.mk r' x
      have : r x b := Quotient.exact hx
      exact Quotient.sound (r'.trans hab (r'.symm (hle _ _ this)))
    · exact ⟨⟨Quotient.mk r x, hx⟩, rfl⟩
  have h1 := Nat.card_le_card_of_surjective g hg
  have h2 : Nat.card (Quotient r) = Nat.card {q : Quotient r // q ≠ qb} + 1 := by
    rw [← Finite.card_option]
    exact (Nat.card_congr (Equiv.optionSubtypeNe qb)).symm
  omega

/-! ### The 2-sum -/

section TwoSum

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
  [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]

/-- The **2-sum** of `G₁` along `f₁` and `G₂` along `f₂`: the edge `inl f₁` now joins the end `0`
of `f₁` to the end `0` of `f₂`, and the edge `inr f₂` joins the end `1` of `f₁` to the end `1` of
`f₂`; all other edges are kept. -/
def twoSum (G₁ : LoopMultigraph V₁ E₁) (f₁ : E₁) (G₂ : LoopMultigraph V₂ E₂) (f₂ : E₂) :
    LoopMultigraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) :=
  ⟨fun e i ↦ match e with
    | .inl e => if e = f₁ then (if i = 0 then .inl (G₁.endAt f₁ 0) else .inr (G₂.endAt f₂ 0))
        else .inl (G₁.endAt e i)
    | .inr e => if e = f₂ then (if i = 0 then .inl (G₁.endAt f₁ 1) else .inr (G₂.endAt f₂ 1))
        else .inr (G₂.endAt e i)⟩

variable (G₁ : LoopMultigraph V₁ E₁) (f₁ : E₁) (G₂ : LoopMultigraph V₂ E₂) (f₂ : E₂)

/-- Darts of the 2-sum, read on the darts of `G₁` and `G₂`. -/
def twoSumDarts : HalfEdge (E₁ ⊕ E₂) ≃ HalfEdge E₁ ⊕ HalfEdge E₂ :=
  (Equiv.sumProdDistrib E₁ E₂ (Fin 2)).trans (Equiv.swap (Sum.inl (f₁, 1)) (Sum.inr (f₂, 0)))

/-- The vertex of a dart of `HalfEdge E₁ ⊕ HalfEdge E₂`. -/
def sumVertex : HalfEdge E₁ ⊕ HalfEdge E₂ → V₁ ⊕ V₂ :=
  Sum.map G₁.vertex G₂.vertex

theorem twoSum_vertex_symm (x : HalfEdge E₁ ⊕ HalfEdge E₂) :
    (twoSum G₁ f₁ G₂ f₂).vertex ((twoSumDarts f₁ f₂).symm x) = sumVertex G₁ G₂ x := by
  rcases x with ⟨e, i⟩ | ⟨e, i⟩
  · by_cases he : e = f₁
    · subst he
      fin_cases i
      · simp [twoSumDarts, twoSum, sumVertex, LoopMultigraph.vertex, swap_apply_of_ne_of_ne]
      · simp [twoSumDarts, twoSum, sumVertex, LoopMultigraph.vertex]
    · simp [twoSumDarts, twoSum, sumVertex, LoopMultigraph.vertex, swap_apply_of_ne_of_ne, he]
  · by_cases he : e = f₂
    · subst he
      fin_cases i
      · simp [twoSumDarts, twoSum, sumVertex, LoopMultigraph.vertex]
      · simp [twoSumDarts, twoSum, sumVertex, LoopMultigraph.vertex, swap_apply_of_ne_of_ne]
    · simp [twoSumDarts, twoSum, sumVertex, LoopMultigraph.vertex, swap_apply_of_ne_of_ne, he]

/-- The edge pairing of the 2-sum. -/
def twoSumFlip : Perm (HalfEdge E₁ ⊕ HalfEdge E₂) :=
  (twoSumDarts f₁ f₂).permCongr (endFlip (E₁ ⊕ E₂))

theorem twoSumFlip_eq : twoSumFlip f₁ f₂ =
    Perm.sumCongr (endFlip E₁) (endFlip E₂) * swap (Sum.inl (f₁, 0)) (Sum.inr (f₂, 1)) *
      swap (Sum.inl (f₁, 1)) (Sum.inr (f₂, 0)) := by
  refine Equiv.ext fun x ↦ ?_
  rcases x with ⟨e, i⟩ | ⟨e, i⟩
  · by_cases he : e = f₁
    · subst he
      fin_cases i
      · simp [twoSumFlip, twoSumDarts, Perm.mul_apply, swap_apply_of_ne_of_ne, endFlip_apply]
      · simp [twoSumFlip, twoSumDarts, Perm.mul_apply, swap_apply_of_ne_of_ne, endFlip_apply]
    · simp [twoSumFlip, twoSumDarts, Perm.mul_apply, swap_apply_of_ne_of_ne, endFlip_apply, he]
  · by_cases he : e = f₂
    · subst he
      fin_cases i
      · simp [twoSumFlip, twoSumDarts, Perm.mul_apply, swap_apply_of_ne_of_ne, endFlip_apply]
      · simp [twoSumFlip, twoSumDarts, Perm.mul_apply, swap_apply_of_ne_of_ne, endFlip_apply]
    · simp [twoSumFlip, twoSumDarts, Perm.mul_apply, swap_apply_of_ne_of_ne, endFlip_apply, he]

theorem sumCongr_endFlip_eq :
    Perm.sumCongr (endFlip E₁) (endFlip E₂) =
      (Equiv.sumProdDistrib E₁ E₂ (Fin 2)).permCongr (endFlip (E₁ ⊕ E₂)) := by
  refine Equiv.ext fun x ↦ ?_
  rcases x with ⟨e, i⟩ | ⟨e, i⟩ <;> simp [endFlip_apply]

theorem sumVertex_sumCongr {ρ₁ : RotationSystem G₁} {ρ₂ : RotationSystem G₂}
    (x : HalfEdge E₁ ⊕ HalfEdge E₂) :
    sumVertex G₁ G₂ (Perm.sumCongr ρ₁.rot ρ₂.rot x) = sumVertex G₁ G₂ x := by
  rcases x with h | h
  · simp [sumVertex, ρ₁.vertex_rot]
  · simp [sumVertex, ρ₂.vertex_rot]

variable {G₁ f₁ G₂ f₂}

/-- **Gluing along a two-edge cut.** The 2-sum of two planar multigraphs is planar, provided the
first gluing edge is not a bridge.  (In gp5_4 both pieces are bridgeless.) -/
theorem isPlanar_twoSum (h₁ : IsPlanar G₁) (h₂ : IsPlanar G₂) (hf₁ : NotBridge G₁ f₁) :
    IsPlanar (twoSum G₁ f₁ G₂ f₂) := by
  obtain ⟨ρ₁, hρ₁⟩ := isPlanar_iff_map.mp h₁
  obtain ⟨ρ₂, hρ₂⟩ := isPlanar_iff_map.mp h₂
  set σ : Perm (HalfEdge E₁ ⊕ HalfEdge E₂) := Perm.sumCongr ρ₁.rot ρ₂.rot with hσ
  set A : Perm (HalfEdge E₁ ⊕ HalfEdge E₂) := Perm.sumCongr (endFlip E₁) (endFlip E₂) with hA
  set α' := twoSumFlip f₁ f₂ with hα'
  set p₁ : HalfEdge E₁ ⊕ HalfEdge E₂ := .inl (f₁, 0) with hp₁
  set q₁ : HalfEdge E₁ ⊕ HalfEdge E₂ := .inl (f₁, 1) with hq₁
  set p₂ : HalfEdge E₁ ⊕ HalfEdge E₂ := .inr (f₂, 0) with hp₂
  set q₂ : HalfEdge E₁ ⊕ HalfEdge E₂ := .inr (f₂, 1) with hq₂
  have hα'eq : α' = A * swap p₁ q₂ * swap q₁ p₂ := twoSumFlip_eq f₁ f₂
  have hα'α' : ∀ x, α' (α' x) = x := by
    intro x; simp [hα', twoSumFlip]
  have hpA : IsPlanarMap σ A :=
    (isPlanarMap_sumCongr endFlip_endFlip endFlip_endFlip).mpr ⟨hρ₁, hρ₂⟩
  -- edges
  have cα : numCycles α' = numCycles A := by
    rw [hα', twoSumFlip, numCycles_permCongr, hA, sumCongr_endFlip_eq, numCycles_permCongr]
  -- faces
  set φ := σ * A with hφ
  have hφsum : φ = Perm.sumCongr (ρ₁.rot * endFlip E₁) (ρ₂.rot * endFlip E₂) := by
    rw [hφ, hσ, hA, Perm.sumCongr_mul]
  have eφ' : σ * α' = φ * swap p₁ q₂ * swap q₁ p₂ := by
    rw [hα'eq, hφ]; simp only [mul_assoc]
  have n1 : ¬ φ.SameCycle p₁ q₂ := by
    rw [hφsum, sameCycle_sumCongr_iff]
    exact Sum.not_liftRel_inl_inr
  have nf1 := numCycles_eq_numCycles_mul_swap_add_one φ n1
  have hbr := ρ₁.not_sameCycle_of_notBridge hρ₁ hf₁
  have n2 : ¬ (φ * swap p₁ q₂).SameCycle q₁ p₂ := by
    rw [sameCycle_mul_swap_iff φ n1]
    rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
    · rw [hφsum, sameCycle_sumCongr_iff] at h; exact Sum.not_liftRel_inl_inr h
    · rw [hφsum, sameCycle_sumCongr_iff] at h1
      exact hbr (Sum.liftRel_inl_inl.mp h1).symm
    · rw [hφsum, sameCycle_sumCongr_iff] at h1; exact Sum.not_liftRel_inl_inr h1
  have nf2 := numCycles_eq_numCycles_mul_swap_add_one _ n2
  -- components
  have hα'off : ∀ x, x ≠ p₁ → x ≠ q₂ → x ≠ q₁ → x ≠ p₂ → α' x = A x := by
    intro x h1 h2 h3 h4
    rw [hα'eq, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h3 h4,
      swap_apply_of_ne_of_ne h1 h2]
  have hα'p₁ : α' p₁ = p₂ := by
    rw [hα'eq]; simp [Perm.mul_apply, p₁, p₂, q₁, q₂, swap_apply_of_ne_of_ne, A, endFlip_apply]
  have hα'q₁ : α' q₁ = q₂ := by
    rw [hα'eq]; simp [Perm.mul_apply, p₁, p₂, q₁, q₂, swap_apply_of_ne_of_ne, A, endFlip_apply]
  have hr' := EqvGen.equivalence (mapStep σ α')
  have key1 : EqvGen (mapStep σ α') p₁ q₁ := by
    have hv : ∀ x y : HalfEdge E₁, True → True → G₁.vertex x = G₁.vertex y →
        EqvGen (mapStep σ α') (.inl x) (.inl y) := fun x y _ _ hxy ↦
      orbit_of_sameCycle_left ((sameCycle_sumCongr_iff _ _ _ _).mpr
        (Sum.LiftRel.inl (ρ₁.sameCycle x y hxy)))
    have hd : ∀ f, f ≠ f₁ → EqvGen (mapStep σ α') (.inl (f, 0)) (.inl (f, 1)) := by
      intro f hf
      refine EqvGen.rel _ _ (Or.inr ?_)
      rw [hα'off _ (by simp [p₁, hf]) (by simp [q₂]) (by simp [q₁, hf]) (by simp [p₂])]
      simp [A, endFlip_apply]
    have := (darts_of_adjOff G₁ f₁
      (r := fun x y ↦ EqvGen (mapStep σ α') (.inl x) (.inl y))
      ⟨fun _ ↦ hr'.refl _, fun h ↦ hr'.symm h, fun h1 h2 ↦ hr'.trans h1 h2⟩
      G₁.vertex (fun _ ↦ True) (fun f i ↦ (f, i)) (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ rfl)
      hd hv (f₁, 0) hf₁.eqvGen).mp (fun x _ hx ↦ hv _ _ trivial trivial hx.symm) (f₁, 1)
      trivial rfl
    exact this
  have key2 : EqvGen (mapStep σ α') p₂ q₂ :=
    hr'.trans (hr'.symm (EqvGen.rel _ _ (Or.inr hα'p₁.symm)))
      (hr'.trans key1 (EqvGen.rel _ _ (Or.inr hα'q₁.symm)))
  have hle : ∀ x y, EqvGen (mapStep σ A) x y → EqvGen (mapStep σ α') x y := by
    intro x y h
    refine eqvGen_le_of_steps hr' (fun u v huv ↦ ?_) h
    rcases huv with rfl | rfl
    · exact EqvGen.rel _ _ (Or.inl rfl)
    · by_cases e1 : u = p₁
      · subst e1; simpa [A, p₁, q₁, endFlip_apply] using key1
      by_cases e2 : u = q₁
      · subst e2; simpa [A, p₁, q₁, endFlip_apply] using hr'.symm key1
      by_cases e3 : u = p₂
      · subst e3; simpa [A, p₂, q₂, endFlip_apply] using key2
      by_cases e4 : u = q₂
      · subst e4; simpa [A, p₂, q₂, endFlip_apply] using hr'.symm key2
      · exact EqvGen.rel _ _ (Or.inr (hα'off u e1 e4 e2 e3).symm)
  have hnot : ¬ EqvGen (mapStep σ A) p₁ p₂ := by
    intro h
    have := (orbit_closed (fun x ↦ x.isLeft = true) (by rintro (x | x) <;> simp [σ])
      (by rintro (x | x) <;> simp [A]) h).mp rfl
    simp [p₂] at this
  have no := natCard_quotient_add_one_le (orbitSetoid σ A) (orbitSetoid σ α') p₁ p₂ hle
    (EqvGen.rel _ _ (Or.inr hα'p₁.symm)) hnot
  have heul := euler_inequality σ α' hα'α'
  have hp : IsPlanarMap σ α' := by
    have E0 : numCycles σ + numCycles φ = numCycles A + 2 * numOrbits σ A := hpA
    have E1 : numCycles σ + numCycles (φ * swap p₁ q₂ * swap q₁ p₂) ≤
        numCycles α' + 2 * numOrbits σ α' := by rw [← eφ']; exact heul
    have E2 : numOrbits σ α' + 1 ≤ numOrbits σ A := no
    unfold IsPlanarMap
    rw [eφ']
    omega
  -- back to the multigraph
  refine isPlanar_of_map (twoSum G₁ f₁ G₂ f₂) σ α' hp (twoSumDarts f₁ f₂)
    (fun h ↦ by simp [hα', twoSumFlip]) (fun h ↦ ?_) (fun h h' hh ↦ ?_)
  · rw [twoSum_vertex_symm, sumVertex_sumCongr, ← twoSum_vertex_symm G₁ f₁ G₂ f₂,
      Equiv.symm_apply_apply]
  · rw [← Equiv.symm_apply_apply (twoSumDarts f₁ f₂) h,
      ← Equiv.symm_apply_apply (twoSumDarts f₁ f₂) h', twoSum_vertex_symm,
      twoSum_vertex_symm] at hh
    rw [sameCycle_sumCongr_iff]
    rcases hx : twoSumDarts f₁ f₂ h with a | a <;> rcases hy : twoSumDarts f₁ f₂ h' with b | b <;>
      rw [hx, hy] at hh <;> simp [sumVertex] at hh
    · exact Sum.LiftRel.inl (ρ₁.sameCycle a b hh)
    · exact Sum.LiftRel.inr (ρ₂.sameCycle a b hh)

end TwoSum

end GraphPuzzles.Planarity
