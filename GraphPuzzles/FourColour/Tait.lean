module

public import GraphPuzzles.FourColour.Statement
public import GraphPuzzles.Planarity.Faces
public import GraphPuzzles.FlowPolynomial.Final

@[expose] public section

/-!
# Tait's reduction: face four-colourings of planar maps give 3-edge-colourings

P. G. Tait, *Remarks on the colouring of maps*, Proc. Roy. Soc. Edinburgh 10 (1880), 729;
see also Gonthier, *Formal proof — the four-colour theorem*, Notices AMS 55 (2008), §"Hypermaps",
and Saaty–Kainen, *The Four-Color Problem*, §1.

Let `G` be a bridgeless cubic planar multigraph, `ρ` a rotation system of `G` with genus zero
(`Planarity.IsPlanar`), and `(σ, α) = (ρ.rot, endFlip E)` the planar map on the half-edges.

1. **The map is bridgeless** (`isBridgelessMap_of_isBridgeless`, for every bridgeless multigraph
   and every genus-zero rotation system).  If a dart `x` lies in the same face as its edge mate
   `α x` and `x` is the only dart at its vertex, the edge of `x` is a pendant edge.  Otherwise
   splice `x` out of its vertex.  The face through the corner opened
   by the splice is split into two faces and the vertex into two vertices; since splicing keeps
   the Euler equation (`Planarity.isPlanarMap_splice`), the number of components grows by one
   (`not_orbit_splice_of_sameCycle_face`).  The component of `α x` in the spliced map then gives a
   two-colouring of the vertices that is constant along every edge other than the edge `e` of
   `x` and differs at the two ends of `e`, so `e` is a bridge.
2. **Tait's colouring** (`properOff_taitColouring`).  Encode `Fin 4` as the Klein group
   `Color = F₂ × F₂` and colour the edge `e` by the sum of the colours of the faces on its two
   sides, `k (e, 0) + k (e, 1)`.  As `k (α x) ≠ k x`, this colour is nonzero.  At a cubic vertex
   with half-edges `a, σ a, σ² a` (and `σ³ a = a`) the colour of the edge of `h` is the sum of the
   face colours of the corners before and after `h`; the three faces at the vertex are pairwise
   adjacent, so the three sums are distinct.

`taitStatement_of_fourColourMap` combines the two steps.  No connectivity assumption is needed:
the map model and the colourings are global.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.FourColour

open Equiv Relation GraphPuzzles GraphPuzzles.LoopMultigraph GraphPuzzles.Planarity

universe u u₁ u₂

/-! ### A face meeting both sides of an edge disconnects the spliced map -/

section MapBridge

variable {D : Type u} [Fintype D] [DecidableEq D]

theorem inv_apply_of_involutive {α : Perm D} (hα : ∀ x, α (α x) = x) (x : D) :
    α⁻¹ x = α x :=
  Perm.inv_eq_iff_eq.mpr (hα x).symm

/-- **Main lemma, map form.** In a planar map `(σ, α)`, let `x` be a dart at a vertex with at
least two darts whose edge mate `α x` lies in the same face as `x`.  After splicing `x` out of
its vertex, `x` is no longer connected to the rest of its vertex. -/
theorem not_orbit_splice_of_sameCycle_face {σ α : Perm D} (hα : ∀ x, α (α x) = x)
    (hp : IsPlanarMap σ α) {x : D} (hx : σ x ≠ x) (hxf : (σ * α).SameCycle x (α x)) :
    ¬ EqvGen (mapStep (splice σ x) α) x (σ x) := by
  have hxy : x ≠ σ⁻¹ x := by
    intro h
    apply hx
    conv_lhs => rw [h]
    simp
  have hab : α⁻¹ x ≠ α⁻¹ (σ⁻¹ x) := fun h ↦ hxy (α⁻¹.injective h)
  have hS : (σ * α).SameCycle (α⁻¹ x) (α⁻¹ (σ⁻¹ x)) := by
    rw [inv_apply_of_involutive hα, inv_apply_of_involutive hα]
    refine hxf.symm.trans (Perm.SameCycle.symm ⟨1, ?_⟩)
    simp [Perm.mul_apply, hα]
  have h1 : numCycles (splice σ x) = numCycles σ + 1 := numCycles_splice σ hx
  have h2 : numCycles (splice σ x * α) = numCycles (σ * α) + 1 := by
    rw [splice_mul]
    exact numCycles_mul_swap_eq_add_one _ hS hab
  have h3 := isPlanarMap_splice hα hp x
  unfold IsPlanarMap at hp h3
  rcases numOrbits_splice_cases σ α x with ⟨_, h⟩ | ⟨hn, _⟩
  · omega
  · exact hn

end MapBridge

/-! ### Cubic rotation systems -/

section Graph

variable {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem exists_ne_at_vertex (hc : ∀ v, G.degree v = 3) (h : HalfEdge E) :
    ∃ h', h' ≠ h ∧ G.vertex h' = G.vertex h := by
  have hcard : 1 < Fintype.card (G.halfEdgesAt (G.vertex h)) := by
    have : Fintype.card (G.halfEdgesAt (G.vertex h)) = 3 := hc _
    omega
  obtain ⟨h', hne⟩ := Fintype.exists_ne_of_one_lt_card hcard ⟨h, rfl⟩
  exact ⟨h'.1, fun heq ↦ hne (Subtype.ext heq), h'.2⟩

/-- At a cubic vertex the rotation is a 3-cycle `a ↦ σ a ↦ σ² a ↦ a` through all three
half-edges. -/
theorem rot_cubic (ρ : RotationSystem G) (hc : ∀ v, G.degree v = 3)
    (a : HalfEdge E) :
    ρ.rot (ρ.rot (ρ.rot a)) = a ∧
      ∀ h, G.vertex h = G.vertex a → h = a ∨ h = ρ.rot a ∨ h = ρ.rot (ρ.rot a) := by
  have hv1 : G.vertex (ρ.rot a) = G.vertex a := ρ.vertex_rot a
  have hv2 : G.vertex (ρ.rot (ρ.rot a)) = G.vertex a := (ρ.vertex_rot _).trans hv1
  have hv3 : G.vertex (ρ.rot (ρ.rot (ρ.rot a))) = G.vertex a := (ρ.vertex_rot _).trans hv2
  have hcard : Fintype.card (G.halfEdgesAt (G.vertex a)) = 3 := hc _
  have h1 : ρ.rot a ≠ a := ρ.rot_ne_self (exists_ne_at_vertex hc) a
  have h2 : ρ.rot (ρ.rot a) ≠ a := by
    intro h2
    have hpow : ∀ n : ℕ, (ρ.rot ^ n) a = a ∨ (ρ.rot ^ n) a = ρ.rot a := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h
        · rw [h]; exact Or.inr rfl
        · rw [h, h2]; exact Or.inl rfl
    let f : Bool → G.halfEdgesAt (G.vertex a) := fun b ↦
      if b then ⟨ρ.rot a, hv1⟩ else ⟨a, rfl⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨h, hh⟩
      obtain ⟨n, rfl⟩ := (ρ.sameCycle a h hh.symm).exists_nat_pow_eq
      rcases hpow n with h' | h'
      · exact ⟨false, Subtype.ext (by simp [f, h'])⟩
      · exact ⟨true, Subtype.ext (by simp [f, h'])⟩
    have := Fintype.card_le_of_surjective f hsurj
    rw [Fintype.card_bool, hcard] at this
    omega
  have h3 : ρ.rot (ρ.rot a) ≠ ρ.rot a := fun h ↦ h1 (ρ.rot.injective h)
  let f : Fin 3 → G.halfEdgesAt (G.vertex a) :=
    ![⟨a, rfl⟩, ⟨ρ.rot a, hv1⟩, ⟨ρ.rot (ρ.rot a), hv2⟩]
  have hinj : Function.Injective f := by
    intro i j hij
    have hij' := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij' ⊢
    · exact h1 hij'.symm
    · exact h2 hij'.symm
    · exact h1 hij'
    · exact h1 hij'.symm
    · exact h2 hij'
    · exact h1 hij'
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩
  have hmem : ∀ h, G.vertex h = G.vertex a → h = a ∨ h = ρ.rot a ∨ h = ρ.rot (ρ.rot a) := by
    intro h hh
    obtain ⟨i, hi⟩ := hbij.2 ⟨h, hh⟩
    have hi' := congrArg Subtype.val hi
    fin_cases i <;> simp [f] at hi'
    · exact Or.inl hi'.symm
    · exact Or.inr (Or.inl hi'.symm)
    · exact Or.inr (Or.inr hi'.symm)
  refine ⟨?_, hmem⟩
  rcases hmem _ hv3 with h | h | h
  · exact h
  · exact absurd (ρ.rot.injective h) h2
  · exact absurd (ρ.rot.injective h) h3

/-! ### Step 1: the planar map of a bridgeless multigraph is bridgeless -/

/-- **Main lemma.** In a genus-zero rotation system, an edge whose two half-edges lie in the same
face is a bridge: some two-colouring of the vertices is constant along every other edge and
differs at the two ends of this edge.  No degree or connectivity assumption is needed. -/
theorem exists_cut_of_sameCycle_face (ρ : RotationSystem G) (hp : IsPlanarMap ρ.rot (endFlip E))
    (x : HalfEdge E) (hxf : (ρ.rot * endFlip E).SameCycle x (endFlip E x)) :
    ∃ c : V → Bool, (∀ f, f ≠ x.1 → c (G.endAt f 0) = c (G.endAt f 1)) ∧
      c (G.endAt x.1 0) ≠ c (G.endAt x.1 1) := by
  classical
  obtain ⟨e, i⟩ := x
  by_cases hx : ρ.rot (e, i) = (e, i)
  · -- a pendant edge: `(e, i)` is the only half-edge at its vertex
    have honly : ∀ h, G.vertex h = G.vertex (e, i) → h = (e, i) := fun h hh ↦
      sameCycle_of_fixed hx (ρ.sameCycle h (e, i) hh)
    refine ⟨fun v ↦ decide (v = G.vertex (e, i)), fun f hf ↦ ?_, ?_⟩
    · have hj : ∀ j : Fin 2, G.endAt f j ≠ G.vertex (e, i) := fun j hj ↦
        hf (congrArg Prod.fst (honly (f, j) hj))
      simp only [hj 0, hj 1, decide_false]
    · have hfar : G.vertex (endFlip E (e, i)) ≠ G.vertex (e, i) := fun h ↦
        endFlip_ne _ (honly _ h)
      change decide (G.endAt e 0 = G.vertex (e, i)) ≠ decide (G.endAt e 1 = G.vertex (e, i))
      rw [ne_eq, decide_eq_decide]
      fin_cases i
      · exact fun h ↦ hfar (h.mp rfl)
      · exact fun h ↦ hfar (h.mpr rfl)
  have hdis := not_orbit_splice_of_sameCycle_face endFlip_endFlip hp hx hxf
  -- the half-edges connected to the far end of `e` after splicing `(e, i)` out of its vertex
  let P : V → Prop := fun v ↦ ∃ h, h ≠ (e, i) ∧ G.vertex h = v ∧
    EqvGen (mapStep (splice ρ.rot (e, i)) (endFlip E)) h (endFlip E (e, i))
  let c : V → Bool := fun v ↦ decide (P v)
  have hstep : ∀ y : HalfEdge E, y.1 ≠ e → P (G.vertex y) → P (G.vertex (endFlip E y)) := by
    rintro y hy ⟨h, hne, hv, hconn⟩
    have hyx : y ≠ (e, i) := fun h ↦ hy (congrArg Prod.fst h)
    have hσ : (splice ρ.rot (e, i)).SameCycle h y :=
      (sameCycle_splice_iff ρ.rot hne hyx).mpr (ρ.sameCycle h y hv)
    refine ⟨endFlip E y, fun h' ↦ hy (congrArg Prod.fst h'), rfl, ?_⟩
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr rfl)))
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ (orbit_of_sameCycle_left hσ)) hconn)
  have hedge : ∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1) := by
    intro f hf
    simp only [c, decide_eq_decide]
    exact ⟨hstep (f, 0) hf, hstep (f, 1) hf⟩
  have hfar : P (G.vertex (endFlip E (e, i))) :=
    ⟨endFlip E (e, i), endFlip_ne _, rfl, EqvGen.refl _⟩
  have hnear : ¬ P (G.vertex (e, i)) := by
    rintro ⟨h, hne, hv, hconn⟩
    have hσ : (splice ρ.rot (e, i)).SameCycle h (ρ.rot (e, i)) :=
      (sameCycle_splice_iff ρ.rot hne hx).mpr
        (ρ.sameCycle h _ (hv.trans (ρ.vertex_rot (e, i)).symm))
    apply hdis
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr rfl))
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ hconn) (orbit_of_sameCycle_left hσ))
  refine ⟨c, hedge, fun hends ↦ ?_⟩
  simp only [c, decide_eq_decide] at hends
  fin_cases i
  · exact hnear (hends.mpr hfar)
  · exact hnear (hends.mp hfar)

/-- **The planar map of a bridgeless multigraph is bridgeless** in Gonthier's sense: in a
genus-zero rotation system no half-edge lies in the same face as the other half of its edge. -/
theorem isBridgelessMap_of_isBridgeless (ρ : RotationSystem G)
    (hp : IsPlanarMap ρ.rot (endFlip E)) (hb : G.IsBridgeless) :
    IsBridgelessMap ρ.rot (endFlip E) := by
  intro x hxf
  obtain ⟨c, hc, hne⟩ := exists_cut_of_sameCycle_face ρ hp x hxf
  exact hne (hb x.1 c hc)

/-! ### Step 2: Tait's edge colouring -/

/-- The colours `Fin 4` as the elements of the Klein four-group `Color = F₂ × F₂`. -/
def finFourToColor : Fin 4 → Color :=
  ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem finFourToColor_injective : Function.Injective finFourToColor := by
  decide

theorem color_eq_of_add_eq_zero {a b : Color} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by simp
    _ = (a + b) + b := by abel
    _ = b := by simp [h]

/-- **Tait's edge colouring**: an edge gets the sum, in the Klein group, of the colours of the
faces on its two sides (the faces of its two half-edges). -/
def taitColouring (k : HalfEdge E → Fin 4) (e : E) : Color :=
  finFourToColor (k (e, 0)) + finFourToColor (k (e, 1))

theorem taitColouring_eq (k : HalfEdge E → Fin 4) (h : HalfEdge E) :
    taitColouring k h.1 = finFourToColor (k h) + finFourToColor (k (endFlip E h)) := by
  rcases h with ⟨e, i⟩
  fin_cases i
  · rfl
  · exact add_comm _ _

/-- **Tait's colouring is proper** at every vertex of a cubic multigraph. -/
theorem properOff_taitColouring (ρ : RotationSystem G) (hc : ∀ v, G.degree v = 3)
    (k : HalfEdge E → Fin 4) (hk : IsFaceColouring ρ.rot (endFlip E) k) :
    G.ProperOff ∅ (taitColouring k) := by
  obtain ⟨hk1, hk2⟩ := hk
  let K : HalfEdge E → Color := fun h ↦ finFourToColor (k h)
  -- the corner after `y` at its vertex lies in the face of the other half of `y`
  have hKσ : ∀ y, K (ρ.rot y) = K (endFlip E y) := by
    intro y
    have := hk1 (endFlip E y)
    simp only [Perm.mul_apply, endFlip_endFlip] at this
    simp only [K, this]
  have hKne : ∀ y, K (ρ.rot y) ≠ K y := by
    intro y
    rw [hKσ]
    exact fun h ↦ hk2 y (finFourToColor_injective h)
  have hg : ∀ h : HalfEdge E, taitColouring k h.1 = K h + K (ρ.rot h) := by
    intro h
    rw [taitColouring_eq, hKσ]
  refine ⟨fun e _ h0 ↦ ?_, fun v _ h₁ h₂ _ _ heq ↦ ?_⟩
  · have := hg (e, 0)
    rw [h0] at this
    exact hKne (e, 0) (color_eq_of_add_eq_zero this.symm).symm
  · obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    apply Subtype.ext
    change a = b
    change taitColouring k a.1 = taitColouring k b.1 at heq
    rw [hg a, hg b] at heq
    obtain ⟨h3, hmem⟩ := rot_cubic ρ hc a
    rcases hmem b (hb.trans ha.symm) with rfl | rfl | rfl
    · rfl
    · exfalso
      rw [add_comm (K a)] at heq
      exact hKne (ρ.rot (ρ.rot a)) (by rw [h3]; exact add_left_cancel heq)
    · exfalso
      rw [h3, add_comm (K (ρ.rot (ρ.rot a)))] at heq
      exact hKne (ρ.rot a) (add_left_cancel heq).symm

end Graph

/-! ### Tait's direction of the four-colour theorem -/

/-- **Tait (1880).** The four-colour theorem for planar bridgeless maps implies that every
bridgeless planar cubic multigraph has a proper 3-edge-colouring. -/
theorem taitStatement_of_fourColourMap (h4 : FourColourMapStatement.{u₂}) :
    FlowPolynomial.Final.TaitStatement.{u₁, u₂} := by
  intro V E _ _ _ _ G hc hb hp
  obtain ⟨ρ, hρ⟩ := Planarity.isPlanar_iff_map.mp hp
  obtain ⟨k, hk⟩ := h4 (HalfEdge E) ρ.rot (endFlip E) endFlip_endFlip endFlip_ne hρ
    (isBridgelessMap_of_isBridgeless ρ hρ hb)
  exact ⟨taitColouring k, properOff_taitColouring ρ hc k hk⟩

/-- The same from Gonthier's hypermap statement. -/
theorem taitStatement_of_fourColourHypermap (h4 : FourColourHypermapStatement.{u₂}) :
    FlowPolynomial.Final.TaitStatement.{u₁, u₂} :=
  taitStatement_of_fourColourMap (fourColourMap_of_hypermap h4)

end GraphPuzzles.FourColour
