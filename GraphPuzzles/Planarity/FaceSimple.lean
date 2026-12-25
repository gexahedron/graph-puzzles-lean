module

public import GraphPuzzles.Planarity.Split

@[expose] public section

/-!
# Faces of 2-connected planar maps visit every vertex at most once

Vertex connectivity: `ConnectedAvoid G T` says that the vertices outside `T` are connected in
`G − T`, and `IsThreeConnected G` is Diestel's definition (`|V| > 3`, and `G − X` is connected for
every set `X` of at most two vertices).

In a planar map of a loopless 2-connected graph no face passes twice through the same vertex
(for plane graphs: faces of 2-connected plane graphs are bounded by cycles, Diestel,
Proposition 4.2.6).  The combinatorial proof splits the vertex at the two corners of the face:
this adds a vertex and a face, so by the Euler inequality it adds a component, and the vertex
was a cut vertex.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

section Connectivity

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Adjacency through edges satisfying `P`. -/
def EdgeAdj (G : LoopMultigraph V E) (P : E → Prop) (a b : V) : Prop :=
  ∃ f, P f ∧ G.endAt f 0 = a ∧ G.endAt f 1 = b

/-- Adjacency in `G − T`. -/
def AdjAvoid (G : LoopMultigraph V E) (T : V → Prop) : V → V → Prop :=
  EdgeAdj G fun f ↦ ¬ T (G.endAt f 0) ∧ ¬ T (G.endAt f 1)

/-- The vertices outside `T` are connected in `G − T`. -/
def ConnectedAvoid (G : LoopMultigraph V E) (T : V → Prop) : Prop :=
  ∀ a b, ¬ T a → ¬ T b → EqvGen (AdjAvoid G T) a b

/-- **3-connectivity** (Diestel, §1.4): more than three vertices, and `G − X` is connected for
every set `X` of at most two vertices. -/
def IsThreeConnected (G : LoopMultigraph V E) : Prop :=
  3 < Fintype.card V ∧ ∀ s t : V, ConnectedAvoid G fun z ↦ z = s ∨ z = t

theorem AdjAvoid.not_left {G : LoopMultigraph V E} {T : V → Prop} {a b : V}
    (h : AdjAvoid G T a b) : ¬ T a := by
  obtain ⟨f, ⟨h0, _⟩, rfl, rfl⟩ := h; exact h0

theorem AdjAvoid.not_right {G : LoopMultigraph V E} {T : V → Prop} {a b : V}
    (h : AdjAvoid G T a b) : ¬ T b := by
  obtain ⟨f, ⟨_, h1⟩, rfl, rfl⟩ := h; exact h1

theorem AdjAvoid.mono {G : LoopMultigraph V E} {T T' : V → Prop} (hT : ∀ z, T' z → T z)
    {a b : V} (h : AdjAvoid G T a b) : AdjAvoid G T' a b := by
  obtain ⟨f, ⟨h0, h1⟩, rfl, rfl⟩ := h
  exact ⟨f, ⟨fun h ↦ h0 (hT _ h), fun h ↦ h1 (hT _ h)⟩, rfl, rfl⟩

theorem eqvGen_mono {α : Type*} {r r' : α → α → Prop} (h : ∀ a b, r a b → r' a b) {a b : α}
    (hab : EqvGen r a b) : EqvGen r' a b := by
  induction hab with
  | rel a b hab => exact EqvGen.rel _ _ (h a b hab)
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

end Connectivity

/-! ### The dart-level statement -/

section Darts

variable {D W : Type*} [Fintype D] [DecidableEq D]

theorem natCard_quotient_le_of_le {X : Type*} [Finite X] (r r' : Setoid X)
    (hle : ∀ x y, r x y → r' x y) : Nat.card (Quotient r') ≤ Nat.card (Quotient r) := by
  refine Nat.card_le_card_of_surjective (Quotient.map id hle) fun q ↦ ?_
  induction q using Quotient.inductionOn with | h x => exact ⟨Quotient.mk _ x, rfl⟩

/-- Darts at vertices joined outside `w` are joined, as soon as darts at each vertex other than
`w` are joined and the two darts of each edge are joined. -/
theorem darts_of_avoid {r : D → D → Prop} (hr : Equivalence r) (α : Perm D) (vD : D → W) (w : W)
    (hα : ∀ c, r c (α c)) (hv : ∀ x y, vD x ≠ w → vD x = vD y → r x y) (x₀ : D) {a b : W}
    (hab : EqvGen (fun a b ↦ ∃ c, vD c = a ∧ vD (α c) = b ∧ a ≠ w ∧ b ≠ w) a b) :
    (∀ x, vD x = a → r x₀ x) ↔ (∀ x, vD x = b → r x₀ x) := by
  induction hab with
  | rel a b h =>
    obtain ⟨c, rfl, rfl, ha, hb⟩ := h
    constructor
    · intro hQ x hx
      exact hr.trans (hr.trans (hQ c rfl) (hα c)) (hv _ _ hb hx.symm)
    · intro hQ x hx
      exact hr.trans (hr.trans (hQ (α c) rfl) (hr.symm (hα c))) (hv _ _ ha hx.symm)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Faces are simple.** In a planar map of a loopless graph in which any two vertices other
than `w` are joined outside `w`, for every `w`, distinct darts of one face lie at distinct
vertices. -/
theorem face_simple {σ α : Perm D} (vD : D → W) (hαα : ∀ d, α (α d) = d)
    (hσv : ∀ d, vD (σ d) = vD d) (hσc : ∀ d d', vD d = vD d' → σ.SameCycle d d')
    (hloop : ∀ d, vD (α d) ≠ vD d)
    (h2 : ∀ w d d', vD d ≠ w → vD d' ≠ w →
      EqvGen (fun a b ↦ ∃ c, vD c = a ∧ vD (α c) = b ∧ a ≠ w ∧ b ≠ w) (vD d) (vD d'))
    (hp : IsPlanarMap σ α) {h h' : D} (hf : (σ * α).SameCycle h h') (hv : vD h = vD h') :
    h = h' := by
  by_contra hne
  set φ := σ * α with hφ
  set g := φ⁻¹ h
  set g' := φ⁻¹ h'
  set c := α g
  set c' := α g'
  have hai : ∀ z, φ (φ⁻¹ z) = z := fun z ↦ by simp only [Perm.coe_inv, Equiv.apply_symm_apply]
  have hc : σ c = h := by
    change σ (α (φ⁻¹ h)) = h
    rw [← Perm.mul_apply, ← hφ, hai]
  have hc' : σ c' = h' := by
    change σ (α (φ⁻¹ h')) = h'
    rw [← Perm.mul_apply, ← hφ, hai]
  have hcc' : c ≠ c' := fun h1 ↦ hne (by rw [← hc, ← hc', h1])
  have hvc : vD c = vD c' := by rw [← hσv c, ← hσv c', hc, hc', hv]
  set w := vD c with hw
  have hsc : σ.SameCycle c c' := hσc c c' hvc
  set σ' := σ * swap c c' with hσ'
  -- one more vertex
  have nV := numCycles_mul_swap_eq_add_one σ hsc hcc'
  -- one more face
  have hφ' : σ' * α = φ * swap g g' := by
    rw [hσ', mul_swap_mul_eq, inv_apply_of_involutive hαα, inv_apply_of_involutive hαα]
    simp only [c, c', hαα, hφ]
  have hgg' : g ≠ g' := fun h1 ↦ hne (by rw [← hai h, ← hai h']; exact congrArg φ h1)
  have hfg : φ.SameCycle g g' := by
    have h1 : φ.SameCycle g h := ⟨1, by simp [g]⟩
    have h2 : φ.SameCycle g' h' := ⟨1, by simp [g']⟩
    exact h1.trans (hf.trans h2.symm)
  have nF := numCycles_mul_swap_eq_add_one φ hfg hgg'
  have heul := euler_inequality σ' α hαα
  rw [hφ', nF, nV] at heul
  -- the orbits do not change
  have hσ'v : ∀ d, vD (σ' d) = vD d := invariant_mul_swap σ vD hσv hvc
  have hnot' : ¬ σ'.SameCycle c c' := not_sameCycle_mul_swap σ hsc hcc'
  have hσσ' : σ' * swap c c' = σ := by rw [hσ', mul_assoc, swap_mul_self, mul_one]
  have hrot' : ∀ x y, vD x ≠ w → vD x = vD y → σ'.SameCycle x y := by
    intro x y hx hxy
    have := (sameCycle_mul_swap_iff σ' hnot' x y).mp (hσσ' ▸ hσc x y hxy)
    have hxc : ¬ σ'.SameCycle x c := fun h1 ↦ hx (SameCycle.of_steps
      (R := fun a b ↦ vD a = vD b) ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      (fun z ↦ (hσ'v z).symm) h1)
    have hxc' : ¬ σ'.SameCycle x c' := fun h1 ↦ hx (by
      rw [hvc]
      exact SameCycle.of_steps (R := fun a b ↦ vD a = vD b)
        ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ (fun z ↦ (hσ'v z).symm) h1)
    rcases this with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 hxc
    · exact absurd h1 hxc'
  have hr' := EqvGen.equivalence (mapStep σ' α)
  have hαstep : ∀ d, EqvGen (mapStep σ' α) d (α d) := fun d ↦ EqvGen.rel _ _ (Or.inr rfl)
  have hhh' : EqvGen (mapStep σ' α) h h' := by
    have hvh : vD h = w := by rw [← hc, hσv]
    have hz : vD (α h) ≠ w := by rw [← hvh]; exact hloop h
    have hz' : vD (α h') ≠ w := by rw [← hvh, hv]; exact hloop h'
    have hchain := h2 w (α h) (α h') hz hz'
    have key := (darts_of_avoid hr' α vD w hαstep
      (fun x y hx hxy ↦ orbit_of_sameCycle_left (hrot' x y hx hxy)) (α h) hchain).mp
      (fun x hx ↦ orbit_of_sameCycle_left (hrot' _ _ hz hx.symm)) (α h') rfl
    exact hr'.trans (hαstep h) (hr'.trans key (hr'.symm (hαstep h')))
  have hle : ∀ x y, EqvGen (mapStep σ α) x y → EqvGen (mapStep σ' α) x y := by
    intro x y hxy
    refine eqvGen_le_of_steps hr' (fun u v huv ↦ ?_) hxy
    rcases huv with rfl | rfl
    · by_cases h1 : u = c
      · subst h1
        rw [hc]
        exact hr'.trans (EqvGen.rel _ _ (Or.inl rfl)) (by
          rw [hσ', Perm.mul_apply, swap_apply_left, hc']; exact hr'.symm hhh')
      by_cases h2 : u = c'
      · subst h2
        rw [hc']
        exact hr'.trans (EqvGen.rel _ _ (Or.inl rfl)) (by
          rw [hσ', Perm.mul_apply, swap_apply_right, hc]; exact hhh')
      have : σ' u = σ u := by rw [hσ', Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      rw [← this]
      exact EqvGen.rel _ _ (Or.inl rfl)
    · exact EqvGen.rel _ _ (Or.inr rfl)
  have hno := natCard_quotient_le_of_le (orbitSetoid σ α) (orbitSetoid σ' α) hle
  have hp' : numCycles σ + numCycles φ = numCycles α + 2 * numOrbits σ α := hp
  unfold numOrbits at hp' heul
  omega

end Darts

/-! ### The multigraph statement -/

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Faces of a planar rotation system of a loopless 2-connected multigraph visit every vertex at
most once: distinct half-edges of one face lie at distinct vertices. -/
theorem RotationSystem.face_simple {G : LoopMultigraph V E} (ρ : RotationSystem G)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) (hloop : ∀ f, G.endAt f 0 ≠ G.endAt f 1)
    (h2 : ∀ w, ConnectedAvoid G fun z ↦ z = w) {h h' : HalfEdge E}
    (hf : (ρ.rot * endFlip E).SameCycle h h') (hv : G.vertex h = G.vertex h') : h = h' := by
  refine Planarity.face_simple G.vertex endFlip_endFlip ρ.vertex_rot ρ.sameCycle ?_ ?_ hρ hf hv
  · rintro ⟨f, i⟩
    fin_cases i
    · exact (hloop f).symm
    · exact hloop f
  · intro w d d' hd hd'
    refine eqvGen_mono (fun a b hab ↦ ?_) (h2 w _ _ hd hd')
    obtain ⟨f, ⟨h0, h1⟩, rfl, rfl⟩ := hab
    exact ⟨(f, 0), rfl, rfl, h0, h1⟩

end Graph

end GraphPuzzles.Planarity
