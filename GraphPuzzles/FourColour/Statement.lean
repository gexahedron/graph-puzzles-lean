module

public import GraphPuzzles.Planarity.Map

@[expose] public section

/-!
# The four-colour theorem for planar maps, in Gonthier's hypermap form

This file only states the four-colour theorem; it is not proved in this project.

## Gonthier's statement

G. Gonthier, *Formal proof — the four-colour theorem*, Notices AMS 55 (2008), 1382–1393, and the
Coq development `fourcolor` (files `hypermap.v`, `geometry.v`, `color.v`, `fourcolor.v`).

A *hypermap* is a finite set of darts with three permutations `edge`, `node`, `face` satisfying
`node (face (edge x)) = x` for every dart (`cancel3 edge node face`).  Its cycles are the edges,
nodes and faces; its components are the classes of the relation `glink`
(`y = edge x ∨ y = node x ∨ y = face x`).  With `C` components, `d` darts and `E`, `N`, `F`
cycles of `edge`, `node`, `face`,

* `euler_lhs = 2·C + d`, `euler_rhs = E + N + F`, `genus = (euler_lhs - euler_rhs) / 2`,
  and the hypermap is **planar** if `genus = 0`;
* it is **bridgeless** if no dart `x` lies in the same face as `edge x`;
* it is **four-colourable** if there is a map `k` from darts to the four colours with
  `k (face x) = k x` (faces are coloured) and `k (edge x) ≠ k x` (the two darts of an edge lie in
  differently coloured faces).

Gonthier's theorem `four_color_hypermap` says that every planar bridgeless hypermap is
four-colourable.  It is stated below as `FourColourHypermapStatement`.

## The statement over this project's maps

The planarity lane (`GraphPuzzles/Planarity/Map.lean`) models a combinatorial map as a pair of
permutations `(σ, α)` of a finite dart type: `σ` the vertex rotation, `α` the edge involution;
the faces are the cycles of `σ * α` (`x ↦ σ (α x)`), and `IsPlanarMap σ α` is the Euler equation
`#cycles σ + #cycles (σ * α) = #cycles α + 2·#components`.

`FourColourMapStatement` is Gonthier's statement restricted to maps, i.e. to hypermaps whose
edge permutation is a fixed-point-free involution, written in this model.  The dictionary is

* Gonthier's `edge` is `α`;
* Gonthier's `face` is `σ * α`;
* Gonthier's `node` is `σ⁻¹`: then `node (face (edge x)) = σ⁻¹ (σ (α (α x))) = x`.

So the node permutation of the hypermap is the *inverse* of the rotation `σ` (this is the only
convention change; it does not change the vertex cycles, only their orientation), and the faces
are literally the same.  `fourColourMap_of_hypermap` proves that Gonthier's statement implies the
map statement; any proof of the four-colour theorem in Gonthier's form can therefore be plugged
into `GraphPuzzles/FourColour/Tait.lean`.

Remarks on the hypotheses of `FourColourMapStatement`:

* `∀ x, α x ≠ x` is implied by bridgelessness (`x` and `α x = x` would lie in the same face); it
  is kept so that `(σ, α)` is visibly a map (every edge has two darts).
* For a fixed-point-free involution, `IsPlanarMap σ α` is exactly Gonthier's `genus = 0`
  (the number of darts is `2·#cycles α`), see `hypermapOfMap_planar`.
* The colours are `Fin 4`; Gonthier's colour type has four elements `Color0, …, Color3`.
-/

namespace GraphPuzzles.FourColour

open Equiv Relation GraphPuzzles.Planarity

universe u

section Map

variable {D : Type u}

/-- **Bridgeless map** (Gonthier's `bridgeless`): no dart lies in the same face as its edge
mate.  Faces are the cycles of `σ * α`. -/
def IsBridgelessMap (σ α : Perm D) : Prop :=
  ∀ x, ¬ (σ * α).SameCycle x (α x)

/-- **Face four-colouring** of the map `(σ, α)` (Gonthier's `coloring`): constant on faces, and
different on the two darts of every edge. -/
def IsFaceColouring (σ α : Perm D) (k : D → Fin 4) : Prop :=
  (∀ x, k ((σ * α) x) = k x) ∧ ∀ x, k (α x) ≠ k x

end Map

/-- **The four-colour theorem for planar maps** (Gonthier's `four_color_hypermap`, restricted to
maps, in the map model of `GraphPuzzles.Planarity`): every finite planar bridgeless map `(σ, α)`,
with `α` a fixed-point-free involution, has a face four-colouring.

This is NOT proved in this project; it is the hypothesis of
`FourColour.taitStatement_of_fourColourMap`. -/
def FourColourMapStatement : Prop :=
  ∀ (D : Type u) [Fintype D] [DecidableEq D] (σ α : Perm D),
    (∀ x, α (α x) = x) → (∀ x, α x ≠ x) → IsPlanarMap σ α → IsBridgelessMap σ α →
      ∃ k : D → Fin 4, IsFaceColouring σ α k

/-! ### Gonthier's hypermaps -/

/-- A hypermap (Gonthier, `hypermap.v`): three permutations of the darts with
`node ∘ face ∘ edge = id` (`cancel3 edge node face`). -/
structure Hypermap (D : Type u) where
  edge : Perm D
  node : Perm D
  face : Perm D
  cancel3 : ∀ x, node (face (edge x)) = x

namespace Hypermap

variable {D : Type u} (H : Hypermap D)

/-- Gonthier's `glink`: one step along the edge, node or face permutation. -/
def glink (x y : D) : Prop :=
  y = H.edge x ∨ y = H.node x ∨ y = H.face x

/-- The number of connected components (Gonthier's `n_comp glink`). -/
noncomputable def numComponents : ℕ :=
  Nat.card (Quotient (EqvGen.setoid H.glink))

/-- Gonthier's `euler_lhs`: twice the number of components plus the number of darts. -/
noncomputable def eulerLhs [Fintype D] : ℕ :=
  2 * H.numComponents + Fintype.card D

/-- Gonthier's `euler_rhs`: the numbers of edges, nodes and faces (cycles of the three
permutations). -/
noncomputable def eulerRhs : ℕ :=
  numCycles H.edge + numCycles H.node + numCycles H.face

/-- Gonthier's `genus`: `(euler_lhs - euler_rhs) / 2` (truncated subtraction and division, as
in `hypermap.v`). -/
noncomputable def genus [Fintype D] : ℕ :=
  (H.eulerLhs - H.eulerRhs) / 2

/-- Gonthier's `planar`: genus zero. -/
def Planar [Fintype D] : Prop :=
  H.genus = 0

/-- Gonthier's `bridgeless`: no dart lies in the same face as its image under `edge`. -/
def Bridgeless : Prop :=
  ∀ x, ¬ H.face.SameCycle x (H.edge x)

/-- Gonthier's `four_colorable`: a colouring constant on faces and different across edges. -/
def FourColourable : Prop :=
  ∃ k : D → Fin 4, (∀ x, k (H.edge x) ≠ k x) ∧ ∀ x, k (H.face x) = k x

end Hypermap

/-- **The four-colour theorem**, Gonthier's `four_color_hypermap`: every planar bridgeless
hypermap is four-colourable.  NOT proved in this project. -/
def FourColourHypermapStatement : Prop :=
  ∀ (D : Type u) [Fintype D] [DecidableEq D] (H : Hypermap D),
    H.Planar → H.Bridgeless → H.FourColourable

/-! ### From maps to hypermaps -/

section ToHypermap

variable {D : Type u}

/-- The hypermap of a map `(σ, α)`: `edge = α`, `node = σ⁻¹`, `face = σ * α`. -/
def hypermapOfMap (σ α : Perm D) (hα : ∀ x, α (α x) = x) : Hypermap D where
  edge := α
  node := σ⁻¹
  face := σ * α
  cancel3 x := by simp [Perm.mul_apply, hα]

theorem numCycles_inv [Finite D] (π : Perm D) : numCycles π⁻¹ = numCycles π := by
  unfold numCycles
  congr 2
  ext x y
  exact Perm.sameCycle_inv

/-- A fixed-point-free involution has exactly half as many cycles as points. -/
theorem card_eq_two_mul_numCycles [Fintype D] {α : Perm D} (hα : ∀ x, α (α x) = x)
    (hfix : ∀ x, α x ≠ x) : Fintype.card D = 2 * numCycles α := by
  classical
  have hle := natCard_le_two_mul_numCycles hα
  rw [Nat.card_eq_fintype_card] at hle
  refine le_antisymm hle ?_
  let s := Perm.SameCycle.setoid α
  let f : Quotient s × Bool → D := fun p ↦ if p.2 then p.1.out else α p.1.out
  have hcls : ∀ q : Quotient s, Quotient.mk s q.out = q := Quotient.out_eq
  have hrel : ∀ y, α.SameCycle y (α y) := fun y ↦ ⟨1, by simp⟩
  have hf : Function.Injective f := by
    rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h
    -- the classes agree in all cases
    have hq : q₁ = q₂ := by
      rw [← hcls q₁, ← hcls q₂]
      refine Quotient.sound ?_
      change α.SameCycle q₁.out q₂.out
      cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      · rw [α.injective h]
      · rw [← h]; exact hrel _
      · rw [h]; exact (hrel _).symm
      · rw [h]
    subst hq
    cases b₁ <;> cases b₂
    · rfl
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h (hfix _)
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h.symm (hfix _)
    · rfl
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := D)] at this
  change 2 * Nat.card (Quotient s) ≤ _
  omega

theorem glink_eqvGen_iff (σ α : Perm D) (hα : ∀ x, α (α x) = x) [Finite D] (x y : D) :
    EqvGen (hypermapOfMap σ α hα).glink x y ↔ EqvGen (mapStep σ α) x y := by
  constructor
  · refine eqvGen_of_steps fun a b hab ↦ ?_
    rcases hab with rfl | rfl | rfl
    · exact EqvGen.rel _ _ (Or.inr rfl)
    · refine EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl ?_))
      change a = σ (σ⁻¹ a)
      simp
    · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr rfl)) (EqvGen.rel _ _ (Or.inl rfl))
  · refine eqvGen_of_steps fun a b hab ↦ ?_
    rcases hab with rfl | rfl
    · refine EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr (Or.inl ?_)))
      change a = σ⁻¹ (σ a)
      simp
    · exact EqvGen.rel _ _ (Or.inl rfl)

theorem numComponents_hypermapOfMap [Finite D] (σ α : Perm D) (hα : ∀ x, α (α x) = x) :
    (hypermapOfMap σ α hα).numComponents = numOrbits σ α := by
  unfold Hypermap.numComponents numOrbits
  congr 2
  ext x y
  exact glink_eqvGen_iff σ α hα x y

/-- For a map, the Euler equation `IsPlanarMap` is Gonthier's genus-zero condition. -/
theorem hypermapOfMap_planar [Fintype D] {σ α : Perm D} (hα : ∀ x, α (α x) = x)
    (hfix : ∀ x, α x ≠ x) (hp : IsPlanarMap σ α) : (hypermapOfMap σ α hα).Planar := by
  have h1 := card_eq_two_mul_numCycles hα hfix
  have h2 := numComponents_hypermapOfMap σ α hα
  have h3 := numCycles_inv σ
  unfold IsPlanarMap at hp
  unfold Hypermap.Planar Hypermap.genus Hypermap.eulerLhs Hypermap.eulerRhs
  change (2 * (hypermapOfMap σ α hα).numComponents + Fintype.card D -
    (numCycles α + numCycles σ⁻¹ + numCycles (σ * α))) / 2 = 0
  rw [h2, h3, h1]
  omega

/-- **Gonthier's form implies the map form.** -/
theorem fourColourMap_of_hypermap (h : FourColourHypermapStatement.{u}) :
    FourColourMapStatement.{u} := by
  intro D _ _ σ α hα hfix hp hb
  obtain ⟨k, hk1, hk2⟩ := h D (hypermapOfMap σ α hα) (hypermapOfMap_planar hα hfix hp) hb
  exact ⟨k, hk2, hk1⟩

end ToHypermap

end GraphPuzzles.FourColour
