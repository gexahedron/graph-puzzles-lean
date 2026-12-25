module

public import GraphPuzzles.Planarity.Contractible
public import Mathlib.GroupTheory.Perm.Cycle.Factors

@[expose] public section

/-!
# `K₄` is planar

An explicit rotation system of `K₄` with four faces (a finite check), and the base case of the
induction: a simple multigraph on four vertices is a subgraph of `K₄`, hence planar.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

/-- The complete graph `K₄`: one edge `(a, b)` with `a < b` from `a` to `b`. -/
def K4 : LoopMultigraph (Fin 4) {p : Fin 4 × Fin 4 // p.1 < p.2} :=
  ⟨fun e k ↦ if k = 0 then e.1.1 else e.1.2⟩

/-- The half-edge of `K₄` from `u` to `w`. -/
def k4Dart (u w : Fin 4) : HalfEdge {p : Fin 4 × Fin 4 // p.1 < p.2} :=
  if h : u < w then (⟨(u, w), h⟩, 0) else if h' : w < u then (⟨(w, u), h'⟩, 1)
  else (⟨(0, 1), by decide⟩, 0)

/-- The successor of `w` in the rotation at `u` (the plane drawing with `0` in the middle). -/
def k4Next : Fin 4 → Fin 4 → Fin 4 := ![![0, 2, 3, 1], ![3, 0, 0, 2], ![1, 3, 0, 0], ![2, 0, 1, 0]]

/-- The predecessor of `w` in the rotation at `u`. -/
def k4Prev : Fin 4 → Fin 4 → Fin 4 := ![![0, 3, 1, 2], ![2, 0, 3, 0], ![3, 0, 0, 1], ![1, 2, 0, 0]]

/-- The rotation of `K₄`. -/
def k4Rot : Perm (HalfEdge {p : Fin 4 × Fin 4 // p.1 < p.2}) where
  toFun d := k4Dart (K4.vertex d) (k4Next (K4.vertex d) (K4.vertex (endFlip _ d)))
  invFun d := k4Dart (K4.vertex d) (k4Prev (K4.vertex d) (K4.vertex (endFlip _ d)))
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem k4Rot_vertex : ∀ h, K4.vertex (k4Rot h) = K4.vertex h := by decide

theorem k4Rot_sameCycle' : ∀ h h', K4.vertex h ≠ K4.vertex h' ∨ k4Rot.SameCycle h h' := by
  decide

theorem k4Rot_sameCycle (h h') (hv : K4.vertex h = K4.vertex h') : k4Rot.SameCycle h h' :=
  (k4Rot_sameCycle' h h').resolve_left (not_not_intro hv)

/-- The planar rotation system of `K₄`. -/
def k4Rotation : RotationSystem K4 where
  rot := k4Rot
  vertex_rot := k4Rot_vertex
  sameCycle := k4Rot_sameCycle

theorem isPlanar_K4 : IsPlanar K4 := by
  refine ⟨k4Rotation, ?_⟩
  have hle := k4Rotation.euler_le
  -- one component
  have hc : numComponents K4 ≤ 1 := by
    unfold numComponents
    refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ ?_⟩
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rename_i a b
    have h0 : ∀ v : Fin 4, EqvGen (Adj K4) 0 v := by
      intro v
      fin_cases v
      · exact EqvGen.refl _
      · exact EqvGen.rel _ _ ⟨⟨(0, 1), by decide⟩, rfl, rfl⟩
      · exact EqvGen.rel _ _ ⟨⟨(0, 2), by decide⟩, rfl, rfl⟩
      · exact EqvGen.rel _ _ ⟨⟨(0, 3), by decide⟩, rfl, rfl⟩
    exact Quotient.sound ((h0 a).symm.trans _ _ _ (h0 b))
  -- four faces
  have hf : 4 ≤ k4Rotation.numFaces := by
    unfold RotationSystem.numFaces numCycles
    let r : Fin 4 → HalfEdge {p : Fin 4 × Fin 4 // p.1 < p.2} :=
      ![(⟨(0, 1), by decide⟩, 0), (⟨(0, 1), by decide⟩, 1), (⟨(0, 2), by decide⟩, 1),
        (⟨(1, 2), by decide⟩, 0)]
    have hr : ∀ i j, (k4Rot * endFlip _).SameCycle (r i) (r j) → i = j := by decide +kernel
    have hinj : Function.Injective fun i ↦
        (Quotient.mk (Perm.SameCycle.setoid (k4Rotation.rot * endFlip _)) (r i)) :=
      fun i j h ↦ hr i j (Quotient.exact h)
    have := Nat.card_le_card_of_injective _ hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  have hV : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hE : Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2} = 6 := by decide
  rw [hV, hE] at hle ⊢
  omega

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- **Base case.** A simple multigraph with four vertices is planar. -/
theorem isPlanar_of_card_four (hs : IsSimple G) (h4 : Fintype.card V = 4) : IsPlanar G := by
  classical
  set ε : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
  have hne : ∀ f, ε (G.endAt f 0) ≠ ε (G.endAt f 1) := fun f h ↦ hs.1 f (ε.injective h)
  have hlt : ∀ f, ¬ ε (G.endAt f 0) < ε (G.endAt f 1) → ε (G.endAt f 1) < ε (G.endAt f 0) :=
    fun f h ↦ lt_of_le_of_ne (not_lt.mp h) (Ne.symm (hne f))
  let φ : SubgraphEmbedding G K4 :=
    { vertexMap := ε
      vertexMap_injective := ε.injective
      edgeMap := fun f ↦ if h : ε (G.endAt f 0) < ε (G.endAt f 1) then
          ⟨(ε (G.endAt f 0), ε (G.endAt f 1)), h⟩
        else ⟨(ε (G.endAt f 1), ε (G.endAt f 0)), hlt f h⟩
      edgeMap_injective := by
        intro f f' h
        simp only at h
        split_ifs at h with h1 h2 h2
        · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
          exact hs.2 f f' 0 0 (ε.injective h.1) (ε.injective h.2)
        · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
          exact hs.2 f f' 0 1 (ε.injective h.1) (ε.injective h.2)
        · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
          exact hs.2 f f' 1 0 (ε.injective h.1) (ε.injective h.2)
        · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
          exact hs.2 f f' 1 1 (ε.injective h.1) (ε.injective h.2)
      endMap := fun f ↦ if ε (G.endAt f 0) < ε (G.endAt f 1) then Equiv.refl _ else swap 0 1
      map_endAt := by
        intro f i
        by_cases h : ε (G.endAt f 0) < ε (G.endAt f 1)
        · simp only [dite_eq_left h, ite_eq_left h, K4]
          fin_cases i <;> rfl
        · simp only [dite_eq_right h, ite_eq_right h, K4]
          fin_cases i <;> rfl }
  exact isPlanar_K4.of_embedding φ

end GraphPuzzles.Planarity
