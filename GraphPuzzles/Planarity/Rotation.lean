module

public import GraphPuzzles.Planarity.MapOps
public import GraphPuzzles.Graph.Model
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Rotation systems and planarity of finite multigraphs

A *rotation system* of a `LoopMultigraph V E` is a permutation `rot` of the half-edges
`E × Fin 2` that fixes the vertex of every half-edge and permutes the half-edges at each vertex
cyclically (it has a single cycle on them).  Together with the end reversal `endFlip` it is a
combinatorial map; its faces are the cycles of `rot * endFlip`.

A multigraph is **planar** if some rotation system satisfies Euler's formula
`|V| - |E| + F = 2·c`, where `c` is the number of connected components and `F` the number of
faces, an isolated vertex contributing one face.  By the Euler inequality (`Map.lean`) every
component of every rotation system satisfies `V - E + F ≤ 2`, so the global equation says that
every component is embedded with genus zero, which is the standard combinatorial definition of
planarity (Mohar–Thomassen, *Graphs on Surfaces*, §3.2–3.3; Gross–Tucker §3.2).
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

universe u v

variable {V : Type u} {E : Type v}

/-- Reversal of the two numbered ends of every edge, as a permutation of half-edges. -/
def endFlip (E : Type v) : Perm (HalfEdge E) where
  toFun h := (h.1, Fin.rev h.2)
  invFun h := (h.1, Fin.rev h.2)
  left_inv h := by simp
  right_inv h := by simp

@[simp] theorem endFlip_apply (h : HalfEdge E) : endFlip E h = (h.1, Fin.rev h.2) := rfl

@[simp] theorem endFlip_endFlip (h : HalfEdge E) : endFlip E (endFlip E h) = h := by simp

theorem endFlip_ne (h : HalfEdge E) : endFlip E h ≠ h := by
  rcases h with ⟨e, i⟩
  fin_cases i <;> simp [Prod.ext_iff]

variable [Fintype V] [Fintype E]

/-- A rotation system: a cyclic order of the half-edges at every vertex. -/
structure RotationSystem (G : LoopMultigraph V E) where
  /-- The successor of a half-edge in the cyclic order at its vertex. -/
  rot : Perm (HalfEdge E)
  vertex_rot : ∀ h, G.vertex (rot h) = G.vertex h
  /-- The half-edges at a vertex form a single cycle of `rot`. -/
  sameCycle : ∀ h h', G.vertex h = G.vertex h' → rot.SameCycle h h'

/-- Two vertices are adjacent if some edge has them as its two ends. -/
def Adj (G : LoopMultigraph V E) (u w : V) : Prop :=
  ∃ e, G.endAt e 0 = u ∧ G.endAt e 1 = w

/-- The number of connected components of a multigraph, isolated vertices included. -/
noncomputable def numComponents (G : LoopMultigraph V E) : ℕ :=
  Nat.card (Quotient (EqvGen.setoid (Adj G)))

/-- A vertex is isolated if no half-edge is attached to it. -/
def IsIsolated (G : LoopMultigraph V E) (w : V) : Prop :=
  ∀ h : HalfEdge E, G.vertex h ≠ w

/-- The number of isolated vertices. -/
noncomputable def numIsolated (G : LoopMultigraph V E) : ℕ :=
  Nat.card {w // IsIsolated G w}

/-- The number of faces of a rotation system: the cycles of `rot * endFlip`, together with one
face for every isolated vertex. -/
noncomputable def RotationSystem.numFaces {G : LoopMultigraph V E} (ρ : RotationSystem G) : ℕ :=
  numCycles (ρ.rot * endFlip E) + numIsolated G

/-- **Planarity.** A finite multigraph is planar if it has a rotation system satisfying Euler's
formula `|V| - |E| + F = 2·c` (`c` components, `F` faces). -/
def IsPlanar (G : LoopMultigraph V E) : Prop :=
  ∃ ρ : RotationSystem G,
    (Fintype.card V : ℤ) - Fintype.card E + ρ.numFaces = 2 * numComponents G

/-! ### Counting vertices, edges and components through the map -/

section Counting

variable {G : LoopMultigraph V E}

theorem RotationSystem.vertex_eq_of_sameCycle (ρ : RotationSystem G) {h h' : HalfEdge E}
    (hh : ρ.rot.SameCycle h h') : G.vertex h = G.vertex h' :=
  SameCycle.of_steps (R := fun a b ↦ G.vertex a = G.vertex b)
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
    (fun z ↦ (ρ.vertex_rot z).symm) hh

theorem RotationSystem.sameCycle_iff (ρ : RotationSystem G) (h h' : HalfEdge E) :
    ρ.rot.SameCycle h h' ↔ G.vertex h = G.vertex h' :=
  ⟨ρ.vertex_eq_of_sameCycle, ρ.sameCycle h h'⟩

/-- Vertex cycles of a rotation system are the non-isolated vertices. -/
theorem RotationSystem.numCycles_add_numIsolated (ρ : RotationSystem G) :
    numCycles ρ.rot + numIsolated G = Fintype.card V := by
  classical
  let f : Quotient (Perm.SameCycle.setoid ρ.rot) → {w // ¬ IsIsolated G w} :=
    Quotient.lift (fun h ↦ ⟨G.vertex h, fun hw ↦ hw h rfl⟩)
      (fun a b hab ↦ Subtype.ext (ρ.vertex_eq_of_sameCycle hab))
  have hf : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h a => ?_
      induction q₂ using Quotient.inductionOn with | h b => ?_
      exact Quotient.sound (ρ.sameCycle a b (congrArg Subtype.val hq))
    · rintro ⟨w, hw⟩
      unfold IsIsolated at hw
      push Not at hw
      obtain ⟨h, rfl⟩ := hw
      exact ⟨Quotient.mk _ h, rfl⟩
  unfold numCycles numIsolated
  rw [Nat.card_eq_of_bijective f hf, ← Nat.card_eq_fintype_card, add_comm,
    ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

theorem sameCycle_endFlip_iff (h h' : HalfEdge E) :
    (endFlip E).SameCycle h h' ↔ h.1 = h'.1 := by
  constructor
  · intro hh
    exact SameCycle.of_steps (R := fun a b : HalfEdge E ↦ a.1 = b.1)
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ (fun z ↦ rfl) hh
  · intro he
    rcases h with ⟨e, i⟩
    rcases h' with ⟨e', i'⟩
    simp only at he
    subst he
    by_cases hi : i = i'
    · subst hi; exact Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      simp only [zpow_one, endFlip_apply, Prod.mk.injEq, true_and]
      fin_cases i <;> fin_cases i' <;> simp_all

/-- The edge involution has one cycle per edge. -/
theorem numCycles_endFlip : numCycles (endFlip E) = Fintype.card E := by
  classical
  unfold numCycles
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.lift (fun h : HalfEdge E ↦ h.1)
    (fun a b hab ↦ (sameCycle_endFlip_iff a b).mp hab)) ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h a => ?_
    induction q₂ using Quotient.inductionOn with | h b => ?_
    exact Quotient.sound ((sameCycle_endFlip_iff a b).mpr hq)
  · intro e
    exact ⟨Quotient.mk _ (e, 0), rfl⟩

theorem adj_of_orbit (ρ : RotationSystem G) {h h' : HalfEdge E}
    (hh : EqvGen (mapStep ρ.rot (endFlip E)) h h') : EqvGen (Adj G) (G.vertex h) (G.vertex h') := by
  refine eqvGen_le_of_steps (p := fun a b ↦ EqvGen (Adj G) (G.vertex a) (G.vertex b))
    ⟨fun _ ↦ EqvGen.refl _, fun h ↦ EqvGen.symm _ _ h, fun h1 h2 ↦ EqvGen.trans _ _ _ h1 h2⟩
    (fun a b hab ↦ ?_) hh
  rcases hab with rfl | rfl
  · rw [ρ.vertex_rot]; exact EqvGen.refl _
  · rcases a with ⟨e, i⟩
    fin_cases i
    · exact EqvGen.rel _ _ ⟨e, rfl, rfl⟩
    · exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨e, rfl, rfl⟩)

/-- Components of the multigraph versus components of the map. -/
theorem eqvGen_adj_iff (ρ : RotationSystem G) (a b : V) :
    EqvGen (Adj G) a b ↔ a = b ∨ ∃ h h' : HalfEdge E, G.vertex h = a ∧ G.vertex h' = b ∧
      EqvGen (mapStep ρ.rot (endFlip E)) h h' := by
  constructor
  · intro hab
    refine eqvGen_le_of_steps (p := fun a b ↦ a = b ∨ ∃ h h' : HalfEdge E, G.vertex h = a ∧
      G.vertex h' = b ∧ EqvGen (mapStep ρ.rot (endFlip E)) h h') ⟨?_, ?_, ?_⟩ ?_ hab
    · exact fun _ ↦ Or.inl rfl
    · rintro x y (rfl | ⟨h, h', hx, hy, hh⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h', h, hy, hx, EqvGen.symm _ _ hh⟩
    · rintro x y z (rfl | ⟨h1, h2, hx, hy, hh⟩) (rfl | ⟨h3, h4, hy', hz, hh'⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h4, hy', hz, hh'⟩
      · exact Or.inr ⟨h1, h2, hx, hy, hh⟩
      · refine Or.inr ⟨h1, h4, hx, hz, EqvGen.trans _ _ _ hh (EqvGen.trans _ _ _ ?_ hh')⟩
        exact orbit_of_sameCycle_left (ρ.sameCycle h2 h3 (hy.trans hy'.symm))
    · rintro x y ⟨e, rfl, rfl⟩
      refine Or.inr ⟨(e, 0), (e, 1), rfl, rfl, EqvGen.rel _ _ (Or.inr ?_)⟩
      rfl
  · rintro (rfl | ⟨h, h', rfl, rfl, hh⟩)
    · exact EqvGen.refl _
    · exact adj_of_orbit ρ hh

/-- Components of the multigraph are the components of the map and the isolated vertices. -/
theorem RotationSystem.numOrbits_add_numIsolated (ρ : RotationSystem G) :
    numOrbits ρ.rot (endFlip E) + numIsolated G = numComponents G := by
  classical
  let f : Quotient (orbitSetoid ρ.rot (endFlip E)) ⊕ {w // IsIsolated G w} →
      Quotient (EqvGen.setoid (Adj G)) :=
    Sum.elim (Quotient.lift (fun h ↦ Quotient.mk (EqvGen.setoid (Adj G)) (G.vertex h))
      (fun a b hab ↦ Quotient.sound (adj_of_orbit ρ hab)))
      (fun w ↦ Quotient.mk _ w.1)
  have hf : Function.Bijective f := by
    constructor
    · rintro (q₁ | ⟨u, hu⟩) (q₂ | ⟨w, hw⟩) hq
      · induction q₁ using Quotient.inductionOn with | h a => ?_
        induction q₂ using Quotient.inductionOn with | h b => ?_
        have hab : EqvGen (Adj G) (G.vertex a) (G.vertex b) := Quotient.exact hq
        congr 1
        refine Quotient.sound ?_
        rcases (eqvGen_adj_iff ρ _ _).mp hab with h | ⟨h, h', h1, h2, hh⟩
        · exact orbit_of_sameCycle_left (ρ.sameCycle a b h)
        · exact EqvGen.trans _ _ _ (orbit_of_sameCycle_left (ρ.sameCycle a h h1.symm))
            (EqvGen.trans _ _ _ hh (orbit_of_sameCycle_left (ρ.sameCycle h' b h2)))
      · induction q₁ using Quotient.inductionOn with | h a => ?_
        have hab : EqvGen (Adj G) (G.vertex a) w := Quotient.exact hq
        rcases (eqvGen_adj_iff ρ _ _).mp hab with h | ⟨h, h', _, h2, _⟩
        · exact absurd h (hw a)
        · exact absurd h2 (hw h')
      · induction q₂ using Quotient.inductionOn with | h b => ?_
        have hab : EqvGen (Adj G) u (G.vertex b) := Quotient.exact hq
        rcases (eqvGen_adj_iff ρ _ _).mp hab with h | ⟨h, h', h1, _, _⟩
        · exact absurd h.symm (hu b)
        · exact absurd h1 (hu h)
      · have hab : EqvGen (Adj G) u w := Quotient.exact hq
        rcases (eqvGen_adj_iff ρ _ _).mp hab with h | ⟨h, h', h1, _, _⟩
        · subst h; rfl
        · exact absurd h1 (hu h)
    · intro q
      induction q using Quotient.inductionOn with | h w => ?_
      by_cases hw : IsIsolated G w
      · exact ⟨Sum.inr ⟨w, hw⟩, rfl⟩
      · unfold IsIsolated at hw
        push Not at hw
        obtain ⟨h, rfl⟩ := hw
        exact ⟨Sum.inl (Quotient.mk _ h), rfl⟩
  unfold numOrbits numIsolated numComponents
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_sum]

/-- Euler's formula for a rotation system is the map equation of `Map.lean`. -/
theorem RotationSystem.euler_iff (ρ : RotationSystem G) :
    ((Fintype.card V : ℤ) - Fintype.card E + ρ.numFaces = 2 * numComponents G) ↔
      IsPlanarMap ρ.rot (endFlip E) := by
  have h1 := ρ.numCycles_add_numIsolated
  have h2 := ρ.numOrbits_add_numIsolated
  have h3 := (numCycles_endFlip (E := E))
  unfold IsPlanarMap RotationSystem.numFaces
  constructor <;> intro h <;> omega

/-- **Euler inequality** for rotation systems of multigraphs: `|V| - |E| + F ≤ 2·c`. -/
theorem RotationSystem.euler_le [DecidableEq E] (ρ : RotationSystem G) :
    (Fintype.card V : ℤ) - Fintype.card E + ρ.numFaces ≤ 2 * numComponents G := by
  have h1 := ρ.numCycles_add_numIsolated
  have h2 := ρ.numOrbits_add_numIsolated
  have h3 := (numCycles_endFlip (E := E))
  have h4 := euler_inequality ρ.rot (endFlip E) endFlip_endFlip
  unfold RotationSystem.numFaces
  omega

theorem isPlanar_iff_map : IsPlanar G ↔ ∃ ρ : RotationSystem G, IsPlanarMap ρ.rot (endFlip E) :=
  exists_congr fun ρ ↦ ρ.euler_iff

end Counting

end GraphPuzzles.Planarity
