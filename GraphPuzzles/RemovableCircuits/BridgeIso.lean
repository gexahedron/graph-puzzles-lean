module

public import GraphPuzzles.RemovableCircuits.Defs
public import GraphPuzzles.Circuits.ParityColoring
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Displays: joins, isomorphisms and numberings of circuits

`Joins G e x y` says that the edge `e` joins `x` and `y`. A pair of bijections respecting joins is
an isomorphism, 2-connectedness is transferred along a bijection of the vertices under which every
edge has a counterpart, and a circuit of a cubic graph is numbered cyclically together with the
third edges at its vertices.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Bridge

open LoopMultigraph

section Joins

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']

/-- The edge `e` joins `x` and `y`. -/
def Joins (G : LoopMultigraph V E) (e : E) (x y : V) : Prop :=
  (G.endAt e 0 = x ∧ G.endAt e 1 = y) ∨ (G.endAt e 0 = y ∧ G.endAt e 1 = x)

instance [DecidableEq V] (G : LoopMultigraph V E) (e : E) (x y : V) : Decidable (Joins G e x y) := by
  unfold Joins
  infer_instance

theorem joins_of_ends (G : LoopMultigraph V E) (e : E) (i : Fin 2) :
    Joins G e (G.endAt e i) (G.endAt e (Fin.rev i)) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Bijections respecting joins form an isomorphism. -/
noncomputable def isoOfJoins {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (g : V → V') (hg : Function.Bijective g) (h : E → E') (hh : Function.Bijective h)
    (hj : ∀ e, Joins G' (h e) (g (G.endAt e 0)) (g (G.endAt e 1))) : EndpointIso G G' := by
  classical
  exact
  { vertexEquiv := Equiv.ofBijective g hg
    edgeEquiv := Equiv.ofBijective h hh
    endEquiv := fun e ↦
      if G'.endAt (h e) 0 = g (G.endAt e 0) ∧ G'.endAt (h e) 1 = g (G.endAt e 1)
      then Equiv.refl _ else Equiv.swap 0 1
    map_endAt := by
      intro e i
      simp only [Equiv.ofBijective_apply]
      split_ifs with hc
      · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · exact hc.1.symm
        · exact hc.2.symm
      · have hc' := (hj e).resolve_left hc
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simpa using hc'.2.symm
        · simpa using hc'.1.symm }

theorem isoOfJoins_edgeEquiv {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (g : V → V') (hg : Function.Bijective g) (h : E → E') (hh : Function.Bijective h)
    (hj : ∀ e, Joins G' (h e) (g (G.endAt e 0)) (g (G.endAt e 1))) (e : E) :
    (isoOfJoins g hg h hh hj).edgeEquiv e = h e := rfl

/-- An isomorphism carries an edge to an edge joining the images of its ends. -/
theorem joins_of_iso {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (f : EndpointIso G G') (e : E) :
    Joins G' (f.edgeEquiv e) (f.vertexEquiv (G.endAt e 0)) (f.vertexEquiv (G.endAt e 1)) := by
  have hrev : ∀ σ : Fin 2 ≃ Fin 2, σ 1 = Fin.rev (σ 0) := by decide
  rw [f.map_endAt, f.map_endAt, hrev]
  exact joins_of_ends G' _ _

/-- Composition of isomorphisms. -/
def isoTrans {V'' E'' : Type*} [Fintype V''] [Fintype E''] {G : LoopMultigraph V E}
    {G' : LoopMultigraph V' E'} {G'' : LoopMultigraph V'' E''}
    (f : EndpointIso G G') (g : EndpointIso G' G'') : EndpointIso G G'' where
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
  edgeEquiv := f.edgeEquiv.trans g.edgeEquiv
  endEquiv e := (f.endEquiv e).trans (g.endEquiv (f.edgeEquiv e))
  map_endAt e i := by
    simp only [Equiv.trans_apply]
    rw [f.map_endAt, g.map_endAt]

theorem Joins.eq_colour {G : LoopMultigraph V E} {e : E} {x y : V} (h : Joins G e x y)
    {c : V → Bool} (hc : c (G.endAt e 0) = c (G.endAt e 1)) : c x = c y := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [← h0, ← h1, hc]
  · rw [← h0, ← h1, hc]

theorem Joins.ends_ne {G : LoopMultigraph V E} {e : E} {x y v : V} (h : Joins G e x y)
    (hx : x ≠ v) (hy : y ≠ v) : G.endAt e 0 ≠ v ∧ G.endAt e 1 ≠ v := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; exact ⟨hx, hy⟩
  · rw [h0, h1]; exact ⟨hy, hx⟩

/-- Every edge of the first graph has a counterpart in the second: 2-connectedness passes on.
The numbers of parallel edges do not matter. -/
theorem isTwoConnected_of_joins [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
    {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (φ : V ≃ V') (h : ∀ e, ∃ e', Joins G' e' (φ (G.endAt e 0)) (φ (G.endAt e 1)))
    (hG : IsTwoConnected G) : IsTwoConnected G' := by
  obtain ⟨h3, hconn, hdel⟩ := hG
  refine ⟨by rwa [← Fintype.card_congr φ], ?_, ?_⟩
  · intro c hc u w
    have := hconn (fun v ↦ c (φ v)) (fun e ↦ by
      obtain ⟨e', he'⟩ := h e
      exact he'.eq_colour (hc e')) (φ.symm u) (φ.symm w)
    simpa using this
  · intro v c hc x y hx hy
    have := hdel (φ.symm v) (fun v ↦ c (φ v)) (fun e h0 h1 ↦ by
      obtain ⟨e', he'⟩ := h e
      have hn := he'.ends_ne (v := v) (fun hh ↦ h0 (by rw [← hh]; simp))
        (fun hh ↦ h1 (by rw [← hh]; simp))
      exact he'.eq_colour (hc e' hn.1 hn.2)) (φ.symm x) (φ.symm y)
      (fun hh ↦ hx (φ.symm.injective hh)) (fun hh ↦ hy (φ.symm.injective hh))
    simpa using this

end Joins

section Numbering

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A cyclic numbering of a circuit with the third edges at its vertices: `v i` are the vertices,
`e i` joins `v i` and `v (i + 1)`, and `s i` is the further edge at `v i`, where the further edges
are the edges satisfying `P`. -/
structure Numbering (G : LoopMultigraph V E) (C : G.OrdinaryCircuit) (P : E → Prop) (n : ℕ) where
  v : Fin n → V
  e : Fin n → E
  s : Fin n → {e // P e}
  v_inj : Function.Injective v
  v_mem : ∀ i, v i ∈ G.edgeSupport C.edges
  v_surj : ∀ x ∈ G.edgeSupport C.edges, ∃ i, v i = x
  e_inj : Function.Injective e
  e_mem : ∀ i, e i ∈ C.edges
  e_surj : ∀ x ∈ C.edges, ∃ i, e i = x
  joins : ∀ i, Joins G (e i) (v i) (v (finRotate n i))
  s_bij : Function.Bijective s
  s_end : ∀ i, ∃ k, G.endAt (s i).1 k = v i

/-- Every circuit of a cubic graph has a numbering, when the further edges are the edges outside
the circuit with an end on it and no such edge has both ends on it. -/
theorem exists_numbering (hCubic : ∀ v, G.degree v = 3) (C : G.OrdinaryCircuit) (P : E → Prop)
    (hInd : ∀ e, (∀ i, G.endAt e i ∈ G.edgeSupport C.edges) → e ∈ C.edges)
    (hP : ∀ e, P e → e ∉ C.edges ∧ ∃ i, G.endAt e i ∈ G.edgeSupport C.edges)
    (hP' : ∀ e, e ∉ C.edges → ∀ i, G.endAt e i ∈ G.edgeSupport C.edges → P e) :
    ∃ n, ((∀ e, G.endAt e 0 ≠ G.endAt e 1) → 2 ≤ n) ∧
      Nonempty (Numbering G C P n) := by
  let T := C.toTraversedCircuit
  have hT : T.edges = C.edges := rfl
  let b := T.boundaryAtPosition hCubic
  have hb : ∀ p, G.endAt (b p).1.1 (b p).1.2 = T.tour.vertexAt p :=
    T.boundaryAtPosition_endpoint hCubic
  refine ⟨T.tour.n + 1, fun hl ↦ by have := T.one_le_n_of_loopless hl; omega, ⟨{
    v := T.tour.vertexAt
    e := fun p ↦ (T.tour.edge p).1
    s := fun p ↦ ⟨(b p).1.1, hP' _ (b p).2.1 (b p).1.2 (b p).2.2⟩
    v_inj := ?_
    v_mem := T.vertexAt_mem_vertices
    v_surj := ?_
    e_inj := ?_
    e_mem := fun p ↦ (T.tour.edge p).2
    e_surj := ?_
    joins := ?_
    s_bij := ⟨?_, ?_⟩
    s_end := fun p ↦ ⟨(b p).1.2, hb p⟩ }⟩⟩
  · intro p q h
    exact T.positionVertexEquiv.injective (Subtype.ext h)
  · intro x hx
    exact ⟨T.positionVertexEquiv.symm ⟨x, hx⟩,
      congrArg Subtype.val (T.positionVertexEquiv.apply_symm_apply ⟨x, hx⟩)⟩
  · intro p q h
    exact T.tour.edge.injective (Subtype.ext h)
  · intro x hx
    exact ⟨T.tour.edge.symm ⟨x, hx⟩,
      congrArg Subtype.val (T.tour.edge.apply_symm_apply ⟨x, hx⟩)⟩
  · intro p
    have h1 : T.tour.vertexAt (finRotate _ p) =
        G.endAt (T.tour.edge p).1 (Fin.rev (T.tour.depart p)) := (T.tour.continuous p).symm
    rw [h1]
    exact joins_of_ends G _ _
  · intro p q h
    have h1 : (b p).1.1 = (b q).1.1 := congrArg Subtype.val h
    apply (T.positionBoundaryEquiv hCubic).injective
    change b p = b q
    apply Subtype.ext
    refine Prod.ext h1 ?_
    by_contra hne
    refine (b p).2.1 (hInd _ fun i ↦ ?_)
    by_cases hi : i = (b p).1.2
    · rw [hi]; exact (b p).2.2
    · have : i = (b q).1.2 := by omega
      rw [this, h1]; exact (b q).2.2
  · rintro ⟨e, he⟩
    obtain ⟨he', i, hi⟩ := hP e he
    refine ⟨(T.positionBoundaryEquiv hCubic).symm ⟨(e, i), he', hi⟩, Subtype.ext ?_⟩
    change ((T.positionBoundaryEquiv hCubic)
      ((T.positionBoundaryEquiv hCubic).symm ⟨(e, i), he', hi⟩)).1.1 = e
    rw [Equiv.apply_symm_apply]

end Numbering

end Bridge
end RemovableCircuits
end GraphPuzzles
