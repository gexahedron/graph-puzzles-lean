module

public import GraphPuzzles.Planarity.Contract

@[expose] public section

/-!
# Face lengths, edge bounds, and the non-planarity of `K₅` and `K₃,₃`

Euler's formula bounds the number of faces from below; lower bounds on the face lengths bound
it from above.  For a simple graph without vertices of degree one every face has length at
least `3`, and for a bipartite one at least `4`; this gives the classical bounds
`|E| ≤ 3|V| − 6` and `|E| ≤ 2|V| − 4` (Diestel, *Graph Theory*, Corollary 4.2.10), hence the
non-planarity of `K₅` and `K₃,₃` (Diestel, Corollary 4.2.11).

We also record that edgeless multigraphs are planar and that planarity does not see isolated
vertices.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

section Count

variable {D : Type*} [Fintype D]

/-- If no element returns to itself in fewer than `k` steps, then every cycle has at least `k`
elements, so `k` times the number of cycles is at most the number of elements. -/
theorem mul_numCycles_le (π : Perm D) (k : ℕ) (hk : ∀ x n, 0 < n → n < k → (π ^ n) x ≠ x) :
    k * numCycles π ≤ Fintype.card D := by
  classical
  let s := Perm.SameCycle.setoid π
  let q : D → Quotient s := Quotient.mk s
  have hsurj : Finset.univ.image q = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨x, rfl⟩
  have hnc : numCycles π = (Finset.univ.image q).card := by
    rw [hsurj, Finset.card_univ]
    exact Nat.card_eq_fintype_card
  rw [hnc, ← Finset.card_univ]
  refine Finset.mul_card_image_le_card _ k ?_
  intro c _
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  have hinj : Function.Injective (fun i : Fin k ↦ (π ^ (i : ℕ)) x) := by
    have key : ∀ i j : Fin k, (i : ℕ) < j → (π ^ (i : ℕ)) x ≠ (π ^ (j : ℕ)) x := by
      intro i j hij heq
      have hj : (j : ℕ) = ((j : ℕ) - i) + i := (Nat.sub_add_cancel hij.le).symm
      have : (π ^ ((j : ℕ) - i)) ((π ^ (i : ℕ)) x) = (π ^ (i : ℕ)) x := by
        rw [← Perm.mul_apply, ← pow_add, ← hj, heq]
      exact hk _ _ (Nat.sub_pos_of_lt hij) (lt_of_le_of_lt (Nat.sub_le _ _) j.2) this
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  calc k = (Finset.univ.image (fun i : Fin k ↦ (π ^ (i : ℕ)) x)).card := by
        rw [Finset.card_image_of_injective _ hinj]; simp
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
        obtain ⟨i, rfl⟩ := hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Quotient.sound (Perm.sameCycle_pow_left.mpr (Perm.SameCycle.refl _ _))

end Count

section Faces

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A multigraph is simple: no loops, and no two edges with the same pair of ends. -/
def IsSimple (G : LoopMultigraph V E) : Prop :=
  (∀ e, G.endAt e 0 ≠ G.endAt e 1) ∧
    ∀ e f i j, G.endAt e i = G.endAt f j → G.endAt e (Fin.rev i) = G.endAt f (Fin.rev j) → e = f

theorem vertex_endFlip (G : LoopMultigraph V E) (h : HalfEdge E) :
    G.vertex (endFlip E h) = G.endAt h.1 (Fin.rev h.2) := rfl

variable {G : LoopMultigraph V E}

theorem RotationSystem.vertex_face (ρ : RotationSystem G) (h : HalfEdge E) :
    G.vertex ((ρ.rot * endFlip E) h) = G.endAt h.1 (Fin.rev h.2) := by
  rw [Perm.mul_apply, ρ.vertex_rot]; rfl

theorem endAt_ne_rev_of_loopless (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (e : E) (i : Fin 2) :
    G.endAt e i ≠ G.endAt e (Fin.rev i) := by
  fin_cases i
  · exact hloop e
  · exact (hloop e).symm

/-- In a loopless multigraph faces have length at least `2`. -/
theorem RotationSystem.face_ne_self (ρ : RotationSystem G) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (h : HalfEdge E) : (ρ.rot * endFlip E) h ≠ h := by
  intro heq
  have := ρ.vertex_face h
  rw [heq] at this
  exact endAt_ne_rev_of_loopless hloop h.1 h.2 this

theorem RotationSystem.rot_ne_self (ρ : RotationSystem G)
    (hdeg : ∀ h : HalfEdge E, ∃ h', h' ≠ h ∧ G.vertex h' = G.vertex h) (h : HalfEdge E) :
    ρ.rot h ≠ h := by
  intro hfix
  obtain ⟨h', hne, hv⟩ := hdeg h
  obtain ⟨i, hi⟩ := ρ.sameCycle h h' hv.symm
  have : (ρ.rot ^ i) h = h := Perm.zpow_apply_eq_self_of_apply_eq_self hfix i
  exact hne (hi.symm.trans this)

omit [Fintype E] in
theorem halfEdge_eq_or_eq_flip {h h' : HalfEdge E} (he : h'.1 = h.1) : h' = h ∨ h' = endFlip E h := by
  rcases h with ⟨e, i⟩
  rcases h' with ⟨e', j⟩
  simp only at he
  subst he
  fin_cases i <;> fin_cases j <;> simp [endFlip_apply]

/-- In a simple multigraph without vertices of degree one, faces have length at least `3`. -/
theorem RotationSystem.face_sq_ne_self (ρ : RotationSystem G) (hs : IsSimple G)
    (hdeg : ∀ h : HalfEdge E, ∃ h', h' ≠ h ∧ G.vertex h' = G.vertex h) (h : HalfEdge E) :
    ((ρ.rot * endFlip E) ^ 2) h ≠ h := by
  intro heq
  set φ := ρ.rot * endFlip E
  set h' := φ h with hh'
  have h2 : φ h' = h := by rw [hh', ← Perm.mul_apply, ← pow_two]; exact heq
  by_cases hsame : h'.1 = h.1
  · rcases halfEdge_eq_or_eq_flip hsame with h1 | h1
    · exact ρ.face_ne_self hs.1 h (hh'.symm.trans h1)
    · apply ρ.rot_ne_self hdeg (endFlip E h)
      have : φ h = endFlip E h := hh'.symm.trans h1
      simpa [φ] using this
  · apply hsame
    symm
    have e1 := ρ.vertex_face h'
    rw [h2] at e1
    have e2 := ρ.vertex_face h
    rw [← hh'] at e2
    exact hs.2 h.1 h'.1 h.2 (Fin.rev h'.2) e1 (by rw [Fin.rev_rev]; exact e2.symm)

/-- In a bipartite multigraph every face has even length. -/
theorem RotationSystem.face_pow_odd_ne_self (ρ : RotationSystem G) (c : V → Bool)
    (hc : ∀ e, c (G.endAt e 0) ≠ c (G.endAt e 1)) (h : HalfEdge E) (n : ℕ) (hn : ¬ Even n) :
    ((ρ.rot * endFlip E) ^ n) h ≠ h := by
  set φ := ρ.rot * endFlip E
  have hstep : ∀ y, c (G.vertex (φ y)) = !c (G.vertex y) := by
    intro y
    rw [ρ.vertex_face]
    rcases y with ⟨e, i⟩
    have k1 : ∀ a b : Bool, a ≠ b → b = !a := by decide
    have k2 : ∀ a b : Bool, a ≠ b → a = !b := by decide
    fin_cases i
    · exact k1 _ _ (hc e)
    · exact k2 _ _ (hc e)
  have key : ∀ m, (c (G.vertex ((φ ^ m) h)) = c (G.vertex h) ↔ Even m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, hstep, Nat.even_add_one, ← ih]
      cases c (G.vertex ((φ ^ m) h)) <;> cases c (G.vertex h) <;> decide
  intro heq
  exact hn ((key n).mp (by rw [heq]))

theorem card_halfEdge : Fintype.card (HalfEdge E) = 2 * Fintype.card E := by
  simp [HalfEdge, Fintype.card_prod, mul_comm]

/-- Euler's formula gives at least `|E| + 2 − |V|` faces of a planar map with an edge. -/
theorem RotationSystem.card_le_numCycles_face (ρ : RotationSystem G)
    (hp : IsPlanarMap ρ.rot (endFlip E)) [Nonempty E] :
    Fintype.card E + 2 ≤ numCycles (ρ.rot * endFlip E) + Fintype.card V := by
  have h1 := ρ.numCycles_add_numIsolated
  have h2 : numCycles (endFlip E) = Fintype.card E := numCycles_endFlip
  have h3 : 1 ≤ numOrbits ρ.rot (endFlip E) := by
    unfold numOrbits
    have : Nonempty (Quotient (orbitSetoid ρ.rot (endFlip E))) :=
      ⟨Quotient.mk _ (Classical.arbitrary E, 0)⟩
    exact Nat.card_pos (α := Quotient (orbitSetoid ρ.rot (endFlip E)))
  unfold IsPlanarMap at hp
  omega

/-- **Edge bound for planar simple multigraphs** (Diestel, Corollary 4.2.10): a planar simple
multigraph with an edge and no vertex of degree one has `|E| + 6 ≤ 3|V|`. -/
theorem IsPlanar.card_edges_add_six_le (hG : IsPlanar G) (hs : IsSimple G)
    (hdeg : ∀ h : HalfEdge E, ∃ h', h' ≠ h ∧ G.vertex h' = G.vertex h) [Nonempty E] :
    Fintype.card E + 6 ≤ 3 * Fintype.card V := by
  classical
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hG
  have h1 := ρ.card_le_numCycles_face hρ
  have h2 := mul_numCycles_le (ρ.rot * endFlip E) 3 (by
    intro x n hn hn3
    interval_cases n
    · simpa using ρ.face_ne_self hs.1 x
    · exact ρ.face_sq_ne_self hs hdeg x)
  rw [card_halfEdge] at h2
  omega

/-- **Edge bound for planar bipartite multigraphs** (Diestel, Corollary 4.2.10): a planar
bipartite simple multigraph with an edge and no vertex of degree one has `|E| + 4 ≤ 2|V|`. -/
theorem IsPlanar.card_edges_add_four_le (hG : IsPlanar G) (hs : IsSimple G)
    (hdeg : ∀ h : HalfEdge E, ∃ h', h' ≠ h ∧ G.vertex h' = G.vertex h) (c : V → Bool)
    (hc : ∀ e, c (G.endAt e 0) ≠ c (G.endAt e 1)) [Nonempty E] :
    Fintype.card E + 4 ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hG
  have h1 := ρ.card_le_numCycles_face hρ
  have h2 := mul_numCycles_le (ρ.rot * endFlip E) 4 (by
    intro x n hn hn4
    interval_cases n
    · simpa using ρ.face_ne_self hs.1 x
    · exact ρ.face_sq_ne_self hs hdeg x
    · exact ρ.face_pow_odd_ne_self c hc x 3 (by decide))
  rw [card_halfEdge] at h2
  omega

end Faces

/-! ### `K₅` and `K₃,₃` -/

/-- The complete bipartite graph `K₃,₃`: vertices `(false, i)` and `(true, j)`, one edge
`(i, j)` from `(false, i)` to `(true, j)`. -/
def K33 : LoopMultigraph (Bool × Fin 3) (Fin 3 × Fin 3) :=
  ⟨fun e k ↦ if k = 0 then (false, e.1) else (true, e.2)⟩

/-- The complete graph `K₅`: one edge `(a, b)` with `a < b` from `a` to `b`. -/
def K5 : LoopMultigraph (Fin 5) {p : Fin 5 × Fin 5 // p.1 < p.2} :=
  ⟨fun e k ↦ if k = 0 then e.1.1 else e.1.2⟩

theorem isSimple_K33 : IsSimple K33 := by
  refine ⟨by decide, ?_⟩
  unfold K33
  decide

theorem isSimple_K5 : IsSimple K5 := by
  refine ⟨by decide, ?_⟩
  unfold K5
  decide

/-- **`K₃,₃` is not planar** (Diestel, Corollary 4.2.11). -/
theorem not_isPlanar_K33 : ¬ IsPlanar K33 := by
  intro h
  have := h.card_edges_add_four_le isSimple_K33 (by unfold K33; decide) Prod.fst
    (by unfold K33; decide)
  simp at this

/-- **`K₅` is not planar** (Diestel, Corollary 4.2.11). -/
theorem not_isPlanar_K5 : ¬ IsPlanar K5 := by
  intro h
  have : Nonempty {p : Fin 5 × Fin 5 // p.1 < p.2} := ⟨⟨(0, 1), by decide⟩⟩
  have := h.card_edges_add_six_le isSimple_K5 (by unfold K5; decide)
  have hc : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide
  rw [hc] at this
  simp at this

/-! ### Edgeless multigraphs and isolated vertices -/

section Isolated

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A multigraph without edges is planar. -/
theorem isPlanar_of_isEmpty [IsEmpty E] (G : LoopMultigraph V E) : IsPlanar G := by
  refine ⟨⟨1, fun h ↦ isEmptyElim h.1, fun h ↦ isEmptyElim h.1⟩, ?_⟩
  have hiso : numIsolated G = Fintype.card V := by
    unfold numIsolated
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun w h ↦ isEmptyElim h.1)
  have hcyc : numCycles (1 * endFlip E : Perm (HalfEdge E)) = 0 := by
    unfold numCycles
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun q ↦ Quotient.inductionOn q fun h ↦ isEmptyElim h.1⟩)
  have hcomp : numComponents G = Fintype.card V := by
    unfold numComponents
    rw [← Nat.card_eq_fintype_card]
    symm
    refine Nat.card_congr (Equiv.ofBijective (Quotient.mk _) ⟨?_, Quotient.mk_surjective⟩)
    intro a b hab
    have hr : EqvGen (Adj G) a b := Quotient.exact hab
    clear hab
    induction hr with
    | rel x y hxy => obtain ⟨e, -⟩ := hxy; exact isEmptyElim e
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  change (Fintype.card V : ℤ) - Fintype.card E + (numCycles ((1 : Perm (HalfEdge E)) * endFlip E) +
    numIsolated G) = 2 * numComponents G
  rw [hcyc, hiso, hcomp, Fintype.card_eq_zero (α := E)]
  push_cast
  ring

/-- **Planarity does not see isolated vertices.** If `G'` is obtained from `G` by relabelling the
vertices along an injection (so that every new vertex is isolated), then `G'` is planar iff `G`
is. -/
theorem isPlanar_iff_of_vertex_injective {V' : Type*} [Fintype V'] [DecidableEq V]
    [DecidableEq V'] [DecidableEq E] (G : LoopMultigraph V E) (G' : LoopMultigraph V' E)
    (f : V → V') (hf : Function.Injective f) (hG : ∀ e i, G'.endAt e i = f (G.endAt e i)) :
    IsPlanar G ↔ IsPlanar G' := by
  classical
  constructor
  · intro hP
    let W : V' → Prop := fun v' ↦ ∃ v, f v = v'
    have hW : IsClosedSet G' W := fun e ↦
      ⟨fun _ ↦ ⟨_, (hG e 1).symm⟩, fun _ ↦ ⟨_, (hG e 0).symm⟩⟩
    refine (isPlanar_iff_induce G' W hW).mpr ⟨?_, ?_⟩
    · refine hP.of_iso
        { vertexEquiv := Equiv.ofInjective f hf
          edgeEquiv := (Equiv.subtypeUnivEquiv fun e ↦ ⟨_, (hG e 0).symm⟩).symm
          endEquiv := fun _ ↦ Equiv.refl _
          map_endAt := fun e i ↦ Subtype.ext ?_ }
      simp only [induce, hG]
      rfl
    · have : IsEmpty {e // ¬ W (G'.endAt e 0)} := ⟨fun e ↦ e.2 ⟨_, (hG e.1 0).symm⟩⟩
      exact isPlanar_of_isEmpty _
  · intro hP
    exact hP.of_embedding
      { vertexMap := f
        vertexMap_injective := hf
        edgeMap := id
        edgeMap_injective := Function.injective_id
        endMap := fun _ ↦ Equiv.refl _
        map_endAt := fun e i ↦ (hG e i).symm }

end Isolated

end GraphPuzzles.Planarity
