module

public import GraphPuzzles.SignedFlowSix.GirthEven

@[expose] public section

/-! # The `Z₂^E`-cover of a graph doubles the girth -/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Girth

open LoopMultigraph

section Graph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Flip the coordinate `e`. -/
def flip (e : E) (x : E → Bool) : E → Bool := Function.update x e (!x e)

omit [Fintype E] in
theorem flip_flip (e : E) (x : E → Bool) : flip e (flip e x) = x := by
  simp [flip]

omit [Fintype E] in
theorem flip_injective (e : E) : Function.Injective (flip e) :=
  Function.LeftInverse.injective (flip_flip e)

/-- The second coordinate of the end `i` of the cover edge `(e, x)`. -/
def shift (i : Fin 2) (e : E) (x : E → Bool) : E → Bool := if i = 0 then x else flip e x

omit [Fintype E] in
theorem shift_injective (i : Fin 2) (e : E) : Function.Injective (shift i e) := by
  intro x y h
  unfold shift at h
  split_ifs at h
  · exact h
  · exact flip_injective e h

omit [Fintype E] in
theorem shift_shift (i : Fin 2) (e : E) (x : E → Bool) : shift i e (shift i e x) = x := by
  unfold shift
  split_ifs
  · rfl
  · exact flip_flip e x

/-- The cover of `G` with the group `Z₂^E`. -/
def coverGraph (G : LoopMultigraph V E) : LoopMultigraph (V × (E → Bool)) (E × (E → Bool)) :=
  ⟨fun p i ↦ (G.endAt p.1 i, shift i p.1 p.2)⟩

omit [DecidableEq V] in
/-- The projection of the cover is injective on the edge ends at a vertex. -/
theorem cover_local_inj {G : LoopMultigraph V E} {p q : E × (E → Bool)} {i j : Fin 2}
    (h : (coverGraph G).endAt p i = (coverGraph G).endAt q j) (h1 : p.1 = q.1) (h2 : i = j) :
    p = q := by
  obtain ⟨e, x⟩ := p
  obtain ⟨e', y⟩ := q
  dsimp only at h1
  subst h1 h2
  have hxy : x = y := shift_injective i e (congrArg Prod.snd h)
  rw [hxy]

theorem cover_degree (G : LoopMultigraph V E) (w : V × (E → Bool)) :
    (coverGraph G).degree w = G.degree w.1 := by
  unfold degree
  refine Fintype.card_of_bijective
    (f := fun h : (coverGraph G).halfEdgesAt w ↦
      (⟨(h.1.1.1, h.1.2), congrArg Prod.fst h.2⟩ : G.halfEdgesAt w.1)) ⟨?_, ?_⟩
  · rintro ⟨⟨p, i⟩, hp⟩ ⟨⟨q, j⟩, hq⟩ h
    have h' := congrArg Subtype.val h
    rw [Prod.mk.injEq] at h'
    have hpq := cover_local_inj (G := G) (hp.trans hq.symm) h'.1 h'.2
    exact Subtype.ext (Prod.ext hpq h'.2)
  · rintro ⟨⟨e, i⟩, h⟩
    exact ⟨⟨((e, shift i e w.2), i), Prod.ext h (shift_shift i e w.2)⟩, rfl⟩

/-- An even edge set of the cover has an even number of edges over every edge. -/
theorem even_fibre {G : LoopMultigraph V E} {C : Finset (E × (E → Bool))}
    (hC : (coverGraph G).IsEvenEdgeSet C) (e : E) :
    Even (C.filter fun p ↦ p.1 = e).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h0 : ∑ w ∈ (Finset.univ : Finset (V × (E → Bool))).filter (fun w ↦ w.2 e = true),
      ∑ p ∈ C, (coverGraph G).edgeIncidence w p = 0 :=
    Finset.sum_eq_zero fun w _ ↦ hC w
  rw [Finset.sum_comm] at h0
  rw [← h0, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨e', x⟩ := p
  unfold edgeIncidence
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coverGraph, shift, flip]
  by_cases he : e' = e
  · subst he
    cases hx : x e' <;> simp [hx]
  · have he' : e ≠ e' := fun h ↦ he h.symm
    cases hx : x e <;> simp [he, he', hx]

/-- The cover doubles the girth. -/
theorem cover_girth {G : LoopMultigraph V E} {g : ℕ}
    (hG : ∀ C : G.OrdinaryCircuit, g ≤ C.edges.card) (C : (coverGraph G).OrdinaryCircuit) :
    2 * g ≤ C.edges.card := by
  have hF : ∃ D : G.OrdinaryCircuit, D.edges ⊆ C.edges.image Prod.fst := by
    refine exists_circuit_of_no_leaf (C.nonempty.image _) ?_
    intro e he i
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hd := C.twoRegular ((coverGraph G).endAt p i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, i, rfl⟩)
    unfold degreeIn at hd
    obtain ⟨⟨q, j⟩, hq, hne⟩ := Finset.exists_mem_ne (by rw [hd]; exact one_lt_two) (p, i)
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    refine ⟨q.1, Finset.mem_image_of_mem _ (Finset.mem_product.mp hq1).1, j, ?_,
      congrArg Prod.fst hq2⟩
    intro h
    rw [Prod.mk.injEq] at h
    exact hne (Prod.ext (cover_local_inj hq2 h.1 h.2) h.2)
  obtain ⟨D, hD⟩ := hF
  have h1 : 2 * (C.edges.image Prod.fst).card ≤ C.edges.card := by
    refine Finset.mul_card_image_le_card _ _ ?_
    intro e he
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp he
    obtain ⟨k, hk⟩ := even_fibre (circuit_even C) e
    have hpos : 0 < (C.edges.filter fun p ↦ p.1 = e).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpe⟩⟩
    omega
  have h2 := Finset.card_le_card hD
  have h3 := hG D
  omega

end Graph

/-- The properties kept by the cover and by passing to a component. -/
structure Good (S : SG) (g : ℕ) : Prop where
  cubic : S.IsCubic
  bipartite : S.IsBipartite
  colouring : ∃ col, S.IsProperEdgeColouring col
  girth : S.GirthAtLeast g
  nonempty : Nonempty S.V

/-- The cover as a signed graph with all edges positive. -/
def cover (S : SG) : SG where
  V := S.V × (S.E → Bool)
  E := S.E × (S.E → Bool)
  graph := coverGraph S.graph
  neg := fun _ ↦ false

theorem good_cover {S : SG} {g : ℕ} (h : Good S g) : Good (cover S) (2 * g) where
  cubic := fun w ↦ (cover_degree S.graph w).trans (h.cubic w.1)
  bipartite := by
    obtain ⟨c, hc⟩ := h.bipartite
    exact ⟨fun w ↦ c w.1, fun p ↦ hc p.1⟩
  colouring := by
    obtain ⟨col, hcol⟩ := h.colouring
    refine ⟨fun p ↦ col p.1, ?_⟩
    rintro ⟨p, i⟩ ⟨q, j⟩ hne hv
    refine hcol (p.1, i) (q.1, j) ?_ (congrArg Prod.fst hv)
    intro heq
    rw [Prod.mk.injEq] at heq
    exact hne (Prod.ext (cover_local_inj hv heq.1 heq.2) heq.2)
  girth := cover_girth h.girth
  nonempty := by
    obtain ⟨v⟩ := h.nonempty
    exact ⟨(v, fun _ ↦ false)⟩

/-- Two vertices joined by three parallel edges. -/
def theta : SG where
  V := Fin 2
  E := Fin 3
  graph := ⟨fun _ i ↦ i⟩
  neg := fun _ ↦ false

theorem good_theta : Good theta 1 where
  cubic := by
    change ∀ v : Fin 2, LoopMultigraph.degree (⟨fun _ i ↦ i⟩ : LoopMultigraph (Fin 2) (Fin 3)) v = 3
    decide
  bipartite := ⟨fun v : Fin 2 ↦ decide (v = 0), fun _ ↦ by
    change decide ((0 : Fin 2) = 0) ≠ decide ((1 : Fin 2) = 0)
    decide⟩
  colouring := by
    refine ⟨fun e ↦ e, ?_⟩
    intro h h' hne hv heq
    exact hne (Prod.ext heq hv)
  girth := fun C ↦ C.nonempty.card_pos
  nonempty := ⟨(0 : Fin 2)⟩

theorem exists_good (n : ℕ) : ∃ S : SG, Good S (2 ^ n) := by
  induction n with
  | zero => exact ⟨theta, good_theta⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨cover S, ?_⟩
    rw [pow_succ, mul_comm]
    exact good_cover hS

end Girth
end SignedFlowSix
end GraphPuzzles
