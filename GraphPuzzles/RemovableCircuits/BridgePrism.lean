module

public import GraphPuzzles.RemovableCircuits.BridgeModel

@[expose] public section

/-!
# From a display to its prism

A removable circuit alternates between rim edges and spokes, since using both rim edges at a vertex
would leave degree one there. In particular it has at least three edges. Choosing one copy of each
of its spokes lifts it to the prism, and the two residuals agree up to parallel edges.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Bridge

open LoopMultigraph

universe u v

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A removable circuit is not contained in the rims: at a vertex of such a circuit both rim edges
would be deleted. -/
theorem not_removable_of_subset_rim (D : Display G) (hCubic : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (C : G.OrdinaryCircuit) (hC : C.edges ⊆ D.rim) :
    ¬ D.Removable C := by
  intro hR
  obtain ⟨h3, -, hdel⟩ := hR
  obtain ⟨e, he⟩ := C.nonempty
  let T := C.toTraversedCircuit
  have hx : G.endAt e 0 ∈ T.vertices := end_mem C he 0
  set x := G.endAt e 0
  -- the only surviving edge at `x`, with its far end `w`
  let g := T.externalHalfEdge hCubic x hx
  have hg : G.endAt g.1 g.2 = x :=
    ((T.mem_externalHalfEdges x g).mp (T.externalHalfEdge_mem hCubic x hx)).2
  let w := G.endAt g.1 (Fin.rev g.2)
  have hxw : x ≠ w := by
    rw [← hg]
    intro h
    have hj := joins_of_ends G g.1 g.2
    rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hl g.1 (h0.trans (h.trans h1.symm))
    · exact hl g.1 (h0.trans (h.symm.trans h1.symm))
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ({x, w} : Finset V) := by
    by_contra hall
    push Not at hall
    have h1 := Finset.card_le_card (fun z _ ↦ hall z : (Finset.univ : Finset V) ⊆ _)
    have h2 := Finset.card_le_two (a := x) (b := w)
    rw [Finset.card_univ] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hfar : ∀ f : {f // f ∉ C.edges ∩ D.rim}, ∀ i, G.endAt f.1 i = x →
      G.endAt f.1 (Fin.rev i) = w := by
    intro f i hi
    have hf : f.1 ∉ C.edges := fun h ↦ f.2 (Finset.mem_inter.mpr ⟨h, hC h⟩)
    have := T.externalHalfEdge_unique hCubic x hx (h := (f.1, i))
      ((T.mem_externalHalfEdges x _).mpr ⟨hf, hi⟩)
    change G.endAt f.1 (Fin.rev i) = G.endAt g.1 (Fin.rev g.2)
    rw [show g = (f.1, i) from this.symm]
  have := hdel w (fun v ↦ decide (v = x)) (by
    intro f h0 h1
    have n0 : G.endAt f.1 0 ≠ x := fun h ↦ h1 (hfar f 0 h)
    have n1 : G.endAt f.1 1 ≠ x := fun h ↦ h0 (hfar f 1 h)
    change decide (G.endAt f.1 0 = x) = decide (G.endAt f.1 1 = x)
    rw [decide_eq_false n0, decide_eq_false n1]) x z hxw hz.2
  simp [hz.1] at this

/-- The degrees in two disjoint edge sets add up to at most the degree. -/
theorem degreeIn_add_le (F F' : Finset E) (hd : Disjoint F F') (v : V) :
    G.degreeIn F v + G.degreeIn F' v ≤ G.degree v := by
  have hdeg : G.degree v =
      ((Finset.univ : Finset (E × Fin 2)).filter fun h ↦ G.endAt h.1 h.2 = v).card :=
    Fintype.card_subtype _
  rw [hdeg, degreeIn, degreeIn, ← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro h hh
    simp only [Finset.mem_union, Finset.mem_filter] at hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hh with hh | hh <;> exact hh.2
  · rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp hd h1.1.1 h2.1.1

omit [DecidableEq E] in
/-- A circuit with at most two edges in a loopless graph has all its vertices among the ends of any
of its edges. -/
theorem mem_ends_of_card_le_two (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (C : G.OrdinaryCircuit)
    (hC : C.edges.card ≤ 2) {e : E} (he : e ∈ C.edges) {z : V}
    (hz : z ∈ G.edgeSupport C.edges) : z = G.endAt e 0 ∨ z = G.endAt e 1 := by
  by_contra hno
  push Not at hno
  have h1 := C.twoRegular _ (end_mem C he 0)
  have h2 := C.twoRegular _ (end_mem C he 1)
  have h3 := C.twoRegular _ hz
  have hsum := G.sum_degreeIn C.edges
  have hsub := Finset.sum_le_sum_of_subset (f := fun v ↦ G.degreeIn C.edges v)
    (Finset.subset_univ ({z, G.endAt e 0, G.endAt e 1} : Finset V))
  rw [Finset.sum_insert (by simp [hno.1, hno.2]), Finset.sum_insert (by simp [hl e]),
    Finset.sum_singleton] at hsub
  omega

/-- A removable circuit has at least three edges. -/
theorem three_le_card_of_removable (D : Display G) (hCubic : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (C : G.OrdinaryCircuit) (hR : D.Removable C) :
    3 ≤ C.edges.card := by
  by_contra hlt
  have hC : C.edges.card ≤ 2 := by omega
  -- some edge of the circuit is a spoke
  obtain ⟨e, he, heR⟩ : ∃ e ∈ C.edges, e ∉ D.rim := by
    by_contra hno
    push Not at hno
    exact not_removable_of_subset_rim D hCubic hl C hno hR
  -- then no edge of the circuit is a rim edge
  have hdis : ∀ R : G.OrdinaryCircuit, R.edges ⊆ D.rim →
      (∀ e, (∀ i, G.endAt e i ∈ G.edgeSupport R.edges) → e ∈ R.edges) →
      Disjoint C.edges R.edges := by
    intro R hRr hind
    rw [Finset.disjoint_left]
    intro f hf hfR
    refine heR (hRr (hind e fun i ↦ ?_))
    rcases mem_ends_of_card_le_two hl C hC hf (end_mem C he i) with h | h <;> rw [h]
    · exact end_mem R hfR 0
    · exact end_mem R hfR 1
  have h2 := C.twoRegular _ (end_mem C he 0)
  have hcon : ∀ R : G.OrdinaryCircuit, Disjoint C.edges R.edges →
      G.endAt e 0 ∈ G.edgeSupport R.edges → False := by
    intro R hd hx
    have h3 := R.twoRegular _ hx
    have h4 := degreeIn_add_le (G := G) C.edges R.edges hd (G.endAt e 0)
    rw [hCubic] at h4
    omega
  rcases D.cover (G.endAt e 0) with hx | hx
  · exact hcon D.A (hdis D.A Finset.subset_union_left D.inducedA) hx
  · exact hcon D.B (hdis D.B Finset.subset_union_right D.inducedB) hx

/-- The lift of an edge set to the prism: the first copy of each spoke. -/
def liftEdges (D : Display G) (F : Finset E) : Finset (E ⊕ {e // e ∉ D.rim}) :=
  F.map Function.Embedding.inl

theorem degreeIn_liftEdges (D : Display G) (F : Finset E) (v : V) :
    (prism G D).degreeIn (liftEdges D F) v = G.degreeIn F v := by
  symm
  unfold degreeIn
  apply Finset.card_bij (fun h _ ↦ ((Sum.inl h.1 : E ⊕ {e // e ∉ D.rim}), h.2))
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hh ⊢
    exact ⟨Finset.mem_map.mpr ⟨h.1, hh.1, rfl⟩, hh.2⟩
  · intro h _ h' _ heq
    simp only [Prod.mk.injEq, Sum.inl.injEq] at heq
    exact Prod.ext heq.1 heq.2
  · rintro ⟨x, i⟩ hh
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hh
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hh.1
    exact ⟨(e, i), by simpa using ⟨he, hh.2⟩, rfl⟩

theorem mem_edgeSupport_liftEdges (D : Display G) (F : Finset E) (v : V) :
    v ∈ (prism G D).edgeSupport (liftEdges D F) ↔ v ∈ G.edgeSupport F := by
  rw [← (prism G D).degreeIn_pos_iff_mem_edgeSupport, ← G.degreeIn_pos_iff_mem_edgeSupport,
    degreeIn_liftEdges]

/-- The lift of a circuit to the prism. -/
def liftCircuit (D : Display G) (C : G.OrdinaryCircuit) : (prism G D).OrdinaryCircuit where
  edges := liftEdges D C.edges
  nonempty := C.nonempty.map
  connected := by
    obtain ⟨r, hr, h⟩ := C.connected
    refine ⟨.inl r, Finset.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
    refine Relation.ReflTransGen.lift
      (Sum.inl : E → E ⊕ {e // e ∉ D.rim}) (fun a b hab ↦ ?_) _ _ (h e he)
    exact ⟨Finset.mem_map.mpr ⟨a, hab.1, rfl⟩, Finset.mem_map.mpr ⟨b, hab.2.1, rfl⟩, hab.2.2⟩
  twoRegular v hv := by
    rw [degreeIn_liftEdges]
    exact C.twoRegular v ((mem_edgeSupport_liftEdges D _ v).mp hv)

/-- The residual of the lifted circuit is 2-connected with the residual in the display. -/
theorem isTwoConnected_lift (D : Display G) (C : G.OrdinaryCircuit) (hR : D.Removable C) :
    IsTwoConnected (deleteEdges (prism G D) (liftCircuit D C).edges) := by
  refine isTwoConnected_of_joins (Equiv.refl V) (fun f ↦ ?_) hR
  by_cases hf : f.1 ∈ C.edges
  · have hf' : f.1 ∉ D.rim := fun h ↦ f.2 (Finset.mem_inter.mpr ⟨hf, h⟩)
    refine ⟨⟨.inr ⟨f.1, hf'⟩, fun h ↦ ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨e, -, he⟩ := Finset.mem_map.mp h
    exact Sum.inl_ne_inr he
  · refine ⟨⟨.inl f.1, fun h ↦ hf ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨e, he, hef⟩ := Finset.mem_map.mp h
    exact Sum.inl_injective hef ▸ he

end

/-- The theorem on displays gives Goddyn's prism conjecture. -/
theorem prismStatement (h : DisplayStatement.{u, v}) : PrismStatement.{u, v} := by
  intro V E _ _ _ _ G D hCubic hl
  rcases h G D hCubic hl with hP | ⟨C, hC⟩
  · exact Or.inl hP
  · refine Or.inr ⟨liftCircuit D C, ?_, isTwoConnected_lift D C hC⟩
    change 3 ≤ (C.edges.map Function.Embedding.inl).card
    rw [Finset.card_map]
    exact three_le_card_of_removable D hCubic hl C hC

end Bridge
end RemovableCircuits
end GraphPuzzles
