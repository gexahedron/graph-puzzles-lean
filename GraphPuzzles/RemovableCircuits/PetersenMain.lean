module

public import GraphPuzzles.RemovableCircuits.PetersenUnique

@[expose] public section

/-!
# The Petersen exception

The contract theorems of the lane `Petersen`. In the other modules:
`Petersen.petersenDisplayStatement` (`PetersenBasic`), `Petersen.petersenPairStatement`
(`PetersenPair`), `Petersen.petersenUniqueDisplayStatement` (`PetersenUnique`). Here:
`Petersen.petersenPrismStatement`. A circuit of the prism with at least three edges uses at most one
copy of each spoke, so it projects to a circuit of the display with the same residual up to parallel
edges.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Petersen

open LoopMultigraph

universe u v

section Sub

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- A nonempty part of a circuit with degree two at each of its vertices is the whole circuit. -/
theorem eq_of_subset_circuit (C : G.OrdinaryCircuit) {F : Finset E} (hF : F ⊆ C.edges)
    (hne : F.Nonempty) (h2 : ∀ v ∈ G.edgeSupport F, G.degreeIn F v = 2) : F = C.edges := by
  -- an edge of the circuit adjacent to an edge of `F` belongs to `F`
  have step : ∀ x y, x ∈ F → y ∈ C.edges → G.EdgeAdjacent x y → y ∈ F := by
    rintro x y hx hy ⟨i, j, hij⟩
    have h1 := h2 _ (Weighted.mem_support hx i)
    have h3 := C.twoRegular _ (Weighted.mem_support (hF hx) i)
    unfold degreeIn at h1 h3
    have heq := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset_filter (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = G.endAt x i)
        (Finset.product_subset_product_left hF)) (by rw [h1, h3])
    have hm : (y, j) ∈ (C.edges ×ˢ (Finset.univ : Finset (Fin 2))).filter
        fun h ↦ G.endAt h.1 h.2 = G.endAt x i := by simp [hy, hij]
    rw [← heq] at hm
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1
  obtain ⟨r, hr, hconn⟩ := C.connected
  have key : ∀ e ∈ C.edges, (r ∈ F ↔ e ∈ F) := by
    intro e he
    have := hconn e he
    clear he
    induction this with
    | refl => rfl
    | tail _ hab ih =>
      obtain ⟨ha, hb, i, j, hij⟩ := hab
      exact ih.trans ⟨fun h ↦ step _ _ h hb ⟨i, j, hij⟩, fun h ↦ step _ _ h ha ⟨j, i, hij.symm⟩⟩
  obtain ⟨f, hf⟩ := hne
  exact Finset.Subset.antisymm hF fun e he ↦ (key e he).mp ((key f (hF hf)).mpr hf)

/-- Two parallel edges of a circuit are all its edges. -/
theorem card_of_parallel (C : G.OrdinaryCircuit) {x y : E} (hx : x ∈ C.edges) (hy : y ∈ C.edges)
    (hxy : x ≠ y) (hl : G.endAt x 0 ≠ G.endAt x 1) (hp : ∀ i, G.endAt y i = G.endAt x i) :
    C.edges.card = 2 := by
  rw [← eq_of_subset_circuit C (F := {x, y}) (by simp [Finset.insert_subset_iff, hx, hy])
    ⟨x, by simp⟩ ?_, Finset.card_pair hxy]
  intro v hv
  have hv' : v = G.endAt x 0 ∨ v = G.endAt x 1 := by
    obtain ⟨e, he, i, rfl⟩ := G.mem_edgeSupport_iff.mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [hp]
  simp only [degreeIn, Finset.card_filter, Finset.sum_product, Finset.sum_pair hxy,
    Fin.sum_univ_two, hp]
  rcases hv' with rfl | rfl
  · simp [hl.symm]
  · simp [hl]

end Sub

section Project

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} (D : Display G)

/-- The edge of the display under an edge of the prism. -/
def proj : E ⊕ {e // e ∉ D.rim} → E
  | .inl e => e
  | .inr e => e.1

theorem endAt_proj (x : E ⊕ {e // e ∉ D.rim}) (i : Fin 2) :
    G.endAt (proj D x) i = (prism G D).endAt x i := by
  cases x <;> rfl

variable {D}

/-- A circuit of the prism with at least three edges uses at most one copy of each spoke. -/
theorem proj_injOn (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (C : (prism G D).OrdinaryCircuit)
    (hC : 3 ≤ C.edges.card) : Set.InjOn (proj D) C.edges := by
  intro x hx y hy hxy
  by_contra hne
  have := card_of_parallel C hx hy hne
    (by rw [← endAt_proj, ← endAt_proj]; exact hl _)
    (fun i ↦ by rw [← endAt_proj, ← endAt_proj, hxy])
  omega

theorem degreeIn_proj {F : Finset (E ⊕ {e // e ∉ D.rim})} (hF : Set.InjOn (proj D) F) (v : V) :
    G.degreeIn (F.image (proj D)) v = (prism G D).degreeIn F v := by
  symm
  unfold degreeIn
  apply Finset.card_bij (fun h _ ↦ (proj D h.1, h.2))
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hh ⊢
    exact ⟨Finset.mem_image_of_mem _ hh.1, (endAt_proj D _ _).trans hh.2⟩
  · intro h hh h' hh' heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hh hh'
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hF hh.1 hh'.1 heq.1) heq.2
  · rintro ⟨e, i⟩ hh
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hh
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh.1
    refine ⟨(x, i), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hx, (endAt_proj D _ _).symm.trans hh.2⟩

/-- The projection of a circuit of the prism with at least three edges. -/
def projCircuit (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (C : (prism G D).OrdinaryCircuit)
    (hC : 3 ≤ C.edges.card) : G.OrdinaryCircuit where
  edges := C.edges.image (proj D)
  nonempty := C.nonempty.image _
  connected := by
    obtain ⟨r, hr, h⟩ := C.connected
    refine ⟨proj D r, Finset.mem_image_of_mem _ hr, fun e he ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    refine Relation.ReflTransGen.lift (proj D) (fun a b hab ↦ ?_) _ _ (h x hx)
    obtain ⟨ha, hb, i, j, hij⟩ := hab
    exact ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, i, j,
      (endAt_proj D a i).trans (hij.trans (endAt_proj D b j).symm)⟩
  twoRegular v hv := by
    rw [← G.degreeIn_pos_iff_mem_edgeSupport, degreeIn_proj (proj_injOn hl C hC)] at hv
    rw [degreeIn_proj (proj_injOn hl C hC)]
    exact C.twoRegular v (((prism G D).degreeIn_pos_iff_mem_edgeSupport _ _).mp hv)

/-- The residual in the display is 2-connected with the residual in the prism. -/
theorem removable_proj (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (C : (prism G D).OrdinaryCircuit)
    (hC : 3 ≤ C.edges.card) (hR : IsTwoConnected (deleteEdges (prism G D) C.edges)) :
    D.Removable (projCircuit hl C hC) := by
  refine Bridge.isTwoConnected_of_joins (Equiv.refl V) (fun x ↦ ?_) hR
  have hx : proj D x.1 ∉ C.edges.image (proj D) ∩ D.rim := by
    intro h
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h1
    -- a rim edge has only one copy in the prism
    have : y = x.1 := by
      obtain ⟨x, hxC⟩ := x
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl hyx
      · exact absurd (show y.1 ∈ D.rim from (show y.1 = x from hyx) ▸ h2) y.2
      · exact absurd h2 x.2
      · exact absurd h2 x.2
    exact x.2 (this ▸ hy)
  exact ⟨⟨_, hx⟩, Or.inl ⟨endAt_proj D x.1 0, endAt_proj D x.1 1⟩⟩

end Project

/-- The prism of the standard Petersen display has no circuit of length at least three whose edges
can be deleted leaving a 2-connected graph. -/
theorem petersenPrismStatement : PetersenPrismStatement.{u, v} := by
  rintro V E _ _ _ _ G D hD ⟨C, hC, hR⟩
  have hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1 := by
    obtain ⟨f, -⟩ := hD
    exact loopless_iso f loopless
  exact petersenDisplayStatement G D hD ⟨projCircuit hl C hC, removable_proj hl C hC hR⟩

end Petersen
end RemovableCircuits
end GraphPuzzles
