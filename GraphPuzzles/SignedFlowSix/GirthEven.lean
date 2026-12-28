module

public import GraphPuzzles.SignedFlowSix.Statements
public import GraphPuzzles.Bricks.Brick

@[expose] public section

/-! # Even edge sets and circuits, for the graphs of large girth -/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Girth

open LoopMultigraph

variable {V E V' E' : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']

omit [DecidableEq E] in
/-- The edge set of an ordinary circuit is even. -/
theorem circuit_even {G : LoopMultigraph V E} (C : G.OrdinaryCircuit) :
    G.IsEvenEdgeSet C.edges := by
  rw [G.isEvenEdgeSet_iff_even_degree]
  intro v
  by_cases hv : v ∈ G.edgeSupport C.edges
  · rw [C.twoRegular v hv]
    exact even_two
  · have h0 : G.degreeIn C.edges v = 0 := by
      unfold degreeIn
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h hh hv'
      apply hv
      unfold edgeSupport
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.1, (Finset.mem_product.mp hh).1, h.2, hv'⟩
    rw [h0]
    exact Even.zero

omit [DecidableEq E] [DecidableEq E'] in
/-- An injective morphism maps even edge sets to even edge sets. -/
theorem even_map {A : LoopMultigraph V E} {B : LoopMultigraph V' E'} (ψ : E ↪ E') (θ : V ↪ V')
    (h : ∀ e i, B.endAt (ψ e) i = θ (A.endAt e i)) {F : Finset E} (hF : A.IsEvenEdgeSet F) :
    B.IsEvenEdgeSet (F.map ψ) := by
  intro w
  rw [Finset.sum_map]
  by_cases hw : ∃ v, θ v = w
  · obtain ⟨v, rfl⟩ := hw
    rw [← hF v]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [edgeIncidence, h, θ.injective.eq_iff]
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    have h' : ∀ i, B.endAt (ψ e) i ≠ w := fun i hi ↦ hw ⟨_, (h e i).symm.trans hi⟩
    simp only [edgeIncidence, h' 0, h' 1, ite_false, add_zero]

omit [DecidableEq E] in
/-- A circuit is mapped by an injective morphism onto an edge set containing a circuit. -/
theorem circuit_map {A : LoopMultigraph V E} {B : LoopMultigraph V' E'} (ψ : E ↪ E') (θ : V ↪ V')
    (h : ∀ e i, B.endAt (ψ e) i = θ (A.endAt e i)) (C : A.OrdinaryCircuit) :
    ∃ D : B.OrdinaryCircuit, D.edges ⊆ C.edges.map ψ :=
  exists_circuit_of_even (even_map ψ θ h (circuit_even C)) (C.nonempty.map)

/-- A nonempty edge set without vertices of degree one contains a circuit. -/
theorem exists_circuit_of_no_leaf {G : LoopMultigraph V E} {F : Finset E} (hne : F.Nonempty)
    (h : ∀ e ∈ F, ∀ i, ∃ e' ∈ F, ∃ i', (e', i') ≠ (e, i) ∧ G.endAt e' i' = G.endAt e i) :
    ∃ C : G.OrdinaryCircuit, C.edges ⊆ F := by
  let G' : LoopMultigraph V F := ⟨fun e i ↦ G.endAt e.1 i⟩
  let f : F × Fin 2 → V := fun p ↦ G.endAt p.1.1 p.2
  let X : Finset V := Finset.univ.image f
  obtain ⟨e₀, he₀⟩ := hne
  have hX : X.Nonempty := ⟨f (⟨e₀, he₀⟩, 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcirc : G'.HasCircuitIn X := by
    by_contra hno
    have h1 := card_edgesIn_lt X hX hno
    have h2 : G'.edgesIn X = Finset.univ := by
      ext e
      simp only [mem_edgesIn, Finset.mem_univ, iff_true]
      exact fun k ↦ Finset.mem_image_of_mem f (Finset.mem_univ (e, k))
    have h3 : 2 * X.card ≤ (Finset.univ : Finset (F × Fin 2)).card := by
      refine Finset.mul_card_image_le_card _ _ ?_
      intro b hb
      obtain ⟨⟨e, i⟩, -, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨e', he', i', hn, hv⟩ := h e.1 e.2 i
      refine Finset.one_lt_card.mpr ⟨(e, i), ?_, (⟨e', he'⟩, i'), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      · intro heq
        apply hn
        rw [Prod.mk.injEq] at heq ⊢
        exact ⟨congrArg Subtype.val heq.1.symm, heq.2.symm⟩
    rw [h2] at h1
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h3
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨C, -⟩ := hcirc
  obtain ⟨D, hD⟩ := circuit_map (B := G) (Function.Embedding.subtype _)
    (Function.Embedding.refl V) (fun _ _ ↦ rfl) C
  refine ⟨D, fun e he ↦ ?_⟩
  obtain ⟨e', -, rfl⟩ := Finset.mem_map.mp (hD he)
  exact e'.2

/-- Girth at least three implies simple. -/
theorem simple_of_girth {S : SG} (h : S.GirthAtLeast 3) : S.IsSimple := by
  refine ⟨fun e he ↦ ?_, fun e e' hne hp ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_circuit_of_even (S.graph.singleton_loop_even e he)
      (Finset.singleton_nonempty e)
    have h1 := h C
    have h2 := Finset.card_le_card hC
    rw [Finset.card_singleton] at h2
    omega
  · have hev : S.graph.IsEvenEdgeSet {e, e'} := by
      intro v
      rw [Finset.sum_pair hne]
      unfold edgeIncidence
      rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1]
        exact CharTwo.add_self_eq_zero _
      · rw [h0, h1, add_comm (if S.graph.endAt e' 1 = v then (1 : F₂) else 0)]
        exact CharTwo.add_self_eq_zero _
    obtain ⟨C, hC⟩ := exists_circuit_of_even hev ⟨e, Finset.mem_insert_self _ _⟩
    have h1 := h C
    have h2 := (Finset.card_le_card hC).trans Finset.card_le_two
    omega

end Girth
end SignedFlowSix
end GraphPuzzles
