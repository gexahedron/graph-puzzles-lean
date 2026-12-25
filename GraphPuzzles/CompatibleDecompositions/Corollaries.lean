module

public import GraphPuzzles.CompatibleDecompositions.Basic
public import GraphPuzzles.CompatibleDecompositions.Parity
public import GraphPuzzles.Circuits.OrdinaryCircuit
public import CDCLean.NashWilliams
public import CDCLean.JaegerKilpatrick

@[expose] public section

/-!
# The corollary layer: circuit decompositions and tree packing

This file contains the parts of the proofs of Corollary 1.2 that do not use Theorem 1.1:

* a compatible partition into at most four even subgraphs gives a compatible circuit
  decomposition (`exists_compatible_decomposition_of_colouring`);
* the transitions of a circuit decomposition form a `2`-transition system, and a circuit
  decomposition compatible with them has no transition in common with the first one and is
  different from it (`mutuallyCompatible_of_compatible`);
* an `11`-edge-connected loopless Eulerian multigraph has six pairwise edge-disjoint spanning
  trees (`hasDisjointSpanningTrees_six`), by the theorem of Nash-Williams and Tutte, formalised
  in `cdc_lean` as `CDCLean.FiniteGraph.nashWilliamsTutte`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

instance decidableIncident (G : LoopMultigraph V E) (v : V) : DecidablePred (Incident G v) :=
  fun e ↦ inferInstanceAs (Decidable (∃ i : Fin 2, G.endAt e i = v))

/-! ### Degrees in loopless multigraphs -/

theorem degreeIn_eq_card_incident (hloop : Loopless G) (F : Finset E) (v : V) :
    G.degreeIn F v = (F.filter (Incident G v)).card := by
  classical
  simp only [degreeIn, Finset.card_filter, Finset.sum_product, Fin.sum_univ_two]
  apply Finset.sum_congr rfl
  intro e _
  have h := hloop e
  by_cases h0 : G.endAt e 0 = v <;> by_cases h1 : G.endAt e 1 = v
  · exact (h (h0.trans h1.symm)).elim
  · simp [h0, h1, Incident]
  · simp [h0, h1, Incident, Fin.exists_fin_two]
  · simp [h0, h1, Incident, Fin.exists_fin_two]

/-! ### Even cuts -/

/-- In an Eulerian multigraph every edge cut is even. -/
theorem even_card_edgeCut (hEul : Eulerian G) (X : Finset V) : Even (edgeCut G X).card := by
  classical
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h1 : ((edgeCut G X).card : F₂) =
      ∑ e, ∑ v ∈ X, G.edgeIncidence v e := by
    rw [edgeCut, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro e _
    simp only [edgeIncidence, Finset.sum_add_distrib]
    by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  rw [sum_edgeIncidence G v]
  exact (ZMod.natCast_eq_zero_iff_even).mpr (hEul v)

/-! ### Six spanning trees from `11`-edge-connectivity -/

/-- The multigraph as a `cdc_lean` finite graph. -/
def toFiniteGraph (G : LoopMultigraph V E) (hloop : Loopless G) : CDCLean.FiniteGraph V E :=
  ⟨G.endAt, hloop⟩

theorem toFiniteGraph_cut (hloop : Loopless G) (X : Finset V) :
    (toFiniteGraph G hloop).cut X = edgeCut G X := by
  classical
  ext e
  rw [CDCLean.FiniteGraph.cut, Finset.mem_filter, edgeCut, Finset.mem_filter]
  rfl

/-- The Nash-Williams–Tutte condition for six trees. -/
theorem satisfiesTreePackingCondition_six [Nonempty V] (hloop : Loopless G)
    (hEul : Eulerian G) (h11 : IsKEdgeConnected G 11) :
    (toFiniteGraph G hloop).SatisfiesTreePackingCondition 6 := by
  classical
  intro P
  set H := toFiniteGraph G hloop
  by_cases hsub : Subsingleton (Quotient P)
  · have hcard : Nat.card (Quotient P) ≤ 1 := by
      simpa [Nat.card_eq_fintype_card] using
        (Fintype.card_le_one_iff_subsingleton.mpr hsub)
    omega
  · let : Nontrivial (Quotient P) := not_subsingleton_iff_nontrivial.mp hsub
    have h12 : ∀ q : Quotient P, 12 ≤ (H.cut (CDCLean.FiniteGraph.classFinset P q)).card := by
      intro q
      rw [toFiniteGraph_cut]
      have h := h11 _ (CDCLean.FiniteGraph.classFinset_nonempty P q)
        (CDCLean.FiniteGraph.classFinset_ne_univ P q)
      obtain ⟨k, hk⟩ := even_card_edgeCut hEul (CDCLean.FiniteGraph.classFinset P q)
      omega
    have hsum : (∑ _q : Quotient P, 12) ≤
        ∑ q : Quotient P, (H.cut (CDCLean.FiniteGraph.classFinset P q)).card :=
      Finset.sum_le_sum fun q _ ↦ h12 q
    have hleft : (∑ _q : Quotient P, 12) = 12 * Nat.card (Quotient P) := by
      simp [Nat.card_eq_fintype_card, Nat.mul_comm]
    rw [hleft, H.sum_card_cut_classFinset P] at hsum
    omega

/-- A `cdc_lean` spanning tree is a spanning tree in the sense of `IsSpanningTree`. -/
theorem isSpanningTree_of_cdc (hloop : Loopless G) {S : Finset E}
    (h : (toFiniteGraph G hloop).IsSpanningTree S) : IsSpanningTree G S := by
  refine ⟨fun u w ↦ ?_, h.2⟩
  have hr : ((toFiniteGraph G hloop).supportGraph S).Reachable u w := h.1.preconnected u w
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  refine Relation.ReflTransGen.mono ?_ u w hr
  intro x y hxy
  rw [CDCLean.FiniteGraph.supportGraph_adj_iff] at hxy
  obtain ⟨_, e, he, h'⟩ := hxy
  refine ⟨e, he, ?_⟩
  simp only [toFiniteGraph] at h'
  rcases h' with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h'.2, h'.1⟩

/-- **Corollary 1.2, connectivity part.**  A loopless Eulerian multigraph that is
`11`-edge-connected has six pairwise edge-disjoint spanning trees. -/
theorem hasDisjointSpanningTrees_six [Nonempty V] (hloop : Loopless G) (hEul : Eulerian G)
    (h11 : IsKEdgeConnected G 11) : HasDisjointSpanningTrees G 6 := by
  obtain ⟨Tr, hTr, hdisj⟩ := ((toFiniteGraph G hloop).nashWilliamsTutte 6).2
    (satisfiesTreePackingCondition_six hloop hEul h11)
  exact ⟨Tr, fun t ↦ isSpanningTree_of_cdc hloop (hTr t), hdisj⟩

/-! ### Compatible circuit decompositions -/

/-- A circuit decomposition is compatible with `T` if none of its circuits contains both edges
of a transition of `T`. -/
def CompatibleWith (S : G.OrdinaryCircuitDecomposition) (T : TransitionSystem G) : Prop :=
  ∀ C ∈ S.circuits, ∀ v, ∀ t ∈ T.trans v, ¬ t ⊆ C.edges

theorem mem_edges_of_filter_length {L : List G.OrdinaryCircuit} {C : G.OrdinaryCircuit}
    (hC : C ∈ L) {e : E} (he : e ∈ C.edges) : 1 ≤ (L.filter fun D ↦ e ∈ D.edges).length := by
  apply List.length_pos_iff.mpr
  intro h
  have : C ∈ L.filter fun D ↦ e ∈ D.edges := List.mem_filter.mpr ⟨hC, by simpa using he⟩
  rw [h] at this
  simp at this

/-- **Corollary 1.2, first step.**  A compatible partition into at most four even subgraphs
gives a compatible circuit decomposition: decompose each part into circuits. -/
theorem exists_compatible_decomposition_of_colouring {T : TransitionSystem G} {c : E → Fin 4}
    (hc : IsCompatibleEvenColouring G T c) :
    ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T := by
  classical
  choose L hL using fun k : Fin 4 ↦
    G.decompose_even_edge_set_ordinary (Finset.univ.filter fun e ↦ c e = k) (hc.1 k)
  let S : G.OrdinaryCircuitDecomposition :=
    { circuits := L 0 ++ L 1 ++ L 2 ++ L 3
      coveredOnce := by
        intro e
        simp only [List.filter_append, List.length_append, hL, Finset.mem_filter,
          Finset.mem_univ, true_and]
        generalize c e = k
        fin_cases k <;> simp }
  refine ⟨S, ?_⟩
  intro C hC v t ht hsub
  -- all edges of `C` have the same colour
  have hcol : ∃ k, ∀ e ∈ C.edges, c e = k := by
    simp only [S, List.mem_append] at hC
    have key : ∀ k, C ∈ L k → ∀ e ∈ C.edges, c e = k := by
      intro k hCk e he
      have h1 := mem_edges_of_filter_length hCk he
      rw [hL k e] at h1
      by_contra hne
      simp [hne] at h1
    rcases hC with ((h | h) | h) | h
    · exact ⟨0, key 0 h⟩
    · exact ⟨1, key 1 h⟩
    · exact ⟨2, key 2 h⟩
    · exact ⟨3, key 3 h⟩
  obtain ⟨k, hk⟩ := hcol
  obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.mp (T.card_eq_two v t ht)
  have he : e ∈ C.edges := hsub (by simp)
  have hf : f ∈ C.edges := hsub (by simp)
  exact hc.2 v {e, f} ht e (by simp) f (by simp) hef ((hk e he).trans (hk f hf).symm)

/-- Two circuits of a decomposition sharing an edge are equal. -/
theorem decomp_eq_of_mem (S : G.OrdinaryCircuitDecomposition)
    {C C' : G.OrdinaryCircuit} (hC : C ∈ S.circuits) (hC' : C' ∈ S.circuits) {e : E}
    (he : e ∈ C.edges) (he' : e ∈ C'.edges) : C = C' := by
  classical
  by_contra hne
  have hsub : ({C, C'} : Finset G.OrdinaryCircuit) ⊆
      (S.circuits.filter fun D ↦ e ∈ D.edges).toFinset := by
    intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rw [List.mem_toFinset, List.mem_filter]
    rcases hD with rfl | rfl
    · exact ⟨hC, by simpa using he⟩
    · exact ⟨hC', by simpa using he'⟩
  have h1 := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [Finset.card_pair hne, S.coveredOnce e] at h1
  omega

/-- The edges of a circuit at one of its vertices. -/
theorem circuit_card_incident (hloop : Loopless G) (C : G.OrdinaryCircuit) {v : V}
    (hv : v ∈ G.edgeSupport C.edges) : (C.edges.filter (Incident G v)).card = 2 := by
  rw [← degreeIn_eq_card_incident hloop, C.twoRegular v hv]

/-- **The transitions of a circuit decomposition**: the pairs of edges consecutive, at their
common vertex, in one of its circuits. -/
noncomputable def decompTransitions (S : G.OrdinaryCircuitDecomposition) :
    TransitionSystem G := by
  classical
  exact
  { trans := fun v ↦ ((S.circuits.map fun C ↦ C.edges.filter (Incident G v)).toFinset).filter
      (·.card = 2)
    card_eq_two := fun v t ht ↦ (Finset.mem_filter.mp ht).2
    incident := by
      intro v t ht e he
      obtain ⟨ht', _⟩ := Finset.mem_filter.mp ht
      rw [List.mem_toFinset, List.mem_map] at ht'
      obtain ⟨C, _, rfl⟩ := ht'
      exact (Finset.mem_filter.mp he).2
    disjoint := by
      intro v t ht t' ht' hne
      obtain ⟨ht1, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1', _⟩ := Finset.mem_filter.mp ht'
      rw [List.mem_toFinset, List.mem_map] at ht1 ht1'
      obtain ⟨C, hC, rfl⟩ := ht1
      obtain ⟨C', hC', rfl⟩ := ht1'
      rw [Finset.disjoint_left]
      intro e he he'
      apply hne
      rw [decomp_eq_of_mem S hC hC' (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1] }

theorem mem_decompTransitions (S : G.OrdinaryCircuitDecomposition)
    {v : V} {t : Finset E} :
    t ∈ (decompTransitions S).trans v ↔ (∃ C ∈ S.circuits, C.edges.filter (Incident G v) = t) ∧
      t.card = 2 := by
  classical
  unfold decompTransitions
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map]

/-- **Corollary 1.2, last assertion.**  A circuit decomposition `S'` compatible with the
transitions of a circuit decomposition `S` has no transition in common with `S`, and no circuit
of `S` through a given edge is a circuit of `S'`. -/
theorem mutuallyCompatible_of_compatible (hloop : Loopless G)
    (S S' : G.OrdinaryCircuitDecomposition) (h : CompatibleWith S' (decompTransitions S)) :
    (∀ v, Disjoint ((decompTransitions S).trans v) ((decompTransitions S').trans v)) ∧
      ∀ e : E, ∃ C ∈ S.circuits, e ∈ C.edges ∧ ∀ C' ∈ S'.circuits, C'.edges ≠ C.edges := by
  classical
  constructor
  · intro v
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨⟨C', hC', rfl⟩, _⟩ := (mem_decompTransitions S').mp ht'
    exact h C' hC' v _ ht (Finset.filter_subset _ _)
  · intro e
    have h1 := S.coveredOnce e
    obtain ⟨C, hC⟩ : ∃ C, C ∈ S.circuits.filter fun D ↦ e ∈ D.edges := by
      by_contra hcon
      push Not at hcon
      have : S.circuits.filter (fun D ↦ e ∈ D.edges) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr hcon
      rw [this] at h1
      simp at h1
    obtain ⟨hCS, heC⟩ := List.mem_filter.mp hC
    have heC' : e ∈ C.edges := by simpa using heC
    refine ⟨C, hCS, heC', fun C' hC' hCC ↦ ?_⟩
    set v := G.endAt e 0
    have hv : v ∈ G.edgeSupport C.edges := (G.mem_edgeSupport_iff).mpr ⟨e, heC', 0, rfl⟩
    have ht : C.edges.filter (Incident G v) ∈ (decompTransitions S).trans v :=
      (mem_decompTransitions S).mpr ⟨⟨C, hCS, rfl⟩, circuit_card_incident hloop C hv⟩
    exact h C' hC' v _ ht (hCC ▸ Finset.filter_subset _ _)

/-- An Eulerian multigraph has a circuit decomposition. -/
theorem exists_ordinaryCircuitDecomposition (hEul : Eulerian G) :
    Nonempty G.OrdinaryCircuitDecomposition := by
  classical
  have heven : G.IsEvenEdgeSet Finset.univ := by
    intro v
    rw [sum_edgeIncidence G v]
    exact (ZMod.natCast_eq_zero_iff_even).mpr (hEul v)
  obtain ⟨L, hL⟩ := G.decompose_even_edge_set_ordinary Finset.univ heven
  exact ⟨⟨L, fun e ↦ by simp [hL e]⟩⟩

end CompatibleDecompositions
end GraphPuzzles
