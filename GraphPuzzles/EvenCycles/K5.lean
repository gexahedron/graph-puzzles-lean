module

public import GraphPuzzles.EvenCycles.Necessity

@[expose] public section

/-!
# Even-cycle decompositions: necessary conditions, and `K₅` (§1)

The introduction: *A connected graph with such a decomposition is Eulerian and has an even
number of edges. The converse fails for `K₅`.*

* `even_degree_of_hasEvenCycleDecomposition`, `even_card_of_hasEvenCycleDecomposition`: a graph
  with an even-cycle decomposition has all degrees even (a connected one is Eulerian, by
  Euler's theorem) and an even number of edges.
* `K5`: the complete graph on five vertices, connected, `4`-regular, with `10` edges, and
  `k5_not_hasEvenCycleDecomposition`: it has no even-cycle decomposition. A cycle of a simple
  graph on five vertices has at most five edges, and at least three; so an even cycle has four
  edges, and `4` does not divide `10`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

section General

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]
variable (H : LoopMultigraph W X)

theorem degree_eq_degreeIn_univ (v : W) : H.degree v = H.degreeIn Finset.univ v := by
  unfold degree halfEdgesAt degreeIn
  rw [Fintype.card_subtype, Finset.univ_product_univ]
  rfl

/-- The cycles of a decomposition, counted with their edges. -/
theorem card_eq_sum_circuits (D : H.OrdinaryCircuitDecomposition) :
    Fintype.card X = (D.circuits.map fun C ↦ C.edges.card).sum := by
  have h := sum_circuits D (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact h

/-- A cycle meets every vertex in `0` or `2` edge ends. -/
theorem degreeIn_circuit_cast (C : H.OrdinaryCircuit) (v : W) :
    (H.degreeIn C.edges v : F₂) = 0 := by
  by_cases hs : v ∈ H.edgeSupport C.edges
  · rw [C.twoRegular v hs]; rfl
  · have : H.degreeIn C.edges v = 0 := by
      by_contra h0
      exact hs ((H.degreeIn_pos_iff_mem_edgeSupport C.edges v).mp (Nat.pos_of_ne_zero h0))
    rw [this]; rfl

/-- **A graph with an even-cycle decomposition has all degrees even** (for a connected graph:
it is Eulerian). Every partition of the edges into cycles will do. -/
theorem even_degree_of_decomposition (D : H.OrdinaryCircuitDecomposition) (v : W) :
    Even (H.degree v) := by
  rw [← ZMod.natCast_eq_zero_iff_even, degree_eq_degreeIn_univ, degreeIn_cast,
    sum_circuits D (H.edgeIncidence v)]
  refine List.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨C, -, rfl⟩ := List.mem_map.mp hm
  rw [← degreeIn_cast]
  exact degreeIn_circuit_cast H C v

theorem even_degree_of_hasEvenCycleDecomposition (h : HasEvenCycleDecomposition H) (v : W) :
    Even (H.degree v) :=
  even_degree_of_decomposition H h.choose v

/-- **A graph with an even-cycle decomposition has an even number of edges.** -/
theorem even_card_of_hasEvenCycleDecomposition (h : HasEvenCycleDecomposition H) :
    Even (Fintype.card X) := by
  obtain ⟨D, hD⟩ := h
  rw [card_eq_sum_circuits H D]
  have : ∀ L : List H.OrdinaryCircuit, (∀ C ∈ L, Even C.edges.card) →
      Even (L.map fun C ↦ C.edges.card).sum := by
    intro L hL
    induction L with
    | nil => exact ⟨0, rfl⟩
    | cons C L ih =>
      rw [List.map_cons, List.sum_cons]
      exact (hL C List.mem_cons_self).add (ih fun C' hC' ↦ hL C' (List.mem_cons_of_mem _ hC'))
  exact this _ hD

/-- A cycle has as many edges as vertices. -/
theorem card_support_circuit (C : H.OrdinaryCircuit) :
    (H.edgeSupport C.edges).card = C.edges.card := by
  have h := H.sum_degreeIn C.edges
  have h0 : ∀ v, v ∉ H.edgeSupport C.edges → H.degreeIn C.edges v = 0 := by
    intro v hv
    by_contra h0
    exact hv ((H.degreeIn_pos_iff_mem_edgeSupport C.edges v).mp (Nat.pos_of_ne_zero h0))
  have hsum : ∑ v, H.degreeIn C.edges v = ∑ v ∈ H.edgeSupport C.edges, 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (H.edgeSupport C.edges))
      (fun v _ hv ↦ h0 v hv)]
    exact Finset.sum_congr rfl fun v hv ↦ C.twoRegular v hv
  rw [hsum, Finset.sum_const, smul_eq_mul] at h
  omega

end General

/-! ### `K₅` -/

/-- The edges of `K₅`: pairs `i < j` of vertices. -/
abbrev K5Edge := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- The complete graph `K₅`. -/
def K5 : LoopMultigraph (Fin 5) K5Edge where
  endAt p i := if i = 0 then p.1.1 else p.1.2

theorem k5_endAt_zero (p : K5Edge) : K5.endAt p 0 = p.1.1 := rfl

theorem k5_endAt_one (p : K5Edge) : K5.endAt p 1 = p.1.2 := rfl

theorem k5_card_edges : Fintype.card K5Edge = 10 := by decide

theorem k5_degree (v : Fin 5) : K5.degree v = 4 := by
  revert v; decide

theorem k5_loopless (p : K5Edge) : K5.endAt p 0 ≠ K5.endAt p 1 := by
  rw [k5_endAt_zero, k5_endAt_one]; exact p.2.ne

theorem k5_connected : K5.IsConnected := by
  intro c hc u w
  rcases lt_trichotomy u w with h | rfl | h
  · exact hc ⟨(u, w), h⟩
  · rfl
  · exact (hc ⟨(w, u), h⟩).symm

/-- Two edges of `K₅` with the same two ends are equal. -/
theorem k5_edge_eq {p q : K5Edge} {a b : Fin 5}
    (hp0 : p.1.1 = a ∨ p.1.1 = b) (hp1 : p.1.2 = a ∨ p.1.2 = b)
    (hq0 : q.1.1 = a ∨ q.1.1 = b) (hq1 : q.1.2 = a ∨ q.1.2 = b) : p = q := by
  obtain ⟨⟨p0, p1⟩, hp⟩ := p
  obtain ⟨⟨q0, q1⟩, hq⟩ := q
  dsimp only at hp hq hp0 hp1 hq0 hq1
  rw [Fin.lt_def] at hp hq
  simp only [Fin.ext_iff] at hp0 hp1 hq0 hq1
  have e0 : p0 = q0 := Fin.ext (by omega)
  have e1 : p1 = q1 := Fin.ext (by omega)
  subst e0 e1
  rfl

/-- A cycle of `K₅` with an even number of edges has four edges. -/
theorem k5_even_circuit (C : K5.OrdinaryCircuit) (hC : Even C.edges.card) :
    C.edges.card = 4 := by
  have hs := card_support_circuit K5 C
  have h5 : (K5.edgeSupport C.edges).card ≤ 5 := by
    simpa using Finset.card_le_univ (K5.edgeSupport C.edges)
  have hpos : 0 < C.edges.card := Finset.card_pos.mpr C.nonempty
  have h2 : C.edges.card ≠ 2 := by
    intro h2
    obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp h2
    rw [h2] at hs
    obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hs
    have hmem : ∀ r ∈ C.edges, ∀ i : Fin 2, K5.endAt r i = a ∨ K5.endAt r i = b := by
      intro r hr i
      have : K5.endAt r i ∈ K5.edgeSupport C.edges :=
        (K5.mem_edgeSupport_iff).mpr ⟨r, hr, i, rfl⟩
      rw [hab] at this
      simpa using this
    have hp : p ∈ C.edges := by rw [hpq']; simp
    have hq : q ∈ C.edges := by rw [hpq']; simp
    exact hpq (k5_edge_eq (hmem p hp 0) (hmem p hp 1) (hmem q hq 0) (hmem q hq 1))
  obtain ⟨k, hk⟩ := hC
  omega

/-- **`K₅` has no even-cycle decomposition**, although it is connected, `4`-regular (Eulerian)
and has `10` edges. -/
theorem k5_not_hasEvenCycleDecomposition : ¬ HasEvenCycleDecomposition K5 := by
  rintro ⟨D, hD⟩
  have h := card_eq_sum_circuits K5 D
  rw [k5_card_edges] at h
  have h4 : (D.circuits.map fun C ↦ C.edges.card) = D.circuits.map fun _ ↦ 4 :=
    List.map_congr_left fun C hC ↦ k5_even_circuit C (hD C hC)
  rw [h4, List.map_const', List.sum_replicate, smul_eq_mul] at h
  omega

end GraphPuzzles.EvenCycles
