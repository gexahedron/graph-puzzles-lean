module

public import GraphPuzzles.Claims.TwoCircuitFourMatchings

/-!
# Four perfect matchings for a prescribed two-circuit factor

The proof works with circuits equipped with cyclic traversals. The construction
`toTraversedCircuit` supplies these traversals from ordinary circuits while keeping
their edge sets unchanged.
-/

@[expose] public section

namespace GraphPuzzles.Claims.GP42

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] {H : LoopMultigraph V E}

/-- A spanning two-circuit factor consists of two circuits whose vertex sets partition
the vertices. -/
structure Factor (H : LoopMultigraph V E) where
  A : H.OrdinaryCircuit
  B : H.OrdinaryCircuit
  disjoint : ∀ v, v ∈ H.edgeSupport A.edges → v ∉ H.edgeSupport B.edges
  cover : ∀ v, v ∈ H.edgeSupport A.edges ∨ v ∈ H.edgeSupport B.edges

/-- The complementary edge set of a factor. -/
def Factor.compl (F : Factor H) : Finset E := Finset.univ \ (F.A.edges ∪ F.B.edges)

/-- Both circuits are induced when each contains every edge between its vertices. -/
def Factor.IsInduced (F : Factor H) : Prop :=
  (∀ e, (∀ i, H.endAt e i ∈ H.edgeSupport F.A.edges) → e ∈ F.A.edges) ∧
  (∀ e, (∀ i, H.endAt e i ∈ H.edgeSupport F.B.edges) → e ∈ F.B.edges)

/-- Supply the two cyclic traversals required by the proof. -/
noncomputable def Factor.traverse (F : Factor H) : H.TwoCircuitFactor :=
  ⟨F.A.toTraversedCircuit, F.B.toTraversedCircuit, F.disjoint, F.cover⟩

/-- **Theorem 1.1.** The complementary matching of any chosen two-circuit factor can be
extended by three further perfect matchings to cover every edge. -/
theorem two_circuit_four_matchings_prescribed (F : Factor H)
    (hs : H.IsProperSnark) (hnotP : ¬ H.IsPetersen) :
    ∃ M : Fin 4 → Finset E, M 0 = F.compl ∧
      (∀ i, H.IsPerfectMatching (M i)) ∧ ∀ e, ∃ i, e ∈ M i :=
  Claims.two_circuit_four_matchings_prescribed F.traverse hs hnotP

/-- **Theorem 1.1.** Four is the least possible size of a cover by perfect matchings. -/
theorem two_circuit_perfect_matching_index_four (F : Factor H)
    (hs : H.IsProperSnark) (hnotP : ¬ H.IsPetersen) :
    PerfectMatchingIndexEq H 4 :=
  Claims.two_circuit_perfect_matching_index_four F.traverse hs hnotP

/-- **Corollary 1.2.** Both conclusions apply to permutation snarks and each choice
of a factor of two induced circuits. -/
theorem permutation_four_matchings (F : Factor H) (hF : F.IsInduced)
    (hs : H.IsProperSnark) (hnotP : ¬ H.IsPetersen) :
    PerfectMatchingIndexEq H 4 ∧
      ∃ M : Fin 4 → Finset E, M 0 = F.compl ∧
        (∀ i, H.IsPerfectMatching (M i)) ∧ ∀ e, ∃ i, e ∈ M i :=
  Claims.permutation_four_matchings F.traverse ⟨hF.1, hF.2⟩ hs hnotP

end GraphPuzzles.Claims.GP42
