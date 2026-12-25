module

public import GraphPuzzles.CompatibleDecompositions.Transitions

@[expose] public section

/-!
# The `K₅` example of Section 1

`K₅` has a circuit decomposition `S₅` into two circuits of length five (`0-1-2-3-4-0` and
`0-2-4-1-3-0`), and no circuit decomposition of `K₅` is compatible with the transitions of `S₅`
(Fleischner, Genest and Jackson, Section 2).  Proof: at every vertex a compatible circuit uses
at most one edge of each `5`-cycle, so it has as many edges of the first as of the second, and
a circuit of `K₅` with this property has four edges (a finite check); but `4 ∤ 10`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A finite set of edges listed along a walk of adjacent edges is edge-connected. -/
theorem edgeConnected_of_walk {F : Finset E} (f : ℕ → E) (n : ℕ) (hmem : ∀ i ≤ n, f i ∈ F)
    (hall : ∀ e ∈ F, ∃ i ≤ n, f i = e) (hadj : ∀ i < n, G.EdgeAdjacent (f i) (f (i + 1))) :
    G.EdgeConnected F := by
  have key : ∀ i ≤ n, Relation.ReflTransGen
      (fun x y : E ↦ x ∈ F ∧ y ∈ F ∧ G.EdgeAdjacent x y) (f 0) (f i) := by
    intro i
    induction i with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).tail ⟨hmem i (by omega), hmem (i + 1) hi, hadj i (by omega)⟩
  refine ⟨f 0, hmem 0 (Nat.zero_le _), fun e he ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := hall e he
  exact key i hi

/-- In a circuit decomposition the circuit sizes add up to the number of edges. -/
theorem sum_card_circuits (S : G.OrdinaryCircuitDecomposition) :
    (S.circuits.map fun C ↦ C.edges.card).sum = Fintype.card E := by
  have key : ∀ L : List G.OrdinaryCircuit,
      (L.map fun C ↦ C.edges.card).sum = ∑ e, (L.filter fun C ↦ e ∈ C.edges).length := by
    intro L
    induction L with
    | nil => simp
    | cons C L ih =>
      have h : ∀ e, ((C :: L).filter fun D ↦ e ∈ D.edges).length =
          (if e ∈ C.edges then 1 else 0) + (L.filter fun D ↦ e ∈ D.edges).length := by
        intro e
        by_cases he : e ∈ C.edges
        · simp [he, add_comm]
        · simp [he]
      rw [List.map_cons, List.sum_cons, ih, sum_congr rfl fun e _ ↦ h e, sum_add_distrib,
        sum_boole]
      simp
  rw [key, ← card_univ, card_eq_sum_ones]
  exact sum_congr rfl fun e _ ↦ S.coveredOnce e

/-! ### `K₅` -/

/-- `K₅`, with the edges in lexicographic order. -/
def K5 : LoopMultigraph (Fin 5) (Fin 10) :=
  ⟨![![0, 1], ![0, 2], ![0, 3], ![0, 4], ![1, 2], ![1, 3], ![1, 4], ![2, 3], ![2, 4], ![3, 4]]⟩

theorem K5_loopless : Loopless K5 := by unfold Loopless; decide

/-- `K5` is the complete graph: every pair of distinct vertices is joined by exactly one edge. -/
theorem K5_complete : ∀ u v : Fin 5, u ≠ v →
    (univ.filter fun e : Fin 10 ↦ (K5.endAt e 0 = u ∧ K5.endAt e 1 = v) ∨
      (K5.endAt e 0 = v ∧ K5.endAt e 1 = u)).card = 1 := by
  decide

/-- The edges of the circuit `0-1-2-3-4-0`. -/
def walk1 : ℕ → Fin 10 := fun i ↦ [0, 4, 7, 9, 3].getD i 0

/-- The edges of the circuit `0-2-4-1-3-0`. -/
def walk2 : ℕ → Fin 10 := fun i ↦ [1, 8, 6, 5, 2].getD i 0

def edges1 : Finset (Fin 10) := {0, 4, 7, 9, 3}

def edges2 : Finset (Fin 10) := {1, 8, 6, 5, 2}

theorem K5_twoRegular1 : ∀ v : Fin 5, v ∈ K5.edgeSupport edges1 → K5.degreeIn edges1 v = 2 := by
  decide

theorem K5_twoRegular2 : ∀ v : Fin 5, v ∈ K5.edgeSupport edges2 → K5.degreeIn edges2 v = 2 := by
  decide

theorem walk_check1 : (∀ i ≤ 4, walk1 i ∈ edges1) ∧ (∀ e ∈ edges1, ∃ i ≤ 4, walk1 i = e) ∧
    ∀ i < 4, K5.EdgeAdjacent (walk1 i) (walk1 (i + 1)) := by
  refine ⟨fun i hi ↦ ?_, by decide, fun i hi ↦ ?_⟩
  · interval_cases i <;> decide
  · unfold EdgeAdjacent; interval_cases i <;> decide

theorem walk_check2 : (∀ i ≤ 4, walk2 i ∈ edges2) ∧ (∀ e ∈ edges2, ∃ i ≤ 4, walk2 i = e) ∧
    ∀ i < 4, K5.EdgeAdjacent (walk2 i) (walk2 (i + 1)) := by
  refine ⟨fun i hi ↦ ?_, by decide, fun i hi ↦ ?_⟩
  · interval_cases i <;> decide
  · unfold EdgeAdjacent; interval_cases i <;> decide

/-- The circuit `0-1-2-3-4-0` of `K₅`. -/
def circ1 : K5.OrdinaryCircuit where
  edges := edges1
  nonempty := ⟨0, by decide⟩
  connected := edgeConnected_of_walk walk1 4 walk_check1.1 walk_check1.2.1 walk_check1.2.2
  twoRegular := K5_twoRegular1

/-- The circuit `0-2-4-1-3-0` of `K₅`. -/
def circ2 : K5.OrdinaryCircuit where
  edges := edges2
  nonempty := ⟨1, by decide⟩
  connected := edgeConnected_of_walk walk2 4 walk_check2.1 walk_check2.2.1 walk_check2.2.2
  twoRegular := K5_twoRegular2

/-- The decomposition of `K₅` into the two circuits of length five. -/
def S5 : K5.OrdinaryCircuitDecomposition where
  circuits := [circ1, circ2]
  coveredOnce := by
    intro e
    show ([circ1, circ2].filter fun C ↦ e ∈ C.edges).length = 1
    simp only [List.filter_cons, List.filter_nil, circ1, circ2]
    fin_cases e <;> decide

/-- The finite check: a nonempty set of edges of `K₅` with degree `0` or `2` at every vertex
that contains neither transition of `S₅` at any vertex has four edges. -/
theorem K5_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let F : Finset (Fin 10) :=
      univ.filter fun e ↦ (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] : Fin 10 → Bool) e = true
    F.Nonempty → (∀ v, (F.filter (Incident K5 v)).card = 0 ∨ (F.filter (Incident K5 v)).card = 2) →
      (∀ v, ¬ edges1.filter (Incident K5 v) ⊆ F) → (∀ v, ¬ edges2.filter (Incident K5 v) ⊆ F) →
        F.card = 4 := by
  decide +kernel

theorem K5_circuit_card {C : K5.OrdinaryCircuit} (h1 : ∀ v, ¬ edges1.filter (Incident K5 v) ⊆ C.edges)
    (h2 : ∀ v, ¬ edges2.filter (Incident K5 v) ⊆ C.edges) : C.edges.card = 4 := by
  set b : Fin 10 → Bool := fun e ↦ decide (e ∈ C.edges)
  have hF : C.edges = univ.filter fun e ↦
      (![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9] : Fin 10 → Bool) e = true := by
    ext e; fin_cases e <;> simp [b]
  have hdeg : ∀ v, (C.edges.filter (Incident K5 v)).card = 0 ∨
      (C.edges.filter (Incident K5 v)).card = 2 := by
    intro v
    by_cases hv : v ∈ K5.edgeSupport C.edges
    · exact Or.inr (circuit_card_incident K5_loopless C hv)
    · left
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro e he ⟨i, hi⟩
      exact hv ((mem_edgeSupport_iff K5).mpr ⟨e, he, i, hi⟩)
  rw [hF] at hdeg h1 h2 ⊢
  exact K5_check _ _ _ _ _ _ _ _ _ _ (hF ▸ C.nonempty) hdeg h1 h2

theorem edges1_pair : ∀ v, (edges1.filter (Incident K5 v)).card = 2 := by decide

theorem edges2_pair : ∀ v, (edges2.filter (Incident K5 v)).card = 2 := by decide

/-- **Section 1** (Fleischner, Genest and Jackson): `K₅` has a circuit decomposition into two
circuits of length five, and no circuit decomposition of `K₅` is compatible with its
transitions. -/
theorem K5_example :
    S5.circuits.length = 2 ∧ (∀ C ∈ S5.circuits, C.edges.card = 5) ∧
      ¬ ∃ S : K5.OrdinaryCircuitDecomposition, CompatibleWith S (decompTransitions S5) := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨S, hS⟩
  have h4 : ∀ C ∈ S.circuits, C.edges.card = 4 := by
    intro C hC
    refine K5_circuit_card (fun v hsub ↦ ?_) (fun v hsub ↦ ?_)
    · refine hS C hC v _ ((mem_decompTransitions S5).mpr ⟨⟨circ1, by simp [S5], rfl⟩, ?_⟩) hsub
      exact edges1_pair v
    · refine hS C hC v _ ((mem_decompTransitions S5).mpr ⟨⟨circ2, by simp [S5], rfl⟩, ?_⟩) hsub
      exact edges2_pair v
  have hsum := sum_card_circuits S
  rw [List.map_congr_left h4, List.map_const', List.sum_replicate, smul_eq_mul,
    Fintype.card_fin] at hsum
  omega

end CompatibleDecompositions
end GraphPuzzles
