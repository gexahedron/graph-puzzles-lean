module

public import GraphPuzzles.FlowPolynomial.RecurrenceA

@[expose] public section

/-!
# The flow identities for `B(·)` and the identification with the graphs of AK16

* `F_{B(P')} = (q - 2) F_{B(P)}`: the digon rule at one copy of the new vertex and suppression of
  the other copy.
* `B(Y)`, `B(P)`, `B(Z)` are the graphs `H₁`, `H₂`, `H₃` of AK16, Figure 6, for the multigraph
  `K = B(P₀)` formed by the two copies of `G` and the joined dangling edges other than `i, j`,
  with terminals the two copies of `att i` and `att j`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE uD

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

variable {V : Type uV} {E : Type uE} {D : Type uD}
variable [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]

/-! ### `F_{B(P')} = (q - 2) F_{B(P)}` -/

section BPp

variable (G : LoopMultigraph V E) (att : D ⊕ Unit → V)

/-- `B(P')`. -/
abbrev graphBPp := graphB (graphPp G att) (attPp att)

/-- The two joined new dangling edges, edges of `B(P')`. -/
def h1Pp : (E ⊕ Unit) ⊕ ((E ⊕ Unit) ⊕ (D ⊕ Fin 2)) := Sum.inr (Sum.inr (Sum.inr 0))

/-- The second one. -/
def h2Pp : {x : (E ⊕ Unit) ⊕ ((E ⊕ Unit) ⊕ (D ⊕ Fin 2)) // x ≠ h1Pp} :=
  ⟨Sum.inr (Sum.inr (Sum.inr 1)), by simp [h1Pp]⟩

theorem contractVertex_h1Pp (y : (V ⊕ Unit) ⊕ (V ⊕ Unit)) :
    contractVertex (graphBPp G att) h1Pp y =
      if y = Sum.inl (Sum.inr ()) then Sum.inr (Sum.inr ()) else y := rfl

/-- `B(P')/h₁ - h₂`. -/
abbrev graphX1 := deleteEdge (contractEdge (graphBPp G att) h1Pp) h2Pp

/-- The edge of the second copy at the new vertex, an edge of `X₁`. -/
def cPp : {y : {x : (E ⊕ Unit) ⊕ ((E ⊕ Unit) ⊕ (D ⊕ Fin 2)) // x ≠ h1Pp} // y ≠ h2Pp} :=
  ⟨⟨Sum.inr (Sum.inl (Sum.inr ())), by simp [h1Pp]⟩, by simp [h2Pp]⟩

theorem contractVertex_cPp (y : (V ⊕ Unit) ⊕ (V ⊕ Unit)) :
    contractVertex (graphX1 G att) cPp y =
      if y = Sum.inr (Sum.inl (att (Sum.inr ()))) then Sum.inr (Sum.inr ()) else y := rfl

/-- Edges of `X₁/c`. -/
def tauBPp : {z : {y : {x : (E ⊕ Unit) ⊕ ((E ⊕ Unit) ⊕ (D ⊕ Fin 2)) // x ≠ h1Pp} // y ≠ h2Pp} //
    z ≠ cPp} ≃ E ⊕ (E ⊕ (D ⊕ Unit)) where
  toFun x := match x with
    | ⟨⟨⟨Sum.inl (Sum.inl e), _⟩, _⟩, _⟩ => Sum.inl e
    | ⟨⟨⟨Sum.inl (Sum.inr _), _⟩, _⟩, _⟩ => Sum.inr (Sum.inr (Sum.inr ()))
    | ⟨⟨⟨Sum.inr (Sum.inl (Sum.inl e)), _⟩, _⟩, _⟩ => Sum.inr (Sum.inl e)
    | ⟨⟨⟨Sum.inr (Sum.inl (Sum.inr _)), _⟩, _⟩, _⟩ => Sum.inr (Sum.inr (Sum.inr ()))
    | ⟨⟨⟨Sum.inr (Sum.inr (Sum.inl d)), _⟩, _⟩, _⟩ => Sum.inr (Sum.inr (Sum.inl d))
    | ⟨⟨⟨Sum.inr (Sum.inr (Sum.inr _)), _⟩, _⟩, _⟩ => Sum.inr (Sum.inr (Sum.inr ()))
  invFun y := match y with
    | Sum.inl e => ⟨⟨⟨Sum.inl (Sum.inl e), by simp [h1Pp]⟩, by simp [h2Pp]⟩, by simp [cPp]⟩
    | Sum.inr (Sum.inr (Sum.inr ())) =>
        ⟨⟨⟨Sum.inl (Sum.inr ()), by simp [h1Pp]⟩, by simp [h2Pp]⟩, by simp [cPp]⟩
    | Sum.inr (Sum.inl e) =>
        ⟨⟨⟨Sum.inr (Sum.inl (Sum.inl e)), by simp [h1Pp]⟩, by simp [h2Pp]⟩, by simp [cPp]⟩
    | Sum.inr (Sum.inr (Sum.inl d)) =>
        ⟨⟨⟨Sum.inr (Sum.inr (Sum.inl d)), by simp [h1Pp]⟩, by simp [h2Pp]⟩, by simp [cPp]⟩
  left_inv x := by
    rcases x with ⟨⟨⟨(e | _) | (e | _) | (d | k), h⟩, h'⟩, h''⟩
    · rfl
    · rfl
    · rfl
    · exact absurd rfl h''
    · rfl
    · rcases fin2_cases k with rfl | rfl
      · exact absurd rfl h
      · exact absurd rfl h'
  right_inv y := by rcases y with e | e | d | _ <;> rfl

/-- `X₁/c ≅ B(P)`. -/
def relabelBPp : Relabel (contractEdge (graphX1 G att) cPp) (graphB G att) :=
  Relabel.ofLeftInverse (tauBPp (D := D))
    (Sum.elim (Sum.elim Sum.inl (fun _ ↦ Sum.inr (att (Sum.inr ()))))
      (Sum.elim Sum.inr (fun _ ↦ Sum.inr (att (Sum.inr ())))))
    (Sum.elim (fun v ↦ Sum.inl (Sum.inl v))
      (fun v ↦ if v = att (Sum.inr ()) then Sum.inr (Sum.inr ()) else Sum.inr (Sum.inl v)))
    (fun x i ↦ by
      rw [contractEdge_endAt, contractVertex_cPp, deleteEdge_endAt, contractEdge_endAt,
        contractVertex_h1Pp]
      rcases (graphBPp G att).endAt x.1.1.1 i with (v | _) | (v | _)
      · simp
      · simp
      · by_cases hv : v = att (Sum.inr ()) <;> simp [hv]
      · simp)
    (fun x i ↦ by
      rcases x with ⟨⟨⟨(e | _) | (e | _) | (d | k), h⟩, h'⟩, h''⟩
      · simp [tauBPp, deleteEdge_endAt, contractEdge_endAt, contractVertex_cPp,
          contractVertex_h1Pp]
      · fin_cases i <;> simp [tauBPp, deleteEdge_endAt, contractEdge_endAt, contractVertex_cPp,
          contractVertex_h1Pp]
      · simp only [tauBPp, contractEdge_endAt, contractVertex_cPp, deleteEdge_endAt,
          contractVertex_h1Pp]
        by_cases hv : G.endAt e i = att (Sum.inr ()) <;> simp [hv]
      · exact absurd rfl h''
      · fin_cases i
        · simp [tauBPp, deleteEdge_endAt, contractEdge_endAt, contractVertex_cPp,
            contractVertex_h1Pp]
        · simp only [tauBPp, contractEdge_endAt, contractVertex_cPp, deleteEdge_endAt,
            contractVertex_h1Pp]
          by_cases hv : att (Sum.inl d) = att (Sum.inr ()) <;> simp [hv]
      · rcases fin2_cases k with rfl | rfl
        · exact absurd rfl h
        · exact absurd rfl h')

theorem not_bridgeless_X1_del : ¬ (deleteEdge (graphX1 G att) cPp).IsBridgeless := by
  refine not_bridgeless_of_unique_end _ (Sum.inr (Sum.inr ()))
    ⟨⟨⟨Sum.inl (Sum.inr ()), by simp [h1Pp]⟩,
      by intro h; simpa [h2Pp] using congrArg Subtype.val h⟩,
      by intro h; simpa [cPp] using congrArg Subtype.val (congrArg Subtype.val h)⟩ 1 rfl
    (by simp [deleteEdge_endAt, contractEdge_endAt, contractVertex_h1Pp]) ?_
  rintro ⟨⟨⟨(e | _) | (e | _) | (d | k), h⟩, h'⟩, h''⟩ i hi
  · simp [deleteEdge_endAt, contractEdge_endAt, contractVertex_h1Pp] at hi
  · rfl
  · simp [deleteEdge_endAt, contractEdge_endAt, contractVertex_h1Pp] at hi
  · exact absurd rfl h''
  · fin_cases i <;> simp [deleteEdge_endAt, contractEdge_endAt, contractVertex_h1Pp] at hi
  · rcases fin2_cases k with rfl | rfl
    · exact absurd rfl h
    · exact absurd rfl h'

/-- Contracting `h₂` in `B(P') - h₁` gives `X₁`. -/
def relabelBPp' : Relabel (contractEdge (deleteEdge (graphBPp G att) h1Pp) h2Pp) (graphX1 G att) :=
  Relabel.ofEdgeEquiv (Equiv.refl _) fun _ _ ↦ rfl

theorem not_bridgeless_BPp_del :
    ¬ (deleteEdge (deleteEdge (graphBPp G att) h1Pp) h2Pp).IsBridgeless := by
  refine not_bridgeless_of_unique_end _ (Sum.inl (Sum.inr ()))
    ⟨⟨Sum.inl (Sum.inr ()), by simp [h1Pp]⟩,
      by intro h; simpa [h2Pp] using congrArg Subtype.val h⟩ 1 rfl
    (by simp [deleteEdge_endAt]) ?_
  rintro ⟨⟨(e | _) | (e | _) | (d | k), h⟩, h'⟩ i hi
  · simp [deleteEdge_endAt] at hi
  · rfl
  · simp [deleteEdge_endAt] at hi
  · fin_cases i <;> simp [deleteEdge_endAt] at hi
  · fin_cases i <;> simp [deleteEdge_endAt] at hi
  · rcases fin2_cases k with rfl | rfl
    · exact absurd rfl h
    · exact absurd rfl h'

/-- **Lemma recurrence (i)**, the `B`-side: `F_{B(P')} = (q - 2) F_{B(P)}`. -/
theorem flowPoly_graphBPp :
    flowPoly (graphBPp G att) = (Polynomial.X - 2) * flowPoly (graphB G att) := by
  have hX1 : flowPoly (graphX1 G att) = flowPoly (graphB G att) := by
    rw [flowPoly_delete_contract (graphX1 G att) cPp
        (by simp [cPp, deleteEdge_endAt, contractEdge_endAt, contractVertex_h1Pp]),
      flowPoly_eq_of_relabel (relabelBPp G att),
      flowPoly_eq_zero_of_not_bridgeless (not_bridgeless_X1_del G att), sub_zero]
  rw [flowPoly_delete_contract (graphBPp G att) h1Pp (by simp [h1Pp]),
    flowPoly_loop (contractEdge (graphBPp G att) h1Pp) h2Pp rfl,
    flowPoly_delete_contract (deleteEdge (graphBPp G att) h1Pp) h2Pp
      (by simp [h2Pp, deleteEdge_endAt]),
    flowPoly_eq_of_relabel (relabelBPp' G att),
    flowPoly_eq_zero_of_not_bridgeless (not_bridgeless_BPp_del G att), hX1]
  ring

end BPp

/-! ### `B(Y)`, `B(P)`, `B(Z)` as the graphs of AK16, Figure 6 -/

section BY

variable (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V)

/-- The multigraph `K`: the two copies of `G` and the joined dangling edges other than `i, j`. -/
abbrev graphK := graphB G (fun d ↦ att (Sum.inl d))

/-- The four terminals: the two copies of `att i` and `att j`. -/
def termK : Fin 4 → V ⊕ V :=
  ![Sum.inl (att (Sum.inr 0)), Sum.inl (att (Sum.inr 1)), Sum.inr (att (Sum.inr 0)),
    Sum.inr (att (Sum.inr 1))]

/-- Edges of `B(Y)` and `H₁`. -/
def tauH1 : (E ⊕ Fin 2) ⊕ ((E ⊕ Fin 2) ⊕ Option D) ≃ (E ⊕ (E ⊕ D)) ⊕ Fin 5 where
  toFun x := match x with
    | Sum.inl (Sum.inl e) => Sum.inl (Sum.inl e)
    | Sum.inl (Sum.inr k) => Sum.inr (![0, 1] k)
    | Sum.inr (Sum.inl (Sum.inl e)) => Sum.inl (Sum.inr (Sum.inl e))
    | Sum.inr (Sum.inl (Sum.inr k)) => Sum.inr (![2, 3] k)
    | Sum.inr (Sum.inr (some d)) => Sum.inl (Sum.inr (Sum.inr d))
    | Sum.inr (Sum.inr none) => Sum.inr 4
  invFun y := match y with
    | Sum.inl (Sum.inl e) => Sum.inl (Sum.inl e)
    | Sum.inl (Sum.inr (Sum.inl e)) => Sum.inr (Sum.inl (Sum.inl e))
    | Sum.inl (Sum.inr (Sum.inr d)) => Sum.inr (Sum.inr (some d))
    | Sum.inr j => ![Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inr (Sum.inl (Sum.inr 0)),
        Sum.inr (Sum.inl (Sum.inr 1)), Sum.inr (Sum.inr none)] j
  left_inv x := by
    rcases x with (e | k) | (e | k) | (_ | d)
    · rfl
    · rcases fin2_cases k with rfl | rfl <;> rfl
    · rfl
    · rcases fin2_cases k with rfl | rfl <;> rfl
    · rfl
    · rfl
  right_inv y := by
    rcases y with (e | e | d) | j
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl

/-- `B(Y) ≅ H₁`. -/
def relabelH1 : Relabel (graphB (graphY G att) (attY att)) (akH1 (graphK G att) (termK att)) :=
  Relabel.ofLeftInverse (tauH1 (D := D))
    (Sum.elim (Sum.elim (fun v ↦ Sum.inl (Sum.inl v)) (fun _ ↦ Sum.inr 0))
      (Sum.elim (fun v ↦ Sum.inl (Sum.inr v)) (fun _ ↦ Sum.inr 1)))
    (Sum.elim (Sum.elim (fun v ↦ Sum.inl (Sum.inl v)) (fun v ↦ Sum.inr (Sum.inl v)))
      (fun j ↦ if j = 0 then Sum.inl (Sum.inr ()) else Sum.inr (Sum.inr ())))
    (fun x i ↦ by
      rcases (graphB (graphY G att) (attY att)).endAt x i with (v | _) | (v | _) <;> simp)
    (fun x i ↦ by
      rcases x with (e | k) | (e | k) | (_ | d)
      · simp [tauH1]
      · rcases fin2_cases k with rfl | rfl <;> fin_cases i <;> simp [tauH1, rH1, termK]
      · simp [tauH1]
      · rcases fin2_cases k with rfl | rfl <;> fin_cases i <;> simp [tauH1, rH1, termK]
      · fin_cases i <;> simp [tauH1, rH1]
      · fin_cases i <;> simp [tauH1])

/-- Edges of `B(P)` and `H₂`. -/
def tauH2 : E ⊕ (E ⊕ (D ⊕ Fin 2)) ≃ (E ⊕ (E ⊕ D)) ⊕ Fin 2 where
  toFun x := match x with
    | Sum.inl e => Sum.inl (Sum.inl e)
    | Sum.inr (Sum.inl e) => Sum.inl (Sum.inr (Sum.inl e))
    | Sum.inr (Sum.inr (Sum.inl d)) => Sum.inl (Sum.inr (Sum.inr d))
    | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr k
  invFun y := match y with
    | Sum.inl (Sum.inl e) => Sum.inl e
    | Sum.inl (Sum.inr (Sum.inl e)) => Sum.inr (Sum.inl e)
    | Sum.inl (Sum.inr (Sum.inr d)) => Sum.inr (Sum.inr (Sum.inl d))
    | Sum.inr k => Sum.inr (Sum.inr (Sum.inr k))
  left_inv x := by rcases x with e | e | d | k <;> rfl
  right_inv y := by rcases y with (e | e | d) | k <;> rfl

/-- `B(P) ≅ H₂`. -/
def relabelH2 : Relabel (graphB G att) (akH2 (graphK G att) (termK att)) :=
  Relabel.ofLeftInverse (tauH2 (D := D)) Sum.inl (Sum.elim id (fun e ↦ e.elim))
    (fun _ _ ↦ rfl)
    (fun x i ↦ by
      rcases x with e | e | d | k
      · simp [tauH2]
      · simp [tauH2]
      · fin_cases i <;> simp [tauH2]
      · rcases fin2_cases k with rfl | rfl <;> fin_cases i <;> simp [tauH2, rH2, termK])

/-- Edges of `B(Z)` and `H₃`. -/
def tauH3 : (E ⊕ Unit) ⊕ ((E ⊕ Unit) ⊕ D) ≃ (E ⊕ (E ⊕ D)) ⊕ Fin 2 where
  toFun x := match x with
    | Sum.inl (Sum.inl e) => Sum.inl (Sum.inl e)
    | Sum.inl (Sum.inr _) => Sum.inr 0
    | Sum.inr (Sum.inl (Sum.inl e)) => Sum.inl (Sum.inr (Sum.inl e))
    | Sum.inr (Sum.inl (Sum.inr _)) => Sum.inr 1
    | Sum.inr (Sum.inr d) => Sum.inl (Sum.inr (Sum.inr d))
  invFun y := match y with
    | Sum.inl (Sum.inl e) => Sum.inl (Sum.inl e)
    | Sum.inl (Sum.inr (Sum.inl e)) => Sum.inr (Sum.inl (Sum.inl e))
    | Sum.inl (Sum.inr (Sum.inr d)) => Sum.inr (Sum.inr d)
    | Sum.inr k => ![Sum.inl (Sum.inr ()), Sum.inr (Sum.inl (Sum.inr ()))] k
  left_inv x := by rcases x with (e | _) | (e | _) | d <;> rfl
  right_inv y := by
    rcases y with (e | e | d) | k
    · rfl
    · rfl
    · rfl
    · rcases fin2_cases k with rfl | rfl <;> rfl

/-- `B(Z) ≅ H₃`. -/
def relabelH3 : Relabel (graphB (graphZ G att) (attZ att)) (akH3 (graphK G att) (termK att)) :=
  Relabel.ofLeftInverse (tauH3 (D := D))
    (Sum.elim (Sum.elim (fun v ↦ Sum.inl (Sum.inl v)) (fun e ↦ e.elim))
      (Sum.elim (fun v ↦ Sum.inl (Sum.inr v)) (fun e ↦ e.elim)))
    (Sum.elim (Sum.elim (fun v ↦ Sum.inl (Sum.inl v)) (fun v ↦ Sum.inr (Sum.inl v)))
      (fun e ↦ e.elim))
    (fun x i ↦ by
      rcases (graphB (graphZ G att) (attZ att)).endAt x i with (v | e) | (v | e)
      · rfl
      · exact e.elim
      · rfl
      · exact e.elim)
    (fun x i ↦ by
      rcases x with (e | _) | (e | _) | d
      · simp [tauH3]
      · fin_cases i <;> simp [tauH3, rH3, termK]
      · simp [tauH3]
      · fin_cases i <;> simp [tauH3, rH3, termK]
      · fin_cases i <;> simp [tauH3])

end BY

end GraphPuzzles.FlowPolynomial
