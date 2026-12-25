module

public import GraphPuzzles.FlowPolynomial.Multipole

@[expose] public section

/-!
# The multipoles `P'`, `Y`, `Z` and the flow identities for `A(·)`

For a multipole with dangling edges `D ⊕ Fin 2` (the two distinguished dangling edges `i, j` are
`inr 0, inr 1`):
* `Y` (`graphY`, `attY`) attaches `i, j` to a new vertex `inr ()`, which carries the new dangling
  edge `none`;
* `Z` (`graphZ`, `attZ`) joins `i` and `j`.

For a multipole with dangling edges `D ⊕ Unit`, `P'` (`graphPp`, `attPp`) attaches the dangling
edge `inr ()` to a new vertex `inr ()` carrying two new dangling edges `inr 0, inr 1`.

Here: `F_{A(Y)} = F_{A(P)} - F_{A(Z)}` (deletion–contraction at the edge from the new vertex to
the hub, then suppression of the new vertex) and `F_{A(P')} = (q - 2) F_{A(P)}` (the digon rule
(eq:digon) at the new vertex).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE uD

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} {D : Type uD}
variable [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]

/-! ### Definitions -/

/-- The local piece of `Y`: the edges from `att i`, `att j` to the new vertex. -/
def rY : Fin 2 → Fin 2 → Fin 2 ⊕ Unit := fun k ↦ ![Sum.inl k, Sum.inr ()]

/-- The internal graph of `Y`. -/
abbrev graphY (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) :
    LoopMultigraph (V ⊕ Unit) (E ⊕ Fin 2) :=
  glue G (fun k ↦ att (Sum.inr k)) rY

/-- The dangling edges of `Y`. -/
def attY (att : D ⊕ Fin 2 → V) : Option D → V ⊕ Unit
  | some d => Sum.inl (att (Sum.inl d))
  | none => Sum.inr ()

/-- The local piece of `Z`: the edge joining `att i` and `att j`. -/
def rZ : Unit → Fin 2 → Fin 2 ⊕ Empty := fun _ ↦ ![Sum.inl 0, Sum.inl 1]

/-- The internal graph of `Z`. -/
abbrev graphZ (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) :
    LoopMultigraph (V ⊕ Empty) (E ⊕ Unit) :=
  glue G (fun k ↦ att (Sum.inr k)) rZ

/-- The dangling edges of `Z`. -/
def attZ (att : D ⊕ Fin 2 → V) : D → V ⊕ Empty := fun d ↦ Sum.inl (att (Sum.inl d))

/-- The local piece of `P'`: the edge from `att (inr ())` to the new vertex. -/
def rPp : Unit → Fin 2 → Unit ⊕ Unit := fun _ ↦ ![Sum.inl (), Sum.inr ()]

/-- The internal graph of `P'`. -/
abbrev graphPp (G : LoopMultigraph V E) (att : D ⊕ Unit → V) :
    LoopMultigraph (V ⊕ Unit) (E ⊕ Unit) :=
  glue G (fun u ↦ att (Sum.inr u)) rPp

/-- The dangling edges of `P'`. -/
def attPp (att : D ⊕ Unit → V) : D ⊕ Fin 2 → V ⊕ Unit :=
  Sum.elim (fun d ↦ Sum.inl (att (Sum.inl d))) (fun _ ↦ Sum.inr ())

@[simp] theorem rY_zero (k : Fin 2) : rY k 0 = Sum.inl k := rfl
@[simp] theorem rY_one (k : Fin 2) : rY k 1 = Sum.inr () := rfl
@[simp] theorem rZ_zero (u : Unit) : rZ u 0 = Sum.inl 0 := rfl
@[simp] theorem rZ_one (u : Unit) : rZ u 1 = Sum.inl 1 := rfl
@[simp] theorem rPp_zero (u : Unit) : rPp u 0 = Sum.inl () := rfl
@[simp] theorem rPp_one (u : Unit) : rPp u 1 = Sum.inr () := rfl
@[simp] theorem attY_some (att : D ⊕ Fin 2 → V) (d : D) :
    attY att (some d) = Sum.inl (att (Sum.inl d)) := rfl
@[simp] theorem attY_none (att : D ⊕ Fin 2 → V) : attY att none = Sum.inr () := rfl
@[simp] theorem attZ_apply (att : D ⊕ Fin 2 → V) (d : D) :
    attZ att d = Sum.inl (att (Sum.inl d)) := rfl
@[simp] theorem attPp_inl (att : D ⊕ Unit → V) (d : D) :
    attPp att (Sum.inl d) = Sum.inl (att (Sum.inl d)) := rfl
@[simp] theorem attPp_inr (att : D ⊕ Unit → V) (k : Fin 2) :
    attPp att (Sum.inr k) = Sum.inr () := rfl

theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

/-! ### `F_{A(Y)} = F_{A(P)} - F_{A(Z)}` -/

section AY

variable (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V)

/-- `A(Y)`. -/
abbrev graphAY := graphA (graphY G att) (attY att)

/-- The edge from the new vertex of `Y` to the hub. -/
def gY : (E ⊕ Fin 2) ⊕ Option D := Sum.inr none

theorem contractVertex_gY (y : (V ⊕ Unit) ⊕ Unit) :
    contractVertex (graphAY G att) gY y = if y = Sum.inl (Sum.inr ()) then Sum.inr () else y :=
  rfl

/-- Edges of `A(Y)/g`. -/
def tauAY1 : {x : (E ⊕ Fin 2) ⊕ Option D // x ≠ gY} ≃ E ⊕ (D ⊕ Fin 2) where
  toFun x := match x with
    | ⟨Sum.inl (Sum.inl e), _⟩ => Sum.inl e
    | ⟨Sum.inl (Sum.inr k), _⟩ => Sum.inr (Sum.inr k)
    | ⟨Sum.inr (some d), _⟩ => Sum.inr (Sum.inl d)
    | ⟨Sum.inr none, h⟩ => absurd rfl h
  invFun y := match y with
    | Sum.inl e => ⟨Sum.inl (Sum.inl e), by simp [gY]⟩
    | Sum.inr (Sum.inr k) => ⟨Sum.inl (Sum.inr k), by simp [gY]⟩
    | Sum.inr (Sum.inl d) => ⟨Sum.inr (some d), by simp [gY]⟩
  left_inv x := by
    rcases x with ⟨(e | k) | (_ | d), h⟩
    · rfl
    · rfl
    · exact absurd rfl h
    · rfl
  right_inv y := by rcases y with e | d | k <;> rfl

/-- `A(Y)/g ≅ A(P)`. -/
def relabelAY1 : Relabel (contractEdge (graphAY G att) gY) (graphA G att) :=
  Relabel.ofLeftInverse (tauAY1 (D := D))
    (Sum.elim (Sum.elim Sum.inl (fun _ ↦ Sum.inr ())) (fun _ ↦ Sum.inr ()))
    (Sum.elim (fun v ↦ Sum.inl (Sum.inl v)) (fun _ ↦ Sum.inr ()))
    (fun x i ↦ by
      rw [contractEdge_endAt, contractVertex_gY]
      rcases (graphAY G att).endAt x.1 i with (v | _) | _ <;> simp)
    (fun x i ↦ by
      rcases x with ⟨(e | k) | (_ | d), h⟩
      · simp [tauAY1, contractEdge_endAt, contractVertex_gY]
      · fin_cases i <;> simp [tauAY1, contractEdge_endAt, contractVertex_gY]
      · exact absurd rfl h
      · fin_cases i <;> simp [tauAY1, contractEdge_endAt, contractVertex_gY])

/-- The edge from `att j` to the new vertex, an edge of `A(Y) - g`. -/
def cY : {x : (E ⊕ Fin 2) ⊕ Option D // x ≠ gY} := ⟨Sum.inl (Sum.inr 1), by simp [gY]⟩

theorem contractVertex_cY (y : (V ⊕ Unit) ⊕ Unit) :
    contractVertex (deleteEdge (graphAY G att) gY) cY y =
      if y = Sum.inl (Sum.inl (att (Sum.inr 1))) then Sum.inl (Sum.inr ()) else y :=
  rfl

/-- Edges of `(A(Y) - g)/c`. -/
def tauAY2 : {y : {x : (E ⊕ Fin 2) ⊕ Option D // x ≠ gY} // y ≠ cY} ≃ (E ⊕ Unit) ⊕ D where
  toFun x := match x with
    | ⟨⟨Sum.inl (Sum.inl e), _⟩, _⟩ => Sum.inl (Sum.inl e)
    | ⟨⟨Sum.inl (Sum.inr _), _⟩, _⟩ => Sum.inl (Sum.inr ())
    | ⟨⟨Sum.inr (some d), _⟩, _⟩ => Sum.inr d
    | ⟨⟨Sum.inr none, h⟩, _⟩ => absurd rfl h
  invFun y := match y with
    | Sum.inl (Sum.inl e) => ⟨⟨Sum.inl (Sum.inl e), by simp [gY]⟩, by simp [cY]⟩
    | Sum.inl (Sum.inr ()) => ⟨⟨Sum.inl (Sum.inr 0), by simp [gY]⟩, by simp [cY]⟩
    | Sum.inr d => ⟨⟨Sum.inr (some d), by simp [gY]⟩, by simp [cY]⟩
  left_inv x := by
    rcases x with ⟨⟨(e | k) | (_ | d), h⟩, h'⟩
    · rfl
    · rcases fin2_cases k with rfl | rfl
      · rfl
      · exact absurd rfl h'
    · exact absurd rfl h
    · rfl
  right_inv y := by rcases y with (e | _) | d <;> rfl

/-- `(A(Y) - g)/c ≅ A(Z)`. -/
def relabelAY2 :
    Relabel (contractEdge (deleteEdge (graphAY G att) gY) cY) (graphA (graphZ G att) (attZ att)) :=
  Relabel.ofLeftInverse (tauAY2 (D := D))
    (Sum.elim (Sum.elim (fun v ↦ Sum.inl (Sum.inl v)) (fun _ ↦ Sum.inl (Sum.inl (att (Sum.inr 1)))))
      (fun _ ↦ Sum.inr ()))
    (Sum.elim (Sum.elim (fun v ↦ if v = att (Sum.inr 1) then Sum.inl (Sum.inr ())
        else Sum.inl (Sum.inl v)) (fun e ↦ e.elim)) (fun _ ↦ Sum.inr ()))
    (fun x i ↦ by
      rw [contractEdge_endAt, contractVertex_cY]
      rcases (deleteEdge (graphAY G att) gY).endAt x.1 i with (v | _) | _
      · by_cases hv : v = att (Sum.inr 1) <;> simp [hv]
      · simp
      · simp)
    (fun x i ↦ by
      rcases x with ⟨⟨(e | k) | (_ | d), h⟩, h'⟩
      · simp only [tauAY2, contractEdge_endAt, contractVertex_cY, deleteEdge_endAt]
        by_cases hv : G.endAt e i = att (Sum.inr 1) <;> simp [hv]
      · rcases fin2_cases k with rfl | rfl
        · fin_cases i
          · simp only [tauAY2, contractEdge_endAt, contractVertex_cY, deleteEdge_endAt]
            by_cases hv : att (Sum.inr 0) = att (Sum.inr 1) <;> simp [hv]
          · simp [tauAY2, contractEdge_endAt, contractVertex_cY, deleteEdge_endAt]
        · exact absurd rfl h'
      · exact absurd rfl h
      · fin_cases i
        · simp only [tauAY2, contractEdge_endAt, contractVertex_cY, deleteEdge_endAt]
          by_cases hv : att (Sum.inl d) = att (Sum.inr 1) <;> simp [hv]
        · simp [tauAY2, contractEdge_endAt, contractVertex_cY, deleteEdge_endAt])

/-- After deleting `g` and `c`, the new vertex of `Y` lies on a single edge. -/
theorem not_bridgeless_AY_del : ¬ (deleteEdge (deleteEdge (graphAY G att) gY) cY).IsBridgeless := by
  refine not_bridgeless_of_unique_end _ (Sum.inl (Sum.inr ()))
    ⟨⟨Sum.inl (Sum.inr 0), by simp [gY]⟩,
      by intro h; simpa [cY] using congrArg Subtype.val h⟩ 1 rfl (by simp [deleteEdge_endAt]) ?_
  rintro ⟨⟨(e | k) | (_ | d), h⟩, h'⟩ i hi
  · simp [deleteEdge_endAt] at hi
  · rcases fin2_cases k with rfl | rfl
    · rfl
    · exact absurd rfl h'
  · exact absurd rfl h
  · fin_cases i <;> simp [deleteEdge_endAt] at hi

/-- **Lemma recurrence (ii)**, the `A`-side: `F_{A(Y)} = F_{A(P)} - F_{A(Z)}`. -/
theorem flowPoly_graphAY :
    flowPoly (graphAY G att) =
      flowPoly (graphA G att) - flowPoly (graphA (graphZ G att) (attZ att)) := by
  rw [flowPoly_delete_contract (graphAY G att) gY (by simp [gY]),
    flowPoly_eq_of_relabel (relabelAY1 G att),
    flowPoly_delete_contract (deleteEdge (graphAY G att) gY) cY (by simp [cY, deleteEdge_endAt]),
    flowPoly_eq_of_relabel (relabelAY2 G att),
    flowPoly_eq_zero_of_not_bridgeless (not_bridgeless_AY_del G att), sub_zero]

end AY

/-! ### `F_{A(P')} = (q - 2) F_{A(P)}` -/

section APp

variable (G : LoopMultigraph V E) (att : D ⊕ Unit → V)

/-- `A(P')`. -/
abbrev graphAPp := graphA (graphPp G att) (attPp att)

/-- The two new dangling edges of `P'`, edges of `A(P')`. -/
def g1Pp : (E ⊕ Unit) ⊕ (D ⊕ Fin 2) := Sum.inr (Sum.inr 0)

/-- The second new dangling edge, an edge of `A(P') / g₁` and of `A(P') - g₁`. -/
def g2Pp : {x : (E ⊕ Unit) ⊕ (D ⊕ Fin 2) // x ≠ g1Pp} := ⟨Sum.inr (Sum.inr 1), by simp [g1Pp]⟩

theorem contractVertex_g1Pp (y : (V ⊕ Unit) ⊕ Unit) :
    contractVertex (graphAPp G att) g1Pp y = if y = Sum.inl (Sum.inr ()) then Sum.inr () else y :=
  rfl

/-- Edges of `A(P')/g₁ - g₂`. -/
def tauAPp : {y : {x : (E ⊕ Unit) ⊕ (D ⊕ Fin 2) // x ≠ g1Pp} // y ≠ g2Pp} ≃ E ⊕ (D ⊕ Unit) where
  toFun x := match x with
    | ⟨⟨Sum.inl (Sum.inl e), _⟩, _⟩ => Sum.inl e
    | ⟨⟨Sum.inl (Sum.inr _), _⟩, _⟩ => Sum.inr (Sum.inr ())
    | ⟨⟨Sum.inr (Sum.inl d), _⟩, _⟩ => Sum.inr (Sum.inl d)
    | ⟨⟨Sum.inr (Sum.inr _), _⟩, _⟩ => Sum.inr (Sum.inr ())
  invFun y := match y with
    | Sum.inl e => ⟨⟨Sum.inl (Sum.inl e), by simp [g1Pp]⟩, by simp [g2Pp]⟩
    | Sum.inr (Sum.inr ()) => ⟨⟨Sum.inl (Sum.inr ()), by simp [g1Pp]⟩, by simp [g2Pp]⟩
    | Sum.inr (Sum.inl d) => ⟨⟨Sum.inr (Sum.inl d), by simp [g1Pp]⟩, by simp [g2Pp]⟩
  left_inv x := by
    rcases x with ⟨⟨(e | _) | (d | k), h⟩, h'⟩
    · rfl
    · rfl
    · rfl
    · rcases fin2_cases k with rfl | rfl
      · exact absurd rfl h
      · exact absurd rfl h'
  right_inv y := by rcases y with e | d | _ <;> rfl

/-- `A(P')/g₁ - g₂ ≅ A(P)`. -/
def relabelAPp :
    Relabel (deleteEdge (contractEdge (graphAPp G att) g1Pp) g2Pp) (graphA G att) :=
  Relabel.ofLeftInverse (tauAPp (D := D))
    (Sum.elim (Sum.elim Sum.inl (fun _ ↦ Sum.inr ())) (fun _ ↦ Sum.inr ()))
    (Sum.elim (fun v ↦ Sum.inl (Sum.inl v)) (fun _ ↦ Sum.inr ()))
    (fun x i ↦ by
      rw [deleteEdge_endAt, contractEdge_endAt, contractVertex_g1Pp]
      rcases (graphAPp G att).endAt x.1.1 i with (v | _) | _ <;> simp)
    (fun x i ↦ by
      rcases x with ⟨⟨(e | _) | (d | k), h⟩, h'⟩
      · simp [tauAPp, deleteEdge_endAt, contractEdge_endAt, contractVertex_g1Pp]
      · fin_cases i <;> simp [tauAPp, deleteEdge_endAt, contractEdge_endAt, contractVertex_g1Pp]
      · fin_cases i <;> simp [tauAPp, deleteEdge_endAt, contractEdge_endAt, contractVertex_g1Pp]
      · rcases fin2_cases k with rfl | rfl
        · exact absurd rfl h
        · exact absurd rfl h')

/-- Contracting `g₂` in `A(P') - g₁` gives the same multigraph as deleting `g₂` in `A(P')/g₁`. -/
def relabelAPp' : Relabel (contractEdge (deleteEdge (graphAPp G att) g1Pp) g2Pp)
    (deleteEdge (contractEdge (graphAPp G att) g1Pp) g2Pp) :=
  Relabel.ofEdgeEquiv (Equiv.refl _) fun _ _ ↦ rfl

theorem not_bridgeless_APp_del :
    ¬ (deleteEdge (deleteEdge (graphAPp G att) g1Pp) g2Pp).IsBridgeless := by
  refine not_bridgeless_of_unique_end _ (Sum.inl (Sum.inr ()))
    ⟨⟨Sum.inl (Sum.inr ()), by simp [g1Pp]⟩,
      by intro h; simpa [g2Pp] using congrArg Subtype.val h⟩ 1 rfl
    (by simp [deleteEdge_endAt]) ?_
  rintro ⟨⟨(e | _) | (d | k), h⟩, h'⟩ i hi
  · simp [deleteEdge_endAt] at hi
  · rfl
  · fin_cases i <;> simp [deleteEdge_endAt] at hi
  · rcases fin2_cases k with rfl | rfl
    · exact absurd rfl h
    · exact absurd rfl h'

/-- **Lemma recurrence (i)**, the `A`-side (the digon rule (eq:digon)):
`F_{A(P')} = (q - 2) F_{A(P)}`. -/
theorem flowPoly_graphAPp :
    flowPoly (graphAPp G att) = (Polynomial.X - 2) * flowPoly (graphA G att) := by
  rw [flowPoly_delete_contract (graphAPp G att) g1Pp (by simp [g1Pp]),
    flowPoly_loop (contractEdge (graphAPp G att) g1Pp) g2Pp rfl,
    flowPoly_eq_of_relabel (relabelAPp G att),
    flowPoly_delete_contract (deleteEdge (graphAPp G att) g1Pp) g2Pp
      (by simp [g2Pp, deleteEdge_endAt]),
    flowPoly_eq_of_relabel (relabelAPp' G att), flowPoly_eq_of_relabel (relabelAPp G att),
    flowPoly_eq_zero_of_not_bridgeless (not_bridgeless_APp_del G att)]
  ring

end APp

end GraphPuzzles.FlowPolynomial
