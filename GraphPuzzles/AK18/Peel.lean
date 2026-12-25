module

public import GraphPuzzles.AK18.Diagram

@[expose] public section

/-!
# One crossing as a local piece

The configured graph `cfg K port (update κ c t)` is the graph `R` of the other crossings (a
diagram on `{c' // c' ≠ c}`) with the single local piece `cap1 t` glued at the four terminals of
`c`.  Hence the identity (4.5) of `Local45.lean` holds at every crossing of every diagram:
`Σ_{t ∈ {P, X, Q, U}} F(cfg (update κ c t))(0) = 0`.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial Function

set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V] [DecidableEq E]
  [DecidableEq C]

variable (K : LoopMultigraph V E) (port : C × Fin 4 → V) (κ : C → Cfg) (c : C)

/-- The other crossings. -/
abbrev Oth (c : C) := {c' : C // c' ≠ c}

/-- The diagram of the other crossings. -/
def restGraph : LoopMultigraph (V ⊕ (Oth c × Fin 3)) (E ⊕ ((Oth c × Fin 4) ⊕ Oth c)) :=
  cfg K (fun ck : Oth c × Fin 4 ↦ port (ck.1.1, ck.2)) (fun c' ↦ κ c'.1)

/-- Its four terminals at `c`. -/
def restPort : Fin 4 → V ⊕ (Oth c × Fin 3) := fun k ↦ Sum.inl (port (c, k))

/-- Splitting off the edges of `c`. -/
def peelEdge : E ⊕ ((C × Fin 4) ⊕ C) ≃ (E ⊕ ((Oth c × Fin 4) ⊕ Oth c)) ⊕ (Fin 4 ⊕ Unit) where
  toFun x := match x with
    | Sum.inl e => Sum.inl (Sum.inl e)
    | Sum.inr (Sum.inl (c', k)) =>
      if h : c' = c then Sum.inr (Sum.inl k) else Sum.inl (Sum.inr (Sum.inl (⟨c', h⟩, k)))
    | Sum.inr (Sum.inr c') =>
      if h : c' = c then Sum.inr (Sum.inr ()) else Sum.inl (Sum.inr (Sum.inr ⟨c', h⟩))
  invFun y := match y with
    | Sum.inl (Sum.inl e) => Sum.inl e
    | Sum.inl (Sum.inr (Sum.inl (c', k))) => Sum.inr (Sum.inl (c'.1, k))
    | Sum.inl (Sum.inr (Sum.inr c')) => Sum.inr (Sum.inr c'.1)
    | Sum.inr (Sum.inl k) => Sum.inr (Sum.inl (c, k))
    | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr c)
  left_inv x := by
    rcases x with e | ⟨c', k⟩ | c'
    · rfl
    · by_cases h : c' = c
      · subst h; simp
      · simp [h]
    · by_cases h : c' = c
      · subst h; simp
      · simp [h]
  right_inv y := by
    rcases y with (e | ⟨⟨c', hc'⟩, k⟩ | ⟨c', hc'⟩) | k | u
    · rfl
    · simp [hc']
    · simp [hc']
    · simp
    · simp

/-- Splitting off the gadget vertices of `c`. -/
def peelVert : V ⊕ (C × Fin 3) → (V ⊕ (Oth c × Fin 3)) ⊕ Fin 3
  | Sum.inl v => Sum.inl (Sum.inl v)
  | Sum.inr (c', j) => if h : c' = c then Sum.inr j else Sum.inl (Sum.inr (⟨c', h⟩, j))

/-- Its inverse. -/
def peelBack : (V ⊕ (Oth c × Fin 3)) ⊕ Fin 3 → V ⊕ (C × Fin 3)
  | Sum.inl (Sum.inl v) => Sum.inl v
  | Sum.inl (Sum.inr (c', j)) => Sum.inr (c'.1, j)
  | Sum.inr j => Sum.inr (c, j)

theorem peelBack_peelVert (w : V ⊕ (C × Fin 3)) : peelBack c (peelVert c w) = w := by
  rcases w with v | ⟨c', j⟩
  · rfl
  · by_cases h : c' = c
    · subst h; simp [peelVert, peelBack]
    · simp [peelVert, peelBack, h]

/-- `cfg (update κ c t)` is the rest with the local piece `cap1 t` glued at `c`. -/
def peelRelabel (t : Cfg) :
    Relabel (cfg K port (update κ c t)) (glue (restGraph K port κ c) (restPort port c) (cap1 t)) :=
  Relabel.ofLeftInverse (peelEdge c) (peelVert c) (peelBack c)
    (fun _ _ ↦ peelBack_peelVert c _) (fun x i ↦ by
      rcases x with e | ⟨c', k⟩ | c'
      · rfl
      · by_cases h : c' = c
        · subst h
          fin_cases i <;> simp [peelEdge, peelVert, cap1, place, restPort]
        · fin_cases i <;> simp [peelEdge, peelVert, restGraph, h]
      · by_cases h : c' = c
        · subst h
          simp [peelEdge, peelVert, cap1, place]
        · simp [peelEdge, peelVert, restGraph, h])

theorem flowPoly_peel (t : Cfg) :
    flowPoly (cfg K port (update κ c t)) =
      flowPoly (glue (restGraph K port κ c) (restPort port c) (cap1 t)) :=
  flowPoly_eq_of_relabel (peelRelabel K port κ c t)

/-- **AK18 (4.5)** at `Q = 0` at a crossing of a diagram. -/
theorem sum_four_eval_zero :
    (flowPoly (cfg K port (update κ c .P))).eval 0 + (flowPoly (cfg K port (update κ c .X))).eval 0 +
      (flowPoly (cfg K port (update κ c .Q))).eval 0 +
        (flowPoly (cfg K port (update κ c .U))).eval 0 = 0 := by
  have h := capSum_eval_zero (restGraph K port κ c) (restPort port c)
  simp only [capSum, eval_add] at h
  rw [flowPoly_peel, flowPoly_peel, flowPoly_peel, flowPoly_peel]
  exact h

end GraphPuzzles.AK18
