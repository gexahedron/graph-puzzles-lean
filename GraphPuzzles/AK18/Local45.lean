module

public import GraphPuzzles.AK18.Basic

@[expose] public section

/-!
# Identity (4.5) of Agol–Krushkal at `Q = 0`

For every graph `K` with four terminals `p`,
`F(K ∪ P)(0) + F(K ∪ X)(0) + F(K ∪ Q)(0) + F(K ∪ U)(0) = 0`
(AK18 (4.5): `[crossing]₀ = −[)(]₀ − [X]₀ − [⌣⌢]₀`, valid for all, not necessarily planar,
graphs).  AK18 check it by pairing with the basis of the flow category `F_{0,4}`; equivalently we
reduce the outer graph `K` by deletion–contraction (the gluing calculus of
`FlowPolynomial/Glue.lean`) to an edgeless `K`, where the four values are computed by the
verified evaluator (`T = (Q-1)Q²`, `2Q(Q-1)` or `0`, all vanishing at `Q = 0`).
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial

universe uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} [Fintype V] [DecidableEq V]

/-- The sum of the four configured flow polynomials. -/
noncomputable def capSum {E : Type uE} [Fintype E] [DecidableEq E] (K : LoopMultigraph V E)
    (p : Fin 4 → V) : Polynomial ℤ :=
  flowPoly (glue K p (cap1 .P)) + flowPoly (glue K p (cap1 .X)) +
    flowPoly (glue K p (cap1 .Q)) + flowPoly (glue K p (cap1 .U))

/-! ### The edgeless case -/

/-- The edge list of `cap1 t` glued to an edgeless graph with terminal pattern `r`: vertices
`0..3` are terminals, `4..6` gadget vertices. -/
def capList (t : Cfg) (r : Fin 4 → Fin 4) : List (ℕ × ℕ) :=
  [((r 0 : ℕ), 4 + (t.slot 0 : ℕ)), ((r 1 : ℕ), 4 + (t.slot 1 : ℕ)),
    ((r 2 : ℕ), 4 + (t.slot 2 : ℕ)), ((r 3 : ℕ), 4 + (t.slot 3 : ℕ)),
    (4 + (t.ecEnd 0 : ℕ), 4 + (t.ecEnd 1 : ℕ))]

theorem capList_valid (t : Cfg) (r : Fin 4 → Fin 4) : Valid 7 (capList t r) := by
  intro x hx
  simp only [capList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega⟩

/-- The finite check behind (4.5): for every terminal pattern the four values at `0` sum to 0. -/
theorem capList_sum_zero : ∀ r : Fin 4 → Fin 4,
    fpEvalF 0 5 (capList .P r) + fpEvalF 0 5 (capList .X r) + fpEvalF 0 5 (capList .Q r) +
      fpEvalF 0 5 (capList .U r) = 0 := by
  decide +kernel

/-- An index of a terminal at `v`, if any. -/
noncomputable def termIdx (p : Fin 4 → V) (v : V) : Fin 4 :=
  if h : ∃ j, p j = v then h.choose else 0

theorem p_termIdx (p : Fin 4 → V) (k : Fin 4) : p (termIdx p (p k)) = p k := by
  have h : ∃ j, p j = p k := ⟨k, rfl⟩
  simp only [termIdx, h, dite_true]
  exact h.choose_spec

/-- The vertex map onto the edge-list graph. -/
noncomputable def capVert (p : Fin 4 → V) : V ⊕ Fin 3 → Fin 7
  | Sum.inl v => ⟨termIdx p v, by omega⟩
  | Sum.inr w => ⟨4 + w, by omega⟩

/-- Its left inverse on the ends. -/
def capBack (p : Fin 4 → V) (k : Fin 7) : V ⊕ Fin 3 :=
  if h : (k : ℕ) < 4 then Sum.inl (p ⟨k, h⟩) else Sum.inr ⟨k - 4, by omega⟩

/-- The edges of the glued graph with edgeless `K`. -/
def capEdgeEquiv (E : Type uE) [IsEmpty E] : E ⊕ (Fin 4 ⊕ Unit) ≃ Fin 5 :=
  (Equiv.emptySum E _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit.{1, 1} (Fin 1)).symm).trans finSumFinEquiv)

theorem flowPoly_glue_empty {E : Type uE} [Fintype E] [DecidableEq E] [IsEmpty E]
    (K : LoopMultigraph V E) (p : Fin 4 → V) (t : Cfg) :
    (flowPoly (glue K p (cap1 t))).eval 0 =
      fpEvalF 0 5 (capList t (fun k ↦ termIdx p (p k))) := by
  refine Eq.trans ?_ (eval_flowPoly_listGraph' 0 (capList_valid t _))
  congr 1
  refine flowPoly_eq_of_relabel (Relabel.ofLeftInverse
    ((capEdgeEquiv E).trans (finCongr rfl)) (capVert p) (capBack p)
    (fun e i ↦ ?_) (fun e i ↦ ?_))
  · rcases e with e | k | u
    · exact isEmptyElim e
    · fin_cases i
      · simp [cap1, place, capVert, capBack, p_termIdx]
      · simp [cap1, place, capVert, capBack]
    · simp [cap1, place, capVert, capBack]
  · rcases e with e | k | u
    · exact isEmptyElim e
    · apply Fin.ext
      rw [listGraph_endAt_val]
      fin_cases k <;> fin_cases i <;> rfl
    · apply Fin.ext
      rw [listGraph_endAt_val]
      fin_cases i <;> rfl

theorem capSum_eval_zero_of_isEmpty {E : Type uE} [Fintype E] [DecidableEq E] [IsEmpty E]
    (K : LoopMultigraph V E) (p : Fin 4 → V) : (capSum K p).eval 0 = 0 := by
  simp only [capSum, eval_add, flowPoly_glue_empty]
  exact capList_sum_zero _

/-! ### Deletion–contraction on the outer graph -/

theorem capSum_loop {E : Type uE} [Fintype E] [DecidableEq E] (K : LoopMultigraph V E)
    (p : Fin 4 → V) (e : E) (he : K.endAt e 0 = K.endAt e 1) :
    capSum K p = (X - 1) * capSum (deleteEdge K e) p := by
  simp only [capSum, flowPoly_glue_loop K p _ e he]
  ring

theorem capSum_dc {E : Type uE} [Fintype E] [DecidableEq E] (K : LoopMultigraph V E)
    (p : Fin 4 → V) (e : E) (he : K.endAt e 0 ≠ K.endAt e 1) :
    capSum K p = capSum (contractEdge K e) (fun d ↦ contractVertex K e (p d)) -
      capSum (deleteEdge K e) p := by
  simp only [capSum, flowPoly_glue_delete_contract K p _ e he]
  ring

theorem capSum_eval_zero_aux (n : ℕ) :
    ∀ {E : Type uE} [Fintype E] [DecidableEq E] (K : LoopMultigraph V E) (p : Fin 4 → V),
      Fintype.card E = n → (capSum K p).eval 0 = 0 := by
  induction n with
  | zero =>
    intro E _ _ K p hE
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
    exact capSum_eval_zero_of_isEmpty K p
  | succ n ih =>
    intro E _ _ K p hE
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {x // x ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hE]; rfl
    by_cases hloop : K.endAt e 0 = K.endAt e 1
    · rw [capSum_loop K p e hloop, eval_mul, ih _ p hcard, mul_zero]
    · rw [capSum_dc K p e hloop, eval_sub, ih _ _ hcard, ih _ p hcard, sub_zero]

/-- **AK18 (4.5)** at `Q = 0`, glue form: the four configurations of one crossing sum to zero. -/
theorem capSum_eval_zero {E : Type uE} [Fintype E] [DecidableEq E] (K : LoopMultigraph V E)
    (p : Fin 4 → V) : (capSum K p).eval 0 = 0 :=
  capSum_eval_zero_aux _ K p rfl

end GraphPuzzles.AK18
