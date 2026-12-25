module

public import GraphPuzzles.FlowPolynomial.Poly
public import GraphPuzzles.Matching.Bipartite.Konig

@[expose] public section

/-!
# Lemma small: the values at `1, 2, 3, 4`

For a cubic multigraph without a proper `3`-edge-colouring, the flow polynomial vanishes at
`q = 1, 2, 3, 4`, and so it is divisible by `(q-1)(q-2)(q-3)(q-4)`.

* `q = 1`: the trivial group has no non-zero element.
* `q = 2`: the degrees are odd.
* `q = 3` (Diestel, Proposition 6.4.2): a nowhere-zero `ℤ₃`-flow on a cubic graph makes it
  bipartite, and bipartite cubic multigraphs are `3`-edge-colourable (König, Satz B; the project
  theorem `exists_properOff_of_bipartite`).
* `q = 4` (Diestel, Proposition 6.4.5(ii)): a nowhere-zero `F₂²`-flow is a proper
  `3`-edge-colouring with the colours `F₂² ∖ {0}`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial
open scoped BigOperators

universe u uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The signed value of a flow at a half-edge: positive at the end `1`. -/
def hval {A : Type u} [AddCommGroup A] (f : E → A) (h : E × Fin 2) : A :=
  if h.2 = 1 then f h.1 else -f h.1

/-- The net inflow is the sum of the signed values at the half-edges at the vertex. -/
theorem inflow_eq_sum_halfEdges (G : LoopMultigraph V E) {A : Type u} [AddCommGroup A]
    (f : E → A) (v : V) :
    inflow G f v = ∑ h : G.halfEdgesAt v, hval f h.1 := by
  change inflow G f v = ∑ h : {h : E × Fin 2 // G.vertex h = v}, hval f h.1
  rw [← Finset.sum_subtype (Finset.univ.filter fun h : E × Fin 2 ↦ G.vertex h = v) (by simp)
    (hval f)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  unfold inflow
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [contrib, hval, vertex]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide), ite_true]
  split_ifs <;> abel

/-- An enumeration of the three half-edges at a cubic vertex. -/
noncomputable def halfEdgeEnum (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3) (v : V) :
    Fin 3 ≃ G.halfEdgesAt v :=
  (Fintype.equivFinOfCardEq (hc v)).symm

theorem inflow_cubic (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3) {A : Type u}
    [AddCommGroup A] (f : E → A) (v : V) :
    inflow G f v = hval f (halfEdgeEnum G hc v 0).1 + hval f (halfEdgeEnum G hc v 1).1 +
      hval f (halfEdgeEnum G hc v 2).1 := by
  rw [inflow_eq_sum_halfEdges, ← (halfEdgeEnum G hc v).sum_comp, Fin.sum_univ_three]

/-- A cubic multigraph has a vertex with a half-edge, hence an edge, as soon as it has a vertex. -/
theorem nonempty_edge_of_cubic (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3) (v : V) :
    Nonempty E :=
  ⟨(halfEdgeEnum G hc v 0).1.1⟩

/-- Without a proper colouring there is a vertex. -/
theorem nonempty_vertex_of_not_colourable (G : LoopMultigraph V E)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  have : IsEmpty E := ⟨fun e ↦ isEmptyElim (G.endAt e 0)⟩
  exact hnc ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun v ↦ isEmptyElim v⟩

theorem nzCount_zmod_one_eq_zero (G : LoopMultigraph V E) [Nonempty E] :
    nzCount (ZMod 1) G = 0 := by
  unfold nzCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨f, -, hnz⟩
  exact hnz (Classical.arbitrary E) (Subsingleton.elim _ _)

theorem nzCount_zmod_two_eq_zero (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    [Nonempty V] : nzCount (ZMod 2) G = 0 := by
  unfold nzCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨f, hf, hnz⟩
  have hone : ∀ e, f e = 1 := fun e ↦ by
    have := hnz e
    generalize f e = x at this ⊢
    revert x; decide
  have h := hf (Classical.arbitrary V)
  rw [inflow_cubic G hc] at h
  simp only [hval, hone] at h
  revert h
  split_ifs <;> decide

/-- Three non-zero elements of `ℤ₃` with sum zero are equal. -/
theorem zmod3_triple {a b c : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b + c = 0) : a = b ∧ b = c := by
  revert a b c; decide

theorem hval_ne_zero {A : Type u} [AddCommGroup A] {f : E → A} (hnz : ∀ e, f e ≠ 0)
    (h : E × Fin 2) : hval f h ≠ 0 := by
  unfold hval; split_ifs
  · exact hnz _
  · exact neg_ne_zero.mpr (hnz _)

/-- **Diestel, Proposition 6.4.2** (one direction): a cubic multigraph with a nowhere-zero
`ℤ₃`-flow is bipartite. -/
theorem isBipartite_of_nzFlow_zmod3 (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    {f : E → ZMod 3} (hf : IsNZFlow G f) : G.IsBipartite := by
  have hall : ∀ v (h h' : G.halfEdgesAt v), hval f h.1 = hval f h'.1 := by
    intro v h h'
    have hsum := hf.1 v
    rw [inflow_cubic G hc] at hsum
    obtain ⟨h01, h12⟩ := zmod3_triple (hval_ne_zero hf.2 _) (hval_ne_zero hf.2 _)
      (hval_ne_zero hf.2 _) hsum
    obtain ⟨i, rfl⟩ := (halfEdgeEnum G hc v).surjective h
    obtain ⟨j, rfl⟩ := (halfEdgeEnum G hc v).surjective h'
    fin_cases i <;> fin_cases j <;> simp_all
  let col : V → ZMod 3 := fun v ↦ hval f (halfEdgeEnum G hc v 0).1
  have hcol : ∀ e (i : Fin 2), col (G.endAt e i) = hval f (e, i) := by
    intro e i
    exact hall (G.endAt e i) (halfEdgeEnum G hc _ 0) ⟨(e, i), rfl⟩
  refine ⟨fun v ↦ decide (col v = 1), fun e ↦ ?_⟩
  show decide (col _ = 1) ≠ decide (col _ = 1)
  rw [hcol e 0, hcol e 1]
  have hne := hf.2 e
  simp only [hval, ite_eq_right (show (0 : Fin 2) ≠ 1 by decide), ite_true]
  generalize f e = x at hne ⊢
  revert x; decide

/-- Three non-zero colours with sum zero are distinct. -/
theorem color_triple {a b c : Color} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a + b + c = 0) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  revert a b c; decide

theorem color_neg (x : Color) : -x = x := by revert x; decide

theorem hval_color (f : E → Color) (h : E × Fin 2) : hval f h = f h.1 := by
  unfold hval; split_ifs
  · rfl
  · exact color_neg _

/-- **Diestel, Proposition 6.4.5(ii)** (one direction): a nowhere-zero `F₂²`-flow on a cubic
multigraph is a proper `3`-edge-colouring. -/
theorem properOff_of_nzFlow_color (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    {f : E → Color} (hf : IsNZFlow G f) : G.ProperOff ∅ f := by
  refine ⟨fun e _ ↦ hf.2 e, fun v _ h₁ h₂ _ _ heq ↦ ?_⟩
  have hsum := hf.1 v
  rw [inflow_cubic G hc] at hsum
  simp only [hval_color] at hsum
  obtain ⟨h01, h12, h02⟩ := color_triple (hf.2 _) (hf.2 _) (hf.2 _) hsum
  obtain ⟨i, rfl⟩ := (halfEdgeEnum G hc v).surjective h₁
  obtain ⟨j, rfl⟩ := (halfEdgeEnum G hc v).surjective h₂
  fin_cases i <;> fin_cases j <;> simp_all

/-- The card of the colour group. -/
theorem nat_card_color : Nat.card Color = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem nzCount_color_eq_zero (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : nzCount Color G = 0 := by
  unfold nzCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨f, hf⟩
  exact hnc ⟨f, properOff_of_nzFlow_color G hc hf⟩

theorem nzCount_zmod_three_eq_zero (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : nzCount (ZMod 3) G = 0 := by
  unfold nzCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨f, hf⟩
  exact hnc (exists_properOff_of_bipartite hc (isBipartite_of_nzFlow_zmod3 G hc hf))

/-- Divisibility by `(X-1)(X-2)(X-3)(X-4)` from the four roots. -/
theorem dvd_of_roots_1234 {P : Polynomial ℤ} (h1 : P.eval 1 = 0) (h2 : P.eval 2 = 0)
    (h3 : P.eval 3 = 0) (h4 : P.eval 4 = 0) :
    (X - 1) * (X - 2) * (X - 3) * (X - 4) ∣ P := by
  obtain ⟨P1, rfl⟩ : X - C 1 ∣ P := dvd_iff_isRoot.mpr h1
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h2 h3 h4
  have h2' : P1.eval 2 = 0 := by simpa using h2
  obtain ⟨P2, rfl⟩ : X - C 2 ∣ P1 := dvd_iff_isRoot.mpr h2'
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h3 h4
  have h3' : P2.eval 3 = 0 := by
    have : (3 - 1 : ℤ) * ((3 - 2) * P2.eval 3) = 0 := h3
    simpa using this
  obtain ⟨P3, rfl⟩ : X - C 3 ∣ P2 := dvd_iff_isRoot.mpr h3'
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h4
  have h4' : P3.eval 4 = 0 := by
    have : (4 - 1 : ℤ) * ((4 - 2) * ((4 - 3) * P3.eval 4)) = 0 := h4
    simpa using this
  obtain ⟨P4, rfl⟩ : X - C 4 ∣ P3 := dvd_iff_isRoot.mpr h4'
  refine ⟨P4, ?_⟩
  simp only [map_one, show (C 2 : Polynomial ℤ) = 2 from rfl, show (C 3 : Polynomial ℤ) = 3 from rfl,
    show (C 4 : Polynomial ℤ) = 4 from rfl]
  ring

/-- **Lemma small.** If `G` is a cubic multigraph with no proper `3`-edge-colouring, then
`F_G` is divisible by `(q-1)(q-2)(q-3)(q-4)`. -/
theorem small_dvd (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    (X - 1) * (X - 2) * (X - 3) * (X - 4) ∣ flowPoly G := by
  have := nonempty_vertex_of_not_colourable G hnc
  have := nonempty_edge_of_cubic G hc (Classical.arbitrary V)
  apply dvd_of_roots_1234
  · have := flowPoly_eval_nat G 1
    rw [nzCount_zmod_one_eq_zero] at this; simpa using this
  · have := flowPoly_eval_nat G 2
    rw [nzCount_zmod_two_eq_zero G hc] at this; simpa using this
  · have := flowPoly_eval_nat G 3
    rw [nzCount_zmod_three_eq_zero G hc hnc] at this; simpa using this
  · have := flowPoly_eval_card G Color
    rw [nzCount_color_eq_zero G hc hnc, nat_card_color] at this; simpa using this

end GraphPuzzles.FlowPolynomial
