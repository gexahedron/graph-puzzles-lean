module

public import GraphPuzzles.FlowPolynomial.Evaluator
public import GraphPuzzles.FlowPolynomial.Small
public import GraphPuzzles.Graph.Petersen
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# The flow polynomial of the Petersen graph

The flow polynomial of the Petersen graph (Jacobsen and Salas, remarks after their
Conjecture 1.2) is `(q - 1)(q - 2)(q - 3)(q - 4)(q² - 5q + 10)`.  We verify it by a kernel-checked
deletion–contraction computation (`Evaluator.lean`) at the sixteen points `0, …, 15`, which
determine a polynomial of degree at most `15 = |E|`.

Consequences: `F(0) = 240`, `F(8) = 1680 · 17`, and `F(4) = 0`, so the Petersen graph has no
proper `3`-edge-colouring (a proper `3`-edge-colouring of a cubic graph is a nowhere-zero
`F₂²`-flow).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

universe uV uE

section Colouring

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Three distinct non-zero colours have sum zero. -/
theorem color_sum_of_distinct {a b c : Color} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : a + b + c = 0 := by
  revert a b c; decide

/-- **Diestel, Proposition 6.4.5(ii)** (other direction): a proper `3`-edge-colouring of a cubic
multigraph is a nowhere-zero `F₂²`-flow. -/
theorem isNZFlow_of_properOff (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    {g : E → Color} (hg : G.ProperOff ∅ g) : IsNZFlow G g := by
  refine ⟨fun v ↦ ?_, fun e ↦ hg.1 e (by simp)⟩
  rw [inflow_cubic G hc]
  simp only [hval_color]
  have hinj : ∀ i j : Fin 3, g (halfEdgeEnum G hc v i).1.1 = g (halfEdgeEnum G hc v j).1.1 →
      i = j := fun i j h ↦
    (halfEdgeEnum G hc v).injective (hg.2 v (by simp) _ _ (by simp) (by simp) h)
  exact color_sum_of_distinct (hg.1 _ (by simp)) (hg.1 _ (by simp)) (hg.1 _ (by simp))
    (fun h ↦ absurd (hinj 0 1 h) (by decide)) (fun h ↦ absurd (hinj 1 2 h) (by decide))
    (fun h ↦ absurd (hinj 0 2 h) (by decide))

/-- A cubic multigraph with `F(4) = 0` has no proper `3`-edge-colouring. -/
theorem not_colourable_of_eval_four (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (h4 : (flowPoly G).eval 4 = 0) : ¬ ∃ g : E → Color, G.ProperOff ∅ g := by
  rintro ⟨g, hg⟩
  have h := flowPoly_eval_card G Color
  rw [nat_card_color] at h
  push_cast at h
  rw [h4] at h
  have hpos : 0 < nzCount Color G := by
    unfold nzCount
    have : Finite {f : E → Color // IsNZFlow G f} := Subtype.finite
    exact Nat.card_pos_iff.mpr ⟨⟨⟨g, isNZFlow_of_properOff G hc hg⟩⟩, inferInstance⟩
  omega

end Colouring

/-- The edges of the project's Petersen graph `petersen`, in the same order. -/
def petersenList : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
   (5, 7), (6, 8), (7, 9), (8, 5), (9, 6)]

theorem petersenList_valid : Valid 10 petersenList := by decide

/-- `petersen` is the graph of `petersenList`. -/
def petersenRelabel : Relabel petersen (listGraph 10 petersenList petersenList_valid) :=
  Relabel.ofEdgeEquiv (finCongr rfl) (by decide)

theorem eval_flowPoly_petersen (q : ℤ) :
    (flowPoly petersen).eval q = fpEvalF q 15 petersenList := by
  rw [flowPoly_eq_of_relabel petersenRelabel]
  exact eval_flowPoly_listGraph' q _

/-- The Jacobsen–Salas polynomial as an integer function. -/
def jsFun (q : ℤ) : ℤ := (q - 1) * (q - 2) * (q - 3) * (q - 4) * (q * q - 5 * q + 10)

/-- The sixteen evaluation points. -/
def petersenPoints : List ℤ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

set_option maxRecDepth 100000 in
theorem petersen_points_eval :
    petersenPoints.map (fun q ↦ fpEvalF q 15 petersenList) = petersenPoints.map jsFun := by
  rw [← fpEvalV_eq]
  decide +kernel

/-- **The flow polynomial of the Petersen graph** (Jacobsen–Salas, eq. (eq:petersen)). -/
theorem flowPoly_petersen :
    flowPoly petersen = (X - 1) * (X - 2) * (X - 3) * (X - 4) * (X ^ 2 - 5 * X + 10) := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin 16 ↦ ((i : ℕ) : ℤ))
    (fun a b h ↦ Fin.ext (by simpa using h)) (fun i ↦ ?_) ?_
  · have hmem : ((i : ℕ) : ℤ) ∈ petersenPoints := by
      fin_cases i <;> simp [petersenPoints]
    rw [eval_flowPoly_petersen, List.map_inj_left.mp petersen_points_eval _ hmem, jsFun]
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_ofNat, eval_one]
    ring
  · have h1 : (flowPoly petersen).natDegree ≤ 15 := by
      simpa using natDegree_flowPoly_le petersen
    have h2 : ((X - 1) * (X - 2) * (X - 3) * (X - 4) * (X ^ 2 - 5 * X + 10) :
        Polynomial ℤ).natDegree ≤ 6 := by
      compute_degree
    simp only [Fintype.card_fin]
    omega

theorem petersen_cubic (v : Fin 10) : petersen.degree v = 3 := by
  fin_cases v <;> decide

theorem flowPoly_petersen_eval_zero : (flowPoly petersen).eval 0 = 240 := by
  rw [flowPoly_petersen]; norm_num

theorem flowPoly_petersen_eval_four : (flowPoly petersen).eval 4 = 0 := by
  rw [flowPoly_petersen]; norm_num

theorem flowPoly_petersen_eval_eight : (flowPoly petersen).eval 8 = 1680 * 17 := by
  rw [flowPoly_petersen]; norm_num

/-- The Petersen graph has no proper `3`-edge-colouring. -/
theorem petersen_not_colourable : ¬ ∃ g : Fin 15 → Color, petersen.ProperOff ∅ g :=
  not_colourable_of_eval_four petersen petersen_cubic flowPoly_petersen_eval_four

end GraphPuzzles.FlowPolynomial
