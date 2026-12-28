module

public import GraphPuzzles.FiveFlowOddness.Claims

/-!
# Graph Puzzles V.6 — Five-flows from even factors

The proof translates the degree condition to the parity of the incidence sums.
For the cut reduction we pass from the integer formulation of minimum
counterexamples to the modular one used by the proof. A modular flow lifts to
an integer 5-flow, and on smaller graphs we reduce an integer flow modulo five.
-/

@[expose] public section

namespace GraphPuzzles.FiveFlowOddness.GP56

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A shore contains a circuit if it supports a nonempty even edge set.
In a cubic graph every nontrivial component of this edge set is a circuit. -/
def ContainsCircuit (G : LoopMultigraph V E) (X : Finset V) : Prop :=
  ∃ C : Finset E, C.Nonempty ∧ (∀ v, Even (G.degreeIn C v)) ∧
    ∀ e ∈ C, ∀ i, G.endAt e i ∈ X

omit [DecidableEq E] in
private theorem hasCycle_of_containsCircuit (G : LoopMultigraph V E) {X : Finset V}
    (hX : ContainsCircuit G X) : HasCycle G X := by
  obtain ⟨C, hne, hE, hin⟩ := hX
  exact ⟨C, hne, Finset.subset_univ C, (Frame.even_iff (G := G) C).2 hE,
    fun e he ↦ ⟨hin e he 0, hin e he 1⟩⟩

omit [DecidableEq E] in
private theorem reduceFiveFlow (G : LoopMultigraph V E)
    (h : ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5) : HasFiveFlow G := by
  obtain ⟨φ, hφ, hval⟩ := h
  refine ⟨fun e ↦ (φ e : ZMod 5), fun w ↦ ?_, fun e he ↦ ?_⟩
  · rw [div_intCast, hφ w, Int.cast_zero]
  · have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp he
    push_cast at hdiv
    have hn := abs_pos.mp (hval e).1
    have hb := abs_lt.mp (hval e).2
    omega

theorem theorem_1_1 (G : LoopMultigraph V E) (hb : G.IsBridgeless) (h3 : ∀ v, G.degree v = 3)
    (F : Finset E) (hF : ∀ v, Even (G.degreeIn F v)) (hodd : (oddComponents G F).card ≤ 4) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5 :=
  Claims.theorem_1_1 G hb h3 F ((Frame.even_iff (G := G) F).2 hF) hodd

theorem corollary_1_2 (G : LoopMultigraph V E) (hb : G.IsBridgeless) (h3 : ∀ v, G.degree v = 3)
    (F : Finset E) (hF : ∀ v, G.degreeIn F v = 2) (hodd : (oddComponents G F).card ≤ 4) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5 :=
  Claims.corollary_1_2 G hb h3 F hF hodd

theorem proposition_5_1 (G : LoopMultigraph V E) (hb : G.IsBridgeless) (h3 : ∀ v, G.degree v = 3)
    (F : Finset E) (hF : ∀ v, Even (G.degreeIn F v)) (hodd : (oddComponents G F).card ≤ 4)
    (hno : ¬ ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5)
    (hsmall : ∀ (V' : Type u) (E' : Type v) [Fintype V'] [Fintype E']
      [DecidableEq V'] [DecidableEq E'] (G' : LoopMultigraph V' E'),
      Fintype.card V' < Fintype.card V → G'.IsBridgeless → (∀ v, G'.degree v = 3) →
        ∀ F' : Finset E', (∀ v, Even (G'.degreeIn F' v)) → (oddComponents G' F').card ≤ 4 →
          ∃ φ : E' → ℤ, IsFlow G' φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5)
    (X : Finset V) (hX : ContainsCircuit G X) (hY : ContainsCircuit G Xᶜ) :
    6 ≤ cutCard G X := by
  refine Claims.proposition_5_1 G ?_ X
    ⟨hasCycle_of_containsCircuit G hX, hasCycle_of_containsCircuit G hY⟩
  refine ⟨⟨hb, h3, F, (Frame.even_iff (G := G) F).2 hF, hodd⟩,
    fun hf ↦ hno (ShoreFlow.integerStatement V E G hf), ?_⟩
  intro V' E' _ _ _ _ G' hlt ha
  obtain ⟨F', he, ho⟩ := ha.factor
  exact reduceFiveFlow G' (hsmall V' E' G' hlt ha.bridgeless ha.cubic F'
    ((Frame.even_iff (G := G') F').1 he) ho)

end GraphPuzzles.FiveFlowOddness.GP56
