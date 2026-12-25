module

public import GraphPuzzles.FlowPolynomial.Golden

@[expose] public section

/-!
# Wakelin's theorem: the sign of `F_G(q)` for `q < 1`

Wakelin (1994), stated as Theorem 4.1(i) in Dong's survey: the flow polynomial of a bridgeless
multigraph has no zero in `(-∞, 1)`.  We prove the sharper sign statement
`(-1)^{b₁(G)} F_G(q) > 0` for every bridgeless `G` and every real `q < 1`, by the standard
deletion–contraction induction on the number of edges: contraction of a non-loop edge keeps
`b₁` and bridgelessness, deletion of a non-bridge lowers `b₁` by one, and a loop contributes the
factor `q - 1 < 0` and lowers `b₁` by one.

The paper uses the consequence `F_G(2 - φ) ≠ 0` (`evR_aG_ne_zero`), so that the ratio `Q(G)` of
the proof of Theorem golden is defined.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} [Fintype V] [DecidableEq V]

/-- Contracting a non-loop edge keeps a multigraph bridgeless. -/
theorem bridgeless_contractEdge {E : Type uE} [Fintype E] [DecidableEq E]
    (G : LoopMultigraph V E) (e : E) (he : G.endAt e 0 ≠ G.endAt e 1) (hb : G.IsBridgeless) :
    (contractEdge G e).IsBridgeless := by
  intro f c hc
  have h := hb f.1 (fun v ↦ c (contractVertex G e v)) (fun g hg ↦ ?_)
  · exact h
  by_cases hge : g = e
  · subst hge
    simp [contractVertex, he.symm]
  · exact hc ⟨g, hge⟩ (fun h ↦ hg (congrArg Subtype.val h))

/-- Deleting a loop keeps a multigraph bridgeless. -/
theorem bridgeless_deleteEdge_loop {E : Type uE} [Fintype E] [DecidableEq E]
    (G : LoopMultigraph V E) (e : E) (hl : G.endAt e 0 = G.endAt e 1) (hb : G.IsBridgeless) :
    (deleteEdge G e).IsBridgeless := by
  intro f c hc
  refine hb f.1 c (fun g hg ↦ ?_)
  by_cases hge : g = e
  · subst hge; rw [hl]
  · exact hc ⟨g, hge⟩ (fun h ↦ hg (congrArg Subtype.val h))

theorem b1_of_isEmpty {E : Type uE} [Fintype E] [DecidableEq E] [IsEmpty E]
    (G : LoopMultigraph V E) : b1 G = 0 := by
  have h := card_flows_eq_pow G
  have : Unique {z : E → F₂ // IsFlow G z} :=
    { default := ⟨0, isFlow_zero G⟩
      uniq := fun z ↦ Subtype.ext (funext fun e ↦ isEmptyElim e) }
  rw [Nat.card_unique] at h
  exact (Nat.pow_eq_one.mp h.symm).resolve_left (by norm_num)

/-- **Wakelin's theorem** (sign form): `(-1)^{b₁(G)} F_G(q) > 0` for bridgeless `G` and `q < 1`. -/
theorem wakelin_aux (q : ℝ) (hq : q < 1) : ∀ (n : ℕ) {E : Type uE} [Fintype E] [DecidableEq E]
    (G : LoopMultigraph V E), Fintype.card E = n → G.IsBridgeless →
    0 < (-1 : ℝ) ^ b1 G * evR (flowPoly G) q := by
  intro n
  induction n with
  | zero =>
    intro E _ _ G hn _
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hn
    rw [b1_of_isEmpty, flowPoly_of_isEmpty, evR_one]
    norm_num
  | succ n ih =>
    intro E _ _ G hn hb
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {y : E // y ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    by_cases hl : G.endAt e 0 = G.endAt e 1
    · have h1 := ih (deleteEdge G e) hcard (bridgeless_deleteEdge_loop G e hl hb)
      rw [flowPoly_loop G e hl, evR_mul, evR_X_sub_one, ← b1_loop G e hl, pow_succ]
      have : 0 < 1 - q := by linarith
      nlinarith
    · have hc := ih (contractEdge G e) hcard (bridgeless_contractEdge G e hl hb)
      rw [b1_contract G e hl] at hc
      rw [flowPoly_delete_contract G e hl, evR_sub]
      by_cases hd : (deleteEdge G e).IsBridgeless
      · have h2 := ih (deleteEdge G e) hcard hd
        rw [← b1_delete_add_one G e (exists_flow_one_of_not_separating G e (hb e))] at hc ⊢
        rw [pow_succ] at hc ⊢
        nlinarith
      · rw [flowPoly_eq_zero_of_not_bridgeless hd, evR_zero, sub_zero]
        exact hc

theorem wakelin {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (hb : G.IsBridgeless) {q : ℝ} (hq : q < 1) : 0 < (-1 : ℝ) ^ b1 G * evR (flowPoly G) q :=
  wakelin_aux q hq _ G rfl hb

/-- `F_G(q) ≠ 0` for bridgeless `G` and `q < 1`. -/
theorem evR_ne_zero_of_lt_one {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (hb : G.IsBridgeless) {q : ℝ} (hq : q < 1) : evR (flowPoly G) q ≠ 0 := by
  intro h
  have := wakelin G hb hq
  rw [h, mul_zero] at this
  exact lt_irrefl _ this

/-- `F_G(2 - φ) ≠ 0` for bridgeless `G`. -/
theorem evR_aG_ne_zero {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (hb : G.IsBridgeless) : evR (flowPoly G) aG ≠ 0 :=
  evR_ne_zero_of_lt_one G hb aG_lt_one

theorem evR_aG_sq_pos {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (hb : G.IsBridgeless) : 0 < evR (flowPoly G) aG ^ 2 :=
  by have := evR_aG_ne_zero G hb; positivity

end GraphPuzzles.FlowPolynomial
