module

public import GraphPuzzles.FlowPolynomial.Wakelin

@[expose] public section

/-!
# The gap `Δ(G)` and its relation to `D(P)`

`gap G = Δ(G) = (-φ)^{|E|} F_G(b) - F_G(a)²` (proof of Theorem golden).  We write
`gapL G = (-φ)^{|E|} F_G(b)` and `gapR G = F_G(a)²`.

* For a `3`-pole `P` with an odd number of vertices (e.g. a cubic one), `D(P) = Δ(A(P))`
  (`Dval_three`): this is (eq:d3-gap) of Lemma d3.
* For a `2`-pole `Z` on `Fin 2` with an even number of vertices, `D(Z) = φ Δ(Ẑ)` (`Dval_two`),
  where `Ẑ = closeTwo Z` is `Z` with its two dangling edges joined into one edge, that is, `A(Z)`
  with its hub suppressed; `F_{A(Z)} = F_{Ẑ}` (`flowPoly_graphA_two`).  This is the computation
  `D(Z) = φΔ(H)` of the descent step (eq:descent), and is also used in the digon step.
* For a disjoint union (`part`, `Golden.lean`), `gapL` and `gapR` are multiplicative, and with
  Wakelin's theorem `Δ(G) = 0` iff `Δ = 0` on both parts (`gap_eq_zero_iff_split`).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE uD

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `(-φ)^{|E|} F_G(3 - φ)`. -/
noncomputable def gapL (G : LoopMultigraph V E) : ℝ :=
  (-phi) ^ Fintype.card E * evR (flowPoly G) bG

/-- `F_G(2 - φ)²`. -/
noncomputable def gapR (G : LoopMultigraph V E) : ℝ := evR (flowPoly G) aG ^ 2

/-- `Δ(G) = (-φ)^{|E|} F_G(3 - φ) - F_G(2 - φ)²`. -/
noncomputable def gap (G : LoopMultigraph V E) : ℝ := gapL G - gapR G

theorem evR_pow (P : Polynomial ℤ) (n : ℕ) (x : ℝ) : evR (P ^ n) x = evR P x ^ n := by
  simp [evR]

theorem gap_eq_of_relabel {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    [DecidableEq E'] {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'} (R : Relabel G G') :
    gap G = gap G' := by
  unfold gap gapL gapR
  rw [flowPoly_eq_of_relabel R, Fintype.card_congr R.edge]

theorem gapR_pos (G : LoopMultigraph V E) (hb : G.IsBridgeless) : 0 < gapR G :=
  evR_aG_sq_pos G hb

theorem gapR_le_gapL (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : gapR G ≤ gapL G :=
  golden_inequality G hcub hb

theorem gap_nonneg (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : 0 ≤ gap G := by
  have := gapR_le_gapL G hcub hb
  unfold gap; linarith

/-! ### Parity -/

theorem neg_one_pow_add_even (n : ℕ) {m : ℕ} (hm : Even m) :
    (-1 : ℝ) ^ (n + m) = (-1) ^ n := by
  rw [pow_add, hm.neg_one_pow, mul_one]

/-- Handshake for multipoles: `∑ mdeg = 2|E| + |D|`. -/
theorem sum_mdeg {D : Type uD} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D → V) : ∑ v, mdeg G att v = 2 * Fintype.card E + Fintype.card D := by
  unfold mdeg
  rw [Finset.sum_add_distrib, handshake, Finset.sum_comm]
  simp

theorem card_mul_three {D : Type uD} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D → V) (hcub : IsCubicMP G att) :
    3 * Fintype.card V = 2 * Fintype.card E + Fintype.card D := by
  rw [← sum_mdeg G att, Finset.sum_congr rfl (fun v _ ↦ hcub v)]; simp [mul_comm]

/-! ### Three-poles -/

/-- **(eq:d3-gap)**: `D(P) = Δ(A(P))` for a `3`-pole with an odd number of vertices. -/
theorem Dval_three {D : Type uD} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D → V) (hD : Fintype.card D = 3) (hV : Odd (Fintype.card V)) :
    Dval G att = gap (graphA G att) := by
  unfold Dval Lval Wval gap gapL gapR
  rw [evR_graphB_three G att hD, Fintype.card_sum, hD]
  have hs : (-1 : ℝ) ^ (Fintype.card E + 3 + Fintype.card V + 1) = (-1) ^ (Fintype.card E + 3) := by
    rw [add_assoc]; exact neg_one_pow_add_even _ (by simpa [Nat.even_add_one] using hV)
  rw [hs, neg_pow phi]
  norm_num

/-- `D(P) = Δ(A(P))` for a cubic `3`-pole. -/
theorem Dval_three_cubic {D : Type uD} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D → V) (hD : Fintype.card D = 3) (hcub : IsCubicMP G att) :
    Dval G att = gap (graphA G att) := by
  refine Dval_three G att hD ?_
  have := card_mul_three G att hcub
  rw [hD] at this
  exact Nat.odd_iff.mpr (by omega)

/-! ### Two-poles: joining the two dangling edges -/

/-- `Z` with its two dangling edges `att 0`, `att 1` joined into one edge (`A(Z)` with its hub
suppressed). -/
abbrev closeTwo (G : LoopMultigraph V E) (att : Fin 2 → V) : LoopMultigraph (V ⊕ Empty) (E ⊕ Unit) :=
  glue G att rZ

/-- The edges of `A(Z)/g`, `g` the edge from `att 0` to the hub. -/
def tauTwo : {x : E ⊕ Fin 2 // x ≠ Sum.inr 0} ≃ E ⊕ Unit where
  toFun x := match x with
    | ⟨Sum.inl e, _⟩ => Sum.inl e
    | ⟨Sum.inr _, _⟩ => Sum.inr ()
  invFun y := match y with
    | Sum.inl e => ⟨Sum.inl e, Sum.inl_ne_inr⟩
    | Sum.inr _ => ⟨Sum.inr 1, by simp⟩
  left_inv x := by
    rcases x with ⟨e | k, h⟩
    · rfl
    · rcases fin2_cases k with rfl | rfl
      · exact absurd rfl h
      · rfl
  right_inv y := by rcases y with e | _ <;> rfl

/-- `A(Z)/g ≅ closeTwo Z`. -/
def relabelTwo (G : LoopMultigraph V E) (att : Fin 2 → V) :
    Relabel (contractEdge (graphA G att) (Sum.inr 0)) (closeTwo G att) :=
  Relabel.ofLeftInverseFlip tauTwo
    (Sum.elim Sum.inl (fun _ ↦ Sum.inl (att 0)))
    (Sum.elim (fun v ↦ if v = att 0 then Sum.inr () else Sum.inl v) (fun e ↦ e.elim))
    (fun x ↦ x.1.isRight)
    (fun x i ↦ by
      rw [contractEdge_endAt]
      generalize (graphA G att).endAt x.1 i = y
      rcases y with v | _
      · by_cases hv : v = att 0 <;> simp [contractVertex, hv]
      · simp [contractVertex])
    (fun x i ↦ by
      rcases x with ⟨e | k, h⟩
      · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false, contractEdge_endAt]
        by_cases hv : G.endAt e i = att 0 <;> simp [contractVertex, hv, tauTwo]
      · rcases fin2_cases k with rfl | rfl
        · exact absurd rfl h
        · fin_cases i
          · simp [contractEdge_endAt, contractVertex, tauTwo, rHub, place]
          · by_cases hv : att 1 = att 0 <;>
              simp [contractEdge_endAt, contractVertex, tauTwo, rHub, place, hv])

theorem not_bridgeless_two (G : LoopMultigraph V E) (att : Fin 2 → V) :
    ¬ (deleteEdge (graphA G att) (Sum.inr 0)).IsBridgeless := by
  refine not_bridgeless_of_unique_end _ (Sum.inr ()) ⟨Sum.inr 1, by simp⟩ 1 rfl
    (by simp [deleteEdge_endAt]) ?_
  rintro ⟨e | k, h⟩ i hi
  · simp [deleteEdge_endAt] at hi
  · rcases fin2_cases k with rfl | rfl
    · exact absurd rfl h
    · rfl

/-- Suppressing the hub of `A(Z)`: `F_{A(Z)} = F_{closeTwo Z}`. -/
theorem flowPoly_graphA_two (G : LoopMultigraph V E) (att : Fin 2 → V) :
    flowPoly (graphA G att) = flowPoly (closeTwo G att) := by
  rw [flowPoly_delete_contract (graphA G att) (Sum.inr 0) (by simp),
    flowPoly_eq_of_relabel (relabelTwo G att),
    flowPoly_eq_zero_of_not_bridgeless (not_bridgeless_two G att), sub_zero]

/-- **Descent computation**: `D(Z) = φ Δ(Ẑ)` for a `2`-pole with an even number of vertices. -/
theorem Dval_two (G : LoopMultigraph V E) (att : Fin 2 → V) (hV : Even (Fintype.card V)) :
    Dval G att = phi * gap (closeTwo G att) := by
  have hB := congrArg (fun P ↦ evR P aG) (flowPoly_graphB_two G att (by simp))
  simp only [evR_mul, evR_X_sub_one, evR_pow] at hB
  unfold Dval Lval Wval gap gapL gapR
  rw [← flowPoly_graphA_two, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  rw [← hB]
  have hs : (-1 : ℝ) ^ (Fintype.card E + 2 + Fintype.card V + 1) = (-1) ^ (Fintype.card E + 1) := by
    rw [show Fintype.card E + 2 + Fintype.card V + 1 = Fintype.card E + 1 + (Fintype.card V + 2)
      by ring]
    exact neg_one_pow_add_even _ (by simpa [Nat.even_add] using hV)
  rw [hs, neg_pow phi]
  have h := phi_mul_aG_sub_one
  set FB := evR (flowPoly (graphB G att)) aG
  set FA := evR (flowPoly (graphA G att)) bG
  linear_combination FB * h

/-- `D(Z) = φ Δ(Ẑ)` for a cubic `2`-pole. -/
theorem Dval_two_cubic (G : LoopMultigraph V E) (att : Fin 2 → V) (hcub : IsCubicMP G att) :
    Dval G att = phi * gap (closeTwo G att) := by
  refine Dval_two G att ?_
  have := card_mul_three G att hcub
  simp only [Fintype.card_fin] at this
  exact Nat.even_iff.mpr (by omega)

/-! ### Disjoint unions -/

section Split

variable (G : LoopMultigraph V E) (p : V → Prop) [DecidablePred p]
  (hp : ∀ e, p (G.endAt e 0) ↔ p (G.endAt e 1))

theorem gapL_split : gapL G = gapL (part G p hp) * gapL (part G (fun v ↦ ¬ p v) (not_closed G p hp)) := by
  unfold gapL
  rw [flowPoly_split G p hp, card_split G p, evR_mul, pow_add]
  ring

theorem gapR_split : gapR G = gapR (part G p hp) * gapR (part G (fun v ↦ ¬ p v) (not_closed G p hp)) := by
  unfold gapR
  rw [flowPoly_split G p hp, evR_mul, mul_pow]

/-- Two products of factors `0 < Yᵢ ≤ Xᵢ` agree only if the factors agree. -/
theorem eq_of_mul_eq_of_le {X₁ X₂ Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (h₁ : Y₁ ≤ X₁)
    (h₂ : Y₂ ≤ X₂) (h : X₁ * X₂ = Y₁ * Y₂) : X₁ = Y₁ ∧ X₂ = Y₂ := by
  constructor
  · by_contra hne
    have hlt : Y₁ < X₁ := lt_of_le_of_ne h₁ (Ne.symm hne)
    nlinarith
  · by_contra hne
    have hlt : Y₂ < X₂ := lt_of_le_of_ne h₂ (Ne.symm hne)
    nlinarith

include hp in
/-- For a bridgeless cubic `G` split along a closed set, `Δ(G) = 0` iff `Δ = 0` on both parts
(Wakelin's theorem makes the factors `F(a)²` positive). -/
theorem gap_eq_zero_iff_split (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless) :
    gap G = 0 ↔ gap (part G p hp) = 0 ∧
      gap (part G (fun v ↦ ¬ p v) (not_closed G p hp)) = 0 := by
  have hc1 : ∀ v, (part G p hp).degree v = 3 := fun v ↦ by rw [degree_part, hcub]
  have hc2 : ∀ v, (part G (fun v ↦ ¬ p v) (not_closed G p hp)).degree v = 3 :=
    fun v ↦ by rw [degree_part, hcub]
  have hb1 := bridgeless_part G p hp hb
  have hb2 := bridgeless_part G (fun v ↦ ¬ p v) (not_closed G p hp) hb
  unfold gap
  rw [gapL_split G p hp, gapR_split G p hp]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := eq_of_mul_eq_of_le (gapR_pos _ hb1) (gapR_pos _ hb2)
      (gapR_le_gapL _ hc1 hb1) (gapR_le_gapL _ hc2 hb2) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_self]

end Split

end GraphPuzzles.FlowPolynomial
