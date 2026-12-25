module

public import GraphPuzzles.FlowPolynomial.RecurrenceB

@[expose] public section

/-!
# Lemma recurrence

(i) `D(P') = φ D(P)` (`Dval_graphPp`);
(ii) `D(Y) = φ D(P) + φ² D(Z) + T` (`Dval_graphY`), where
`T = (-1)^{|D(Y)|} (F_{B(Y)}(a) + φ F_{B(P)}(a) + φ² F_{B(Z)}(a))`, and `T ≥ 0` if the internal
graph of `P` is connected (`T_nonneg`), by the sign lemma `ak_sign_lemma` applied to
`H₁ = B(Y)`, `H₂ = B(P)`, `H₃ = B(Z)`.  For connected `P` the sign `(-1)^{|D(Y)|}` equals the
sign `(-1)^{b₁(B(Y)) + 1}` of the sign lemma.  (The paper writes it as `(-1)^{h+1}`; for cubic `P`
the two agree, since `h ≡ d (mod 2)`.)
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE uD

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

variable {V : Type uV} {E : Type uE} {D : Type uD}
variable [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]

theorem aG_sub_two : aG - 2 = -phi := by unfold aG; ring

/-- **Lemma recurrence (i)**: `D(P') = φ D(P)`. -/
theorem Dval_graphPp (G : LoopMultigraph V E) (att : D ⊕ Unit → V) :
    Dval (graphPp G att) (attPp att) = phi * Dval G att := by
  unfold Dval Lval Wval
  rw [flowPoly_graphAPp, flowPoly_graphBPp]
  simp only [evR_mul, evR_X_sub_two, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  set F := evR (flowPoly (graphA G att)) bG
  set FB := evR (flowPoly (graphB G att)) aG
  set e := Fintype.card E
  set n := Fintype.card D
  set h := Fintype.card V
  linear_combination (-(-1 : ℝ) ^ (e + n + h + 2) * phi ^ (e + n + 1) * F) *
      phi_sq_mul_bG_sub_two + ((-1 : ℝ) ^ (n + 2) * FB) * aG_sub_two

/-- The error term `T` of Lemma recurrence (ii). -/
noncomputable def Tval (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) : ℝ :=
  (-1) ^ (Fintype.card D + 1) *
    (evR (flowPoly (graphB (graphY G att) (attY att))) aG +
      phi * evR (flowPoly (graphB G att)) aG +
      phi ^ 2 * evR (flowPoly (graphB (graphZ G att) (attZ att))) aG)

/-- **Lemma recurrence (ii)**: `D(Y) = φ D(P) + φ² D(Z) + T`. -/
theorem Dval_graphY (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) :
    Dval (graphY G att) (attY att) =
      phi * Dval G att + phi ^ 2 * Dval (graphZ G att) (attZ att) + Tval G att := by
  unfold Dval Lval Wval Tval
  rw [flowPoly_graphAY]
  simp only [evR_sub, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    Fintype.card_option, Fintype.card_empty]
  ring

theorem connected_graphY (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) (hG : G.IsConnected) :
    (graphY G att).IsConnected := by
  intro c hc
  have h1 : ∀ u w, c (Sum.inl u) = c (Sum.inl w) :=
    hG (fun v ↦ c (Sum.inl v)) fun e ↦ by simpa using hc (Sum.inl e)
  have h2 : c (Sum.inl (att (Sum.inr 0))) = c (Sum.inr ()) := by
    simpa using hc (Sum.inr 0)
  have key : ∀ x, c x = c (Sum.inr ()) := by
    rintro (u | _)
    · rw [← h2]; exact h1 u _
    · rfl
  intro x y; rw [key x, key y]

theorem connected_graphZ (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) (hG : G.IsConnected) :
    (graphZ G att).IsConnected := by
  intro c hc
  have h1 : ∀ u w, c (Sum.inl u) = c (Sum.inl w) :=
    hG (fun v ↦ c (Sum.inl v)) fun e ↦ by simpa using hc (Sum.inl e)
  rintro (u | u) (w | w)
  · exact h1 u w
  · exact w.elim
  · exact u.elim
  · exact u.elim

theorem neg_one_pow_b1_BY (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) (hG : G.IsConnected) :
    (-1 : ℝ) ^ (b1 (graphB (graphY G att) (attY att)) + 1) = (-1) ^ (Fintype.card D + 1) := by
  have : Nonempty ((V ⊕ Unit) ⊕ (V ⊕ Unit)) := ⟨Sum.inl (Sum.inr ())⟩
  have hb := b1_add_card_of_connected _
    (connected_graphB (graphY G att) (attY att) (connected_graphY G att hG) none)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_option] at hb
  set b := b1 (graphB (graphY G att) (attY att))
  have key : b + 1 + 2 * (Fintype.card V + 1) =
      Fintype.card D + 1 + 2 * (Fintype.card E + 3) := by omega
  have h2 : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k ↦ by rw [pow_mul]; norm_num
  calc (-1 : ℝ) ^ (b + 1) = (-1) ^ (b + 1) * (-1) ^ (2 * (Fintype.card V + 1)) := by
        rw [h2, mul_one]
    _ = (-1) ^ (Fintype.card D + 1 + 2 * (Fintype.card E + 3)) := by rw [← pow_add, key]
    _ = (-1) ^ (Fintype.card D + 1) := by rw [pow_add, h2, mul_one]

/-- `T ≥ 0` for connected `P`: the sign lemma for `B(Y)`, `B(P)`, `B(Z)`. -/
theorem Tval_nonneg (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) (hG : G.IsConnected) :
    0 ≤ Tval G att := by
  have h := ak_sign_lemma _ (graphK G att) (termK att) rfl
  rw [← b1_eq_of_relabel (relabelH1 G att), neg_one_pow_b1_BY G att hG] at h
  unfold akSum at h
  rw [← flowPoly_eq_of_relabel (relabelH1 G att), ← flowPoly_eq_of_relabel (relabelH2 G att),
    ← flowPoly_eq_of_relabel (relabelH3 G att)] at h
  exact h

end GraphPuzzles.FlowPolynomial
