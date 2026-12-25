module

public import GraphPuzzles.FlowPolynomial.Gap
public import GraphPuzzles.Planarity.Faces
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# The flow polynomial of `K₃,₃` and `Δ(K₃,₃) = 2φ`

The paper counts the nowhere-zero flows of `K₃,₃` as `3 × 3` arrays with zero row and column
sums and gets `F_{K₃,₃}(q) = (q - 1)(q - 2)(q² - 6q + 10)`.  We verify the polynomial by the
kernel-checked deletion–contraction evaluator (`Evaluator.lean`) at the ten points `0, …, 9`,
which determine a polynomial of degree at most `9 = |E|`, for the planarity lane's `K33`
(`Planarity.K33`, the edge `(i, j)` joining `(false, i)` to `(true, j)`).  Then
`Δ(K₃,₃) = φ⁶(2 + φ) - 9φ⁴ = 2φ` (`gap_K33`).

Also: an endpoint isomorphism (`EndpointIso`, the project's notion of isomorphism used by the
planarity lane) gives a relabelling, so `F` and `Δ` are invariant under it.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

set_option linter.unusedSectionVars false

/-! ### Endpoint isomorphisms -/

theorem perm_fin_two_symm (p : Fin 2 ≃ Fin 2) (i : Fin 2) :
    p.symm i = if p 0 ≠ 0 then Fin.rev i else i := by
  have h01 : p 1 ≠ p 0 := fun h ↦ absurd (p.injective h) (by decide)
  rcases fin2_cases (p 0) with h0 | h0
  · have h1 : p 1 = 1 := by
      rcases fin2_cases (p 1) with h | h
      · exact absurd (h.trans h0.symm) h01
      · exact h
    simp only [h0, ne_eq, not_true_eq_false, ite_false]
    rw [Equiv.symm_apply_eq]
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  · have h1 : p 1 = 0 := by
      rcases fin2_cases (p 1) with h | h
      · exact h
      · exact absurd (h.trans h0.symm) h01
    simp only [h0, ne_eq, one_ne_zero, not_false_eq_true, ite_true]
    rw [Equiv.symm_apply_eq]
    fin_cases i
    · exact h1.symm
    · exact h0.symm

/-- An endpoint isomorphism is a relabelling. -/
def Relabel.ofEndpointIso {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂]
    [Fintype E₂] [DecidableEq V₂] {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂}
    (f : EndpointIso G₁ G₂) : Relabel G₁ G₂ where
  edge := f.edgeEquiv
  vert := f.vertexEquiv
  flip e := decide (f.endEquiv e 0 ≠ 0)
  endAt_edge e i := by
    have h := f.map_endAt e ((f.endEquiv e).symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [← h, perm_fin_two_symm]
    by_cases h0 : f.endEquiv e 0 ≠ 0 <;> simp [h0]
  inj _ _ _ _ h := f.vertexEquiv.injective h

/-! ### `K₃,₃` -/

/-- The edges of `K₃,₃` in the order of `finProdFinEquiv`: `(i, j) ↦ 3i + j`. -/
def k33List : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

theorem k33List_valid : Valid 6 k33List := by decide

/-- The vertices of `K₃,₃` as `0, …, 5`. -/
def k33Vert (x : Bool × Fin 3) : Fin 6 :=
  if x.1 then ⟨3 + x.2, by omega⟩ else ⟨x.2, by omega⟩

/-- `Planarity.K33` is the graph of `k33List`. -/
def k33Relabel : Relabel Planarity.K33 (listGraph 6 k33List k33List_valid) where
  edge := finProdFinEquiv.trans (finCongr rfl)
  vert := k33Vert
  flip := fun _ ↦ false
  endAt_edge := by decide
  inj := by decide

theorem flowPoly_k33List :
    flowPoly (listGraph 6 k33List k33List_valid) = (X - 1) * (X - 2) * (X ^ 2 - 6 * X + 10) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 2) * (x ^ 2 - 6 * x + 10))
    (fun x ↦ by simp) (by simp only [k33List, List.length]; compute_degree!) (by decide +kernel)

/-- **The flow polynomial of `K₃,₃`**: `(q - 1)(q - 2)(q² - 6q + 10)`. -/
theorem flowPoly_K33 :
    flowPoly Planarity.K33 = (X - 1) * (X - 2) * (X ^ 2 - 6 * X + 10) := by
  rw [flowPoly_eq_of_relabel k33Relabel, flowPoly_k33List]

/-- **`Δ(K₃,₃) = 2φ`**. -/
theorem gap_K33 : gap Planarity.K33 = 2 * phi := by
  unfold gap gapL gapR
  rw [flowPoly_K33]
  simp only [Fintype.card_prod, Fintype.card_fin, evR, map_mul, map_sub, map_add, map_pow,
    Polynomial.aeval_X, map_one, map_ofNat]
  unfold aG bG
  have h := phi_sq
  linear_combination (-phi ^ 11 + 2 * phi ^ 10 - 2 * phi ^ 9 + 3 * phi ^ 8 - phi ^ 7 + phi ^ 6 -
    2 * phi ^ 5 - 2 * phi ^ 4 + 2 * phi ^ 2 + 2 * phi) * h

theorem gap_K33_pos : 0 < gap Planarity.K33 := by
  rw [gap_K33]; have := phi_pos; positivity

end GraphPuzzles.FlowPolynomial
