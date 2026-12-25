module

public import GraphPuzzles.AK18.Sorting
public import GraphPuzzles.AK18.WiringU
public import GraphPuzzles.FlowPolynomial.Small

@[expose] public section

/-!
# AK18 Theorem 1.2: `5 ∣ F_G(0)` for every cubic graph without a 3-edge-colouring

The half-edges of `G` are listed twice: grouped by vertex (`halfOrder`, three consecutive
positions per vertex: the stars) and grouped by edge (`edgeOrder`, two consecutive positions per
edge: the caps).  A wiring diagram realises the permutation between the two lists
(`exists_wiring`).  Its configurations are planar diagrams (`Wiring.diagramHyp`), its uncrossed
configuration has the flow polynomial of `G` (`Wiring.flowPoly_wU`), and so
`five_dvd_of_diagram` applies.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial Function Equiv

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The half-edges grouped by vertex. -/
noncomputable def halfOrder (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3) :
    Fin (Fintype.card V * 3) ≃ HalfEdge E :=
  finProdFinEquiv.symm.trans (((Fintype.equivFin V).symm.prodCongr (Equiv.refl _)).trans
    ((Equiv.sigmaEquivProd V (Fin 3)).symm.trans
      ((Equiv.sigmaCongrRight fun v ↦ (Fintype.equivFinOfCardEq (hc v)).symm).trans
        (Equiv.sigmaFiberEquiv G.vertex))))

theorem vertex_halfOrder (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (p : Fin (Fintype.card V * 3)) :
    G.vertex (halfOrder G hc p) = (Fintype.equivFin V).symm p.divNat := by
  unfold halfOrder
  simp only [Equiv.trans_apply, finProdFinEquiv_symm_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, Equiv.sigmaEquivProd_symm_apply,
    Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact ((Fintype.equivFinOfCardEq (hc _)).symm p.modNat).2

/-- The half-edges grouped by edge. -/
noncomputable def edgeOrder : Fin (Fintype.card E * 2) ≃ HalfEdge E :=
  finProdFinEquiv.symm.trans ((Fintype.equivFin E).symm.prodCongr (Equiv.refl _))

theorem edgeOrder_fst (p : Fin (Fintype.card E * 2)) :
    ((edgeOrder (E := E)) p).1 = (Fintype.equivFin E).symm p.divNat := by
  simp [edgeOrder]

theorem card_mul_three (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3) :
    Fintype.card V * 3 = Fintype.card E * 2 := by
  have := GoldenIdentity.sum_degree G
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  omega

theorem card_pos_of_snark (G : LoopMultigraph V E) (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    0 < Fintype.card E := by
  by_contra h
  have he : IsEmpty E := Fintype.card_eq_zero_iff.mp (by omega)
  refine hnc ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun v _ h₁ ↦ isEmptyElim h₁.1.1⟩

/-- **AK18 Theorem 1.2.** -/
theorem five_dvd_flowPoly_zero (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : (5 : ℤ) ∣ (flowPoly G).eval 0 := by
  have hcard := card_mul_three G hc
  have hE := card_pos_of_snark G hnc
  set m := Fintype.card E * 2 with hm
  have hm3 : 3 ≤ m := by omega
  let hal : Fin m ≃ HalfEdge E := (finCongr hcard.symm).trans (halfOrder G hc)
  let fin : Fin m ≃ HalfEdge E := edgeOrder
  let star : Fin m → V := fun p ↦ G.vertex (hal p)
  obtain ⟨N, W, hW⟩ := exists_wiring m (by omega) (fin.trans hal.symm)
  have hst : ∀ p, star (W.org N p) = G.vertex (fin p) := by
    intro p; simp only [star, hW, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hstar : ∀ p q : Fin m, p.val / 3 = q.val / 3 → star p = star q := by
    intro p q h
    simp only [star, hal, Equiv.trans_apply, vertex_halfOrder]
    refine congrArg _ (Fin.ext ?_)
    simpa [Fin.coe_divNat] using h
  have hcap : ∀ p q : Fin m, p.val / 2 = q.val / 2 → Wiring.capF fin p = Wiring.capF fin q := by
    intro p q h
    show ((edgeOrder (E := E)) p).1 = ((edgeOrder (E := E)) q).1
    rw [edgeOrder_fst, edgeOrder_fst]
    refine congrArg _ (Fin.ext ?_)
    simpa [Fin.coe_divNat] using h
  have h3 : ∀ s, Fintype.card {p // star p = s} = 3 := by
    intro s
    show Fintype.card {p // G.vertex (hal p) = s} = 3
    rw [← hc s]
    unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
    exact Fintype.card_congr (hal.subtypeEquiv fun p ↦ Iff.rfl)
  have hD := W.diagramHyp star (Wiring.capF fin) hm3 ⟨Fintype.card V, by omega⟩ ⟨Fintype.card E, by omega⟩
    hstar hcap (W.wDeg star (Wiring.capF fin) h3 (fun t ↦ card_cap fin t))
  have hF : flowPoly (W.wU star (Wiring.capF fin)) = flowPoly G := W.flowPoly_wU star fin G hst
  have hU : nzCount Kl (cfg (W.wK star (Wiring.capF fin)) (W.wPort star) (fun _ ↦ .U)) = 0 := by
    have h1 := flowPoly_eval_card (cfg (W.wK star (Wiring.capF fin)) (W.wPort star)
      (fun _ ↦ .U)) Kl
    have h2 : (flowPoly G).eval 4 = 0 := by
      obtain ⟨q, hq⟩ := small_dvd G hc hnc
      rw [hq]; simp
    have h4 : (Nat.card Kl : ℤ) = 4 := by simp [Nat.card_eq_fintype_card]
    rw [h4] at h1
    change (flowPoly (W.wU star (Wiring.capF fin))).eval 4 = _ at h1
    rw [hF, h2] at h1
    exact_mod_cast h1.symm
  have := five_dvd_of_diagram _ _ hD hU
  change (5 : ℤ) ∣ (flowPoly (W.wU star (Wiring.capF fin))).eval 0 at this
  rwa [hF] at this

end GraphPuzzles.AK18
