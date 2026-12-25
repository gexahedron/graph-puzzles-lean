module

public import GraphPuzzles.ComplexFlow.CycleMain
public import GraphPuzzles.ComplexFlow.Optimal

@[expose] public section

/-!
# Rigidity: every normalised flow on the Petersen graph is optimal

Combining Lemma 2.1 (`cycle_lemma`), the polygon (`polyConf_of`), Lemma 3.1 (`arcData`),
Lemma 3.2 (`balance`) and the equality analysis of §5 (`case_one`, `case_two`): every dart flow
with all lengths in `[1, R]` is obtained from `fopt` by an automorphism of the Petersen graph and
an orthogonal map of the plane.
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph ComplexConjugate

theorem polyFlow_eq {X Y Z : Fin 3 → ℂ} {x z : ℂ} (hY : ∀ i, Y (i + 1) = om * Y i)
    (hX : ∀ i, X i = Y i * x) (hZ : ∀ i, Z i = Y i * z) (e : Fin 15) :
    polyFlow X Y Z e = Y 0 / 7 * polyFlow (fun i => oY i * x) oY (fun i => oY i * z) e := by
  have h1 : Y 1 = om * Y 0 := hY 0
  have h2 : Y 2 = om * (om * Y 0) := by rw [← h1]; exact hY 1
  fin_cases e <;> simp [polyFlow, hX, hZ, h1, h2, oY] <;> ring

theorem dartOf_mul (c : ℂ) (f : Fin 15 → ℂ) (x y : Fin 10) :
    dartOf (fun e => c * f e) x y = c * dartOf f x y := by
  unfold dartOf; split_ifs <;> ring

theorem dartOf_pullIso {ψ : Fin 10 → Fin 10} (hψ : IsAut ψ) (g : Fin 15 → ℂ) {x y : Fin 10}
    (hxy : adjB x y = true) :
    dartOf (pullIso (isoOfAut ψ hψ) g) x y = dartOf g (ψ x) (ψ y) := by
  rcases eix_spec x y hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [dartOf, h1, ite_eq_left rfl, pullIso_isoOfAut, h2, h3]
  · rw [dartOf, h1, ite_eq_right (by decide), pullIso_isoOfAut, h2, h3,
      dartOf_anti g (by rw [hψ.2]; exact hxy), neg_neg]

/-- Multiplication by a unit complex number, as a linear isometry of the plane. -/
noncomputable def mulLIE (ζ : ℂ) (h : ‖ζ‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ζ * z
  invFun z := ζ⁻¹ * z
  map_add' := mul_add ζ
  map_smul' c z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by
    have : ζ ≠ 0 := by rintro rfl; simp at h
    simp only; field_simp
  right_inv z := by
    have : ζ ≠ 0 := by rintro rfl; simp at h
    simp only; field_simp
  norm_map' z := by simp [h]

theorem mulLIE_apply (ζ : ℂ) (h : ‖ζ‖ = 1) (z : ℂ) : mulLIE ζ h z = ζ * z := rfl

theorem norm_one_add_om : ‖1 + om‖ = 1 := by
  have := normSq_ab 1 1
  push_cast at this
  rw [one_mul] at this
  rw [Complex.norm_def, this]; norm_num

/-- The polygon flow `G` is a rotation of `fopt`, or a rotation of the conjugate of `fopt ∘ ρ`. -/
theorem rigid_poly {G : Fin 10 → Fin 10 → ℂ} (hG : DartFlow G) (hN : Normed G)
    (hpos : ∀ t ∈ stdTriples, 0 < turn G t.1 t.2.1 t.2.2) (hsum : cycSum G nineC = 2 * Real.pi) :
    ∃ ψ, (ψ = id ∨ ψ = rhoA) ∧ ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ x y, adjB x y = true →
      G x y = L (dartOf fopt (ψ x) (ψ y)) := by
  have P := polyConf_of hG hN hpos hsum
  obtain ⟨hh1, hc⟩ := balance gg_props P.arcData
  have hR := RR_pos
  have hRc : (RR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  rcases hc with hc | hc
  · obtain ⟨hn, hrel⟩ := P.case_one hh1 hc
    set ζ : ℂ := polyY G 0 / RR with hζ
    have hζn : ‖ζ‖ = 1 := by
      rw [hζ, norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_self hR.ne']
    refine ⟨id, Or.inl rfl, mulLIE ζ hζn, ?_⟩
    have he : ∀ e, G (pE e 0) (pE e 1) = mulLIE ζ hζn (fopt e) := by
      intro e
      rw [dart_polyFlow hG, polyFlow_eq (fun i => (hrel i).1) (fun i => (hrel i).2.1)
        (fun i => (hrel i).2.2), mulLIE_apply, fopt]
      change polyY G 0 / 7 * f7 e = ζ * (((RR / 7 : ℝ) : ℂ) * f7 e)
      rw [hζ]
      push_cast
      field_simp
    intro x y hxy
    exact dart_eq_of_edges hG (fun z => map_neg _ z) he x y hxy
  · obtain ⟨hn, hrel⟩ := P.case_two hh1 hc
    set ζ : ℂ := polyY G 0 / RR * (1 + om) with hζ
    have hζn : ‖ζ‖ = 1 := by
      rw [hζ, norm_mul, norm_one_add_om, norm_div, hn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, div_self hR.ne', one_mul]
    set L : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (mulLIE ζ hζn) with hL
    have hLapp : ∀ z, L z = ζ * conj z := fun z => by
      rw [hL, LinearIsometryEquiv.trans_apply, mulLIE_apply, Complex.conjLIE_apply]
    refine ⟨rhoA, Or.inr rfl, L, ?_⟩
    have he : ∀ e, G (pE e 0) (pE e 1) = L (pullIso (isoOfAut rhoA rhoA_aut) fopt e) := by
      intro e
      rw [dart_polyFlow hG, polyFlow_eq (fun i => (hrel i).1) (fun i => (hrel i).2.1)
        (fun i => (hrel i).2.2), hLapp, pullIso_isoOfAut]
      change polyY G 0 / 7 * f7' e = _
      rw [f7'_eq, show fopt = fun e => ((RR / 7 : ℝ) : ℂ) * f7 e from rfl, dartOf_mul, map_mul,
        Complex.conj_ofReal, hζ]
      push_cast
      field_simp
    intro x y hxy
    rw [dart_eq_of_edges hG (fun z => map_neg _ z) he x y hxy, dartOf_pullIso rhoA_aut fopt hxy]

/-- Inverses in the list of automorphisms (kernel check). -/
def autsInvB : Bool :=
  auts.all fun φ => auts.any fun φ' => (List.finRange 10).all fun x => φ' (φ x) == x

theorem autsInvB_eq : autsInvB = true := by decide +kernel

/-- Composition with the reversal `ρ` in the list of automorphisms (kernel check). -/
def autsRhoB : Bool :=
  auts.all fun φ => auts.any fun φ' => (List.finRange 10).all fun x => φ' x == rhoA (φ x)

theorem autsRhoB_eq : autsRhoB = true := by decide +kernel

theorem auts_inv {φ : Fin 10 → Fin 10} (h : φ ∈ auts) : ∃ φ' ∈ auts, ∀ x, φ' (φ x) = x := by
  have := List.all_eq_true.1 autsInvB_eq φ h
  obtain ⟨φ', h', h2⟩ := List.any_eq_true.1 this
  refine ⟨φ', h', fun x => ?_⟩
  have := List.all_eq_true.1 h2 x (List.mem_finRange x)
  simpa using this

theorem auts_rho {φ : Fin 10 → Fin 10} (h : φ ∈ auts) : rhoA ∘ φ ∈ auts := by
  have := List.all_eq_true.1 autsRhoB_eq φ h
  obtain ⟨φ', h', h2⟩ := List.any_eq_true.1 this
  have e : φ' = rhoA ∘ φ := funext fun x => by
    have := List.all_eq_true.1 h2 x (List.mem_finRange x)
    simpa using this
  rw [← e]; exact h'

/-- **Rigidity.** Every dart flow on the Petersen graph with lengths in `[1, R]` is obtained from
`fopt` by an automorphism and an orthogonal map of the plane. -/
theorem rigid {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (hN : Normed F) :
    ∃ ψ ∈ auts, ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ x y, adjB x y = true →
      F x y = L (dartOf fopt (ψ x) (ψ y)) := by
  obtain ⟨φ, hφm, hpos, hsum, -⟩ := cycle_lemma hF hN
  have hφ := auts_isAut hφm
  obtain ⟨ψ, hψ, L, hL⟩ := rigid_poly (hF.pull hφ) (hN.pull hφ) hpos hsum
  obtain ⟨φ', hφ'm, hφ'⟩ := auts_inv hφm
  have hinv : ∀ y, φ (φ' y) = y := fun y => by
    obtain ⟨x, rfl⟩ := hφ.bijective.2 y
    rw [hφ']
  refine ⟨ψ ∘ φ', ?_, L, fun x y hxy => ?_⟩
  · rcases hψ with rfl | rfl
    · exact hφ'm
    · exact auts_rho hφ'm
  · have h := hL (φ' x) (φ' y) (by rw [← hφ.2, hinv, hinv]; exact hxy)
    simp only [pullF, hinv] at h
    exact h

end GraphPuzzles.ComplexFlow
