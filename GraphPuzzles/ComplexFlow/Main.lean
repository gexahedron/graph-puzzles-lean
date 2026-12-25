module

public import GraphPuzzles.ComplexFlow.Rigid

@[expose] public section

/-!
# Theorem 1.1 (main)

Every nowhere-zero complex flow `f` on the Petersen graph `P` satisfies `rad f ≥ √(7/3)`;
equality is attained by `fopt`; `φ_c(P) = φ_2(P) = 1 + √(7/3)`; and the flows with
`rad f = √(7/3)` form a single orbit under automorphisms of `P` (`EndpointIso petersen petersen`),
positive scalings and orthogonal maps of the plane.
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph

/-! ### Generalities on the ratio -/

section Ratio

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- `f` is obtained from `f₀` by an automorphism of `G`, a positive scaling and an orthogonal map
of the plane. -/
def InOrbit (G : LoopMultigraph V E) (f₀ f : E → ℂ) : Prop :=
  ∃ σ : EndpointIso G G, ∃ c : ℝ, 0 < c ∧ ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ e, f e = c • L (pullIso σ f₀ e)

theorem isVFlow_map' {G : LoopMultigraph V E} {F : Type*} [FunLike F ℂ ℂ]
    [AddMonoidHomClass F ℂ ℂ] (L : F) {f : E → ℂ} (hf : IsVFlow G f) :
    IsVFlow G (fun e => L (f e)) := fun v => by rw [inflowV_map L, hf v, map_zero]

theorem isVFlow_mul {G : LoopMultigraph V E} {f : E → ℂ} (hf : IsVFlow G f) (c : ℂ) :
    IsVFlow G (fun e => c * f e) := isVFlow_map' (AddMonoidHom.mulLeft c) hf

variable [Nonempty E]

omit [Nonempty E] in
theorem le_iSup_norm (f : E → ℂ) (e : E) : ‖f e‖ ≤ ⨆ e, ‖f e‖ :=
  le_ciSup (f := fun e => ‖f e‖) (Finite.bddAbove_range _) e

omit [Nonempty E] in
theorem iInf_norm_le (f : E → ℂ) (e : E) : ⨅ e, ‖f e‖ ≤ ‖f e‖ :=
  ciInf_le (f := fun e => ‖f e‖) (Finite.bddBelow_range _) e

theorem rad_le {f : E → ℂ} {A B : ℝ} (hA : 0 < A) (hmin : ∀ e, A ≤ ‖f e‖)
    (hmax : ∀ e, ‖f e‖ ≤ B) : rad f ≤ B / A := by
  have h1 : (⨆ e, ‖f e‖) ≤ B := ciSup_le hmax
  have h2 : A ≤ ⨅ e, ‖f e‖ := le_ciInf hmin
  have h0 : 0 ≤ ⨆ e, ‖f e‖ := (norm_nonneg _).trans (le_iSup_norm f (Classical.arbitrary E))
  exact div_le_div₀ (h0.trans h1) h1 hA h2

theorem rad_eq {f : E → ℂ} {A B : ℝ} (hmin : ∀ e, A ≤ ‖f e‖) (hA : ∃ e, ‖f e‖ = A)
    (hmax : ∀ e, ‖f e‖ ≤ B) (hB : ∃ e, ‖f e‖ = B) : rad f = B / A := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have h1 : (⨆ e, ‖f e‖) = B :=
    le_antisymm (ciSup_le hmax) (hb ▸ le_iSup_norm f b)
  have h2 : (⨅ e, ‖f e‖) = A := le_antisymm (ha ▸ iInf_norm_le f a) (le_ciInf hmin)
  rw [rad, h1, h2]

/-- Scaling a nowhere-zero edge function so that its shortest value has length `1`. -/
theorem normalise {f : E → ℂ} (hne : ∀ e, f e ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ (∀ e, 1 ≤ ‖((m⁻¹ : ℝ) : ℂ) * f e‖) ∧
      (∀ e, ‖((m⁻¹ : ℝ) : ℂ) * f e‖ ≤ rad f) ∧ ∀ e, f e = (m : ℂ) * (((m⁻¹ : ℝ) : ℂ) * f e) := by
  obtain ⟨e₀, he₀⟩ := exists_eq_ciInf_of_finite (f := fun e => ‖f e‖)
  set m := ⨅ e, ‖f e‖ with hm
  have hm0 : 0 < m := by rw [← he₀]; exact norm_pos_iff.2 (hne e₀)
  have hn : ∀ e, ‖((m⁻¹ : ℝ) : ℂ) * f e‖ = ‖f e‖ / m := fun e => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm0)]; ring
  refine ⟨m, hm0, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [hn, le_div_iff₀ hm0, one_mul]; exact iInf_norm_le f e
  · rw [hn, rad]; exact div_le_div_of_nonneg_right (le_iSup_norm f e) hm0.le
  · have : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm0.ne'
    push_cast; field_simp

end Ratio

/-! ### The Petersen graph -/

/-- **Rigidity for edge flows.** -/
theorem rigid_edge {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) (hN : ∀ e, InR ‖f e‖) :
    ∃ σ : EndpointIso petersen petersen, ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ e, f e = L (pullIso σ fopt e) := by
  obtain ⟨ψ, hψm, L, hL⟩ := rigid (dartFlow_of hf) (normed_of hN)
  have hψ := auts_isAut hψm
  refine ⟨isoOfAut ψ hψ, L, fun e => ?_⟩
  rw [pullIso_isoOfAut, ← hL _ _ (edge_spec e).1, dartOf_edge]

theorem rad_fopt : rad fopt = RR := by
  rw [rad_eq (A := 1) (B := RR) (fun e => (fopt_InR e).1) ⟨0, norm_fopt_zero⟩
    (fun e => (fopt_InR e).2) ⟨2, norm_fopt_two⟩, div_one]

theorem fopt_nz : IsVFlow petersen fopt ∧ (∀ e, fopt e ≠ 0) ∧ rad fopt = RR :=
  ⟨isVFlow_fopt, fopt_ne, rad_fopt⟩

/-- A normalised flow whose ratio is at most `R` is in the orbit of `fopt`. -/
theorem orbit_of_le {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) (hne : ∀ e, f e ≠ 0)
    (hr : rad f ≤ RR) : InOrbit petersen fopt f := by
  obtain ⟨m, hm, h1, h2, h3⟩ := normalise hne
  obtain ⟨σ, L, hL⟩ := rigid_edge (isVFlow_mul hf _) (fun e => ⟨h1 e, (h2 e).trans hr⟩)
  refine ⟨σ, m, hm, L, fun e => ?_⟩
  rw [h3 e, hL e, Complex.real_smul]

theorem norm_orbit {f : Fin 15 → ℂ} {σ : EndpointIso petersen petersen} {c : ℝ} (hc : 0 < c)
    {L : ℂ ≃ₗᵢ[ℝ] ℂ} (h : ∀ e, f e = c • L (pullIso σ fopt e)) (e : Fin 15) :
    ‖f e‖ = c * ‖fopt (σ.edgeEquiv e)‖ := by
  rw [h e, norm_smul, LinearIsometryEquiv.norm_map, norm_pullIso, Real.norm_eq_abs, abs_of_pos hc]

/-- **Theorem 1.1, lower bound.** -/
theorem rad_ge {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) (hne : ∀ e, f e ≠ 0) :
    RR ≤ rad f := by
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, c, hc, L, h⟩ := orbit_of_le hf hne hlt.le
  have hn := norm_orbit hc h
  have hr := rad_eq (A := c * 1) (B := c * RR) (f := f)
    (fun e => by rw [hn]; exact mul_le_mul_of_nonneg_left (fopt_InR _).1 hc.le)
    ⟨σ.edgeEquiv.symm 0, by rw [hn, Equiv.apply_symm_apply, norm_fopt_zero]⟩
    (fun e => by rw [hn]; exact mul_le_mul_of_nonneg_left (fopt_InR _).2 hc.le)
    ⟨σ.edgeEquiv.symm 2, by rw [hn, Equiv.apply_symm_apply, norm_fopt_two]⟩
  rw [hr, mul_div_mul_left _ _ hc.ne', div_one] at hlt
  exact lt_irrefl _ hlt

/-- **Theorem 1.1, the optimal flows form one orbit.** -/
theorem optimal_iff (f : Fin 15 → ℂ) :
    (IsVFlow petersen f ∧ (∀ e, f e ≠ 0) ∧ rad f = RR) ↔ InOrbit petersen fopt f := by
  constructor
  · rintro ⟨hf, hne, hr⟩
    exact orbit_of_le hf hne hr.le
  · rintro ⟨σ, c, hc, L, h⟩
    have hn := norm_orbit hc h
    refine ⟨?_, fun e => ?_, ?_⟩
    · have hfl : IsVFlow petersen (fun e => (c : ℂ) * L (pullIso σ fopt e)) :=
        isVFlow_mul (isVFlow_map' L (isVFlow_pullIso σ isVFlow_fopt)) _
      have hfe : f = fun e => (c : ℂ) * L (pullIso σ fopt e) := by
        funext e; rw [h e, Complex.real_smul]
      rw [hfe]; exact hfl
    · rw [← norm_pos_iff, hn]
      exact mul_pos hc (norm_pos_iff.2 (fopt_ne _))
    · rw [rad_eq (A := c * 1) (B := c * RR) (f := f)
        (fun e => by rw [hn]; exact mul_le_mul_of_nonneg_left (fopt_InR _).1 hc.le)
        ⟨σ.edgeEquiv.symm 0, by rw [hn, Equiv.apply_symm_apply, norm_fopt_zero]⟩
        (fun e => by rw [hn]; exact mul_le_mul_of_nonneg_left (fopt_InR _).2 hc.le)
        ⟨σ.edgeEquiv.symm 2, by rw [hn, Equiv.apply_symm_apply, norm_fopt_two]⟩,
        mul_div_mul_left _ _ hc.ne', div_one]

/-- **Theorem 1.1, `φ_c(P) = 1 + √(7/3)`.** The infimum is attained by `fopt`. -/
theorem phiC_isLeast : IsLeast {r : ℝ | ∃ f : Fin 15 → ℂ, IsRFlow petersen r f} (1 + RR) := by
  refine ⟨⟨fopt, isVFlow_fopt, fun e => ⟨(fopt_InR e).1, by linarith [(fopt_InR e).2]⟩⟩, ?_⟩
  rintro r ⟨f, hf, hb⟩
  have hne : ∀ e, f e ≠ 0 := fun e h => by have := (hb e).1; rw [h, norm_zero] at this; linarith
  have h1 := rad_ge hf hne
  have h2 := rad_le one_pos (fun e => (hb e).1) (fun e => (hb e).2)
  rw [div_one] at h2
  linarith

theorem phiC_petersen : phiC petersen = 1 + RR := phiC_isLeast.csInf_eq

theorem phiD_two_petersen : phiD 2 petersen = 1 + RR := by
  rw [phiD_two, phiC_petersen]

end GraphPuzzles.ComplexFlow
