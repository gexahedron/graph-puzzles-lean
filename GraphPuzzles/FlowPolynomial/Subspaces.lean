module

public import GraphPuzzles.FlowPolynomial.Divisibility

@[expose] public section

/-!
# Covering subspaces of the binary cycle space (Corollary 336, second statement)

The three coordinates of a nowhere-zero `F₂³`-flow are elements of the binary cycle space whose
supports cover `E(G)`.  If `G` has no nowhere-zero `F₂²`-flow, they are linearly independent, and
conversely every ordered basis of a `3`-dimensional subspace whose elements together cover `E(G)`
is such a flow.  A `3`-dimensional `F₂`-space has `168` ordered bases, so the number of these
subspaces is `F_G(8) / 168`; for cubic multigraphs with no proper `3`-edge-colouring it is a
multiple of `10`, because `1680 ∣ F_G(8)`.

The count `168` of ordered bases of `F₂³` is a kernel-checked finite computation.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial Module

universe uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E)

/-- A `3`-dimensional subspace of the binary cycle space whose elements together cover `E`. -/
def IsCoveringSubspace (W : Submodule F₂ (E → F₂)) : Prop :=
  W ≤ flowSpace G ∧ finrank F₂ W = 3 ∧ ∀ e, ∃ w ∈ W, w e ≠ 0

/-- Three elements of the cycle space whose supports cover `E`. -/
def IsCoveringTriple (u : Fin 3 → E → F₂) : Prop :=
  (∀ i, u i ∈ flowSpace G) ∧ ∀ e, ∃ i, u i e ≠ 0

theorem color3_ne_zero_iff (x : Color3) : x ≠ 0 ↔ x.1.1 ≠ 0 ∨ x.1.2 ≠ 0 ∨ x.2 ≠ 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  revert a b c; decide

/-- Nowhere-zero `F₂³`-flows are covering triples. -/
def nzFlowTripleEquiv :
    {f : E → Color3 // IsNZFlow G f} ≃ {u : Fin 3 → E → F₂ // IsCoveringTriple G u} where
  toFun f := ⟨![fun e ↦ (f.1 e).1.1, fun e ↦ (f.1 e).1.2, fun e ↦ (f.1 e).2], by
    obtain ⟨hf1, hf2⟩ := (isFlow_prod_iff G f.1).mp f.2.1
    obtain ⟨hf11, hf12⟩ := (isFlow_prod_iff G _).mp hf1
    refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
    · rw [mem_flowSpace]
      fin_cases i
      · exact hf11
      · exact hf12
      · exact hf2
    · rcases (color3_ne_zero_iff _).mp (f.2.2 e) with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩⟩
  invFun u := ⟨fun e ↦ ((u.1 0 e, u.1 1 e), u.1 2 e), by
    refine ⟨(isFlow_prod_iff G _).mpr ⟨(isFlow_prod_iff G _).mpr ⟨?_, ?_⟩, ?_⟩, fun e ↦ ?_⟩
    · exact (mem_flowSpace G _).mp (u.2.1 0)
    · exact (mem_flowSpace G _).mp (u.2.1 1)
    · exact (mem_flowSpace G _).mp (u.2.1 2)
    · rw [color3_ne_zero_iff]
      obtain ⟨i, hi⟩ := u.2.2 e
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)⟩
  left_inv f := by ext1; funext e; rfl
  right_inv u := by
    ext1; funext i e
    fin_cases i <;> rfl

/-- Two elements of the cycle space covering `E` form a nowhere-zero `F₂²`-flow. -/
theorem isNZFlow_pair {a b : E → F₂} (ha : a ∈ flowSpace G) (hb : b ∈ flowSpace G)
    (hab : ∀ e, a e ≠ 0 ∨ b e ≠ 0) : IsNZFlow G (fun e ↦ ((a e, b e) : Color)) := by
  refine ⟨(isFlow_prod_iff G _).mpr ⟨(mem_flowSpace G _).mp ha, (mem_flowSpace G _).mp hb⟩,
    fun e h ↦ ?_⟩
  rcases hab e with h' | h'
  · exact h' (congrArg Prod.fst h)
  · exact h' (congrArg Prod.snd h)

theorem F₂_cases (x : F₂) : x = 0 ∨ x = 1 := by revert x; decide

/-- Without a nowhere-zero `F₂²`-flow, covering triples are linearly independent. -/
theorem IsCoveringTriple.linearIndependent (h4 : nzCount Color G = 0) {u : Fin 3 → E → F₂}
    (hu : IsCoveringTriple G u) : LinearIndependent F₂ u := by
  have hnone : ∀ a b : E → F₂, a ∈ flowSpace G → b ∈ flowSpace G →
      (∀ e, a e ≠ 0 ∨ b e ≠ 0) → False := by
    intro a b ha hb hab
    have hpos : 0 < nzCount Color G := by
      unfold nzCount
      have : Finite {f : E → Color // IsNZFlow G f} := Subtype.finite
      exact Nat.card_pos_iff.mpr ⟨⟨⟨_, isNZFlow_pair G ha hb hab⟩⟩, inferInstance⟩
    omega
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  have hgi : g i = 1 := ((F₂_cases _).resolve_left hi)
  have hpt : ∀ e, g 0 * u 0 e + g 1 * u 1 e + g 2 * u 2 e = 0 := by
    intro e
    have := congrFun hg e
    simpa [Fin.sum_univ_three] using this
  have cov := hu.2
  fin_cases i
  · refine hnone (u 1) (u 2) (hu.1 1) (hu.1 2) fun e ↦ ?_
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := cov e
    have := hpt e
    simp only [Fin.zero_eta] at hgi
    rw [hgi, hc.1, hc.2] at this
    fin_cases j <;> simp_all
  · refine hnone (u 0) (u 2) (hu.1 0) (hu.1 2) fun e ↦ ?_
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := cov e
    have := hpt e
    simp only [Fin.mk_one] at hgi
    rw [hgi, hc.1, hc.2] at this
    fin_cases j <;> simp_all
  · refine hnone (u 0) (u 1) (hu.1 0) (hu.1 1) fun e ↦ ?_
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := cov e
    have := hpt e
    have hgi' : g 2 = 1 := hgi
    rw [hgi', hc.1, hc.2] at this
    fin_cases j <;> simp_all

/-! ### Counting ordered bases -/

set_option maxRecDepth 100000 in
theorem card_independent_triples_F₂ : Fintype.card {u : Fin 3 → Fin 3 → F₂ //
    ∀ g : Fin 3 → F₂, ∑ i, g i • u i = 0 → ∀ i, g i = 0} = 168 := by
  decide +kernel

/-- A `3`-dimensional `F₂`-space has `168` ordered bases. -/
theorem card_independent_triples (W : Type*) [AddCommGroup W] [Module F₂ W] [FiniteDimensional F₂ W]
    (hW : finrank F₂ W = 3) : Nat.card {u : Fin 3 → W // LinearIndependent F₂ u} = 168 := by
  let φ : W ≃ₗ[F₂] (Fin 3 → F₂) := LinearEquiv.ofFinrankEq _ _ (by simp [hW])
  have e : {u : Fin 3 → W // LinearIndependent F₂ u} ≃
      {u : Fin 3 → Fin 3 → F₂ // ∀ g : Fin 3 → F₂, ∑ i, g i • u i = 0 → ∀ i, g i = 0} :=
    { toFun := fun u ↦ ⟨fun i ↦ φ (u.1 i), by
        rw [← Fintype.linearIndependent_iff]
        exact (LinearMap.linearIndependent_iff (φ : W →ₗ[F₂] Fin 3 → F₂)
          (LinearEquiv.ker φ)).mpr u.2⟩
      invFun := fun u ↦ ⟨fun i ↦ φ.symm (u.1 i), by
        have h := Fintype.linearIndependent_iff.mpr u.2
        exact (LinearMap.linearIndependent_iff (φ.symm : (Fin 3 → F₂) →ₗ[F₂] W)
          (LinearEquiv.ker φ.symm)).mpr h⟩
      left_inv := fun u ↦ by ext1; funext i; simp
      right_inv := fun u ↦ by ext1; funext i; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_independent_triples_F₂]

/-! ### The count of covering subspaces -/

instance finite_submodule : Finite (Submodule F₂ (E → F₂)) :=
  Finite.of_injective (fun W : Submodule F₂ (E → F₂) ↦ (W : Set (E → F₂))) SetLike.coe_injective

/-- The span of a covering triple. -/
noncomputable def tripleSpan (h4 : nzCount Color G = 0)
    (u : {u : Fin 3 → E → F₂ // IsCoveringTriple G u}) :
    {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W} :=
  ⟨Submodule.span F₂ (Set.range u.1), by
    refine ⟨Submodule.span_le.mpr ?_, ?_, fun e ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩; exact u.2.1 i
    · rw [finrank_span_eq_card (u.2.linearIndependent G h4), Fintype.card_fin]
    · obtain ⟨i, hi⟩ := u.2.2 e
      exact ⟨u.1 i, Submodule.subset_span ⟨i, rfl⟩, hi⟩⟩

/-- The span of three vectors vanishing at `e` vanishes at `e`. -/
theorem span_apply_eq_zero {u : Fin 3 → E → F₂} {e : E} (h : ∀ i, u i e = 0) :
    ∀ w ∈ Submodule.span F₂ (Set.range u), w e = 0 := by
  intro w hw
  have hle : Submodule.span F₂ (Set.range u) ≤ LinearMap.ker (LinearMap.proj e) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hle hw

/-- The covering triples spanning a fixed covering subspace are its ordered bases. -/
noncomputable def tripleFiberEquiv (h4 : nzCount Color G = 0)
    (W : {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W}) :
    {u // tripleSpan G h4 u = W} ≃ {u : Fin 3 → W.1 // LinearIndependent F₂ u} where
  toFun u := ⟨fun i ↦ ⟨u.1.1 i, by
      have h : (tripleSpan G h4 u.1).1 = W.1 := congrArg Subtype.val u.2
      rw [← h]; exact Submodule.subset_span ⟨i, rfl⟩⟩, by
    have h := u.1.2.linearIndependent G h4
    exact (LinearMap.linearIndependent_iff W.1.subtype (Submodule.ker_subtype _)).mp h⟩
  invFun u := by
    refine ⟨⟨fun i ↦ (u.1 i : E → F₂), fun i ↦ W.2.1 (u.1 i).2, fun e ↦ ?_⟩, ?_⟩
    · by_contra hc
      push Not at hc
      have hli : LinearIndependent F₂ (fun i ↦ (u.1 i : E → F₂)) :=
        (LinearMap.linearIndependent_iff W.1.subtype (Submodule.ker_subtype _)).mpr u.2
      have hspan : Submodule.span F₂ (Set.range fun i ↦ (u.1 i : E → F₂)) = W.1 := by
        apply Submodule.eq_of_le_of_finrank_eq
        · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (u.1 i).2)
        · rw [finrank_span_eq_card hli, Fintype.card_fin, W.2.2.1]
      obtain ⟨w, hw, hwe⟩ := W.2.2.2 e
      rw [← hspan] at hw
      exact hwe (span_apply_eq_zero hc w hw)
    · apply Subtype.ext
      have hli : LinearIndependent F₂ (fun i ↦ (u.1 i : E → F₂)) :=
        (LinearMap.linearIndependent_iff W.1.subtype (Submodule.ker_subtype _)).mpr u.2
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (u.1 i).2)
      · change finrank F₂ (Submodule.span F₂ (Set.range fun i ↦ (u.1 i : E → F₂))) = _
        rw [finrank_span_eq_card hli, Fintype.card_fin, W.2.2.1]
  left_inv u := by ext1; ext1; rfl
  right_inv u := by ext1; funext i; rfl

/-- `F_G(8) = 168 · #(covering subspaces)` when `G` has no nowhere-zero `F₂²`-flow. -/
theorem nzCount_color3_eq_168_mul (h4 : nzCount Color G = 0) :
    nzCount Color3 G = 168 * Nat.card {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W} := by
  classical
  have : Fintype {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W} := Fintype.ofFinite _
  unfold nzCount
  rw [Nat.card_congr ((nzFlowTripleEquiv G).trans (Equiv.sigmaFiberEquiv (tripleSpan G h4)).symm),
    Nat.card_sigma]
  have hfib : ∀ W : {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W},
      Nat.card {u // tripleSpan G h4 u = W} = 168 := by
    intro W
    rw [Nat.card_congr (tripleFiberEquiv G h4 W)]
    exact card_independent_triples W.1 W.2.2.1
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  ring

variable (hc : ∀ v, G.degree v = 3) (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g)
include hc hnc

/-- **Corollary 336**, second statement: `F_G(8) = 168 · N`, where `N` is the number of
`3`-dimensional subspaces of the binary cycle space whose elements together cover `E(G)`. -/
theorem eval_eight_eq_168_mul_card :
    (flowPoly G).eval 8 =
      168 * Nat.card {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W} := by
  rw [flowPoly_eval_eight_eq G hc hnc, nzCount_color3_eq_168_mul G (nzCount_color_eq_zero G hc hnc)]
  push_cast; ring

/-- **Corollary 336**, second statement: the number of covering `3`-dimensional subspaces of the
binary cycle space is a multiple of `10`. -/
theorem ten_dvd_card_coveringSubspaces :
    10 ∣ Nat.card {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W} := by
  have h := dvd_1680_eval_eight G hc hnc
  rw [eval_eight_eq_168_mul_card G hc hnc] at h
  have : (10 : ℤ) ∣ (Nat.card {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W} : ℤ) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by linarith⟩
  exact_mod_cast this

end GraphPuzzles.FlowPolynomial
