module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Exactness over a polynomial ring (Lemma 6.1, `lem:poly-exact`)

A cochain complex `E⁰ → E¹ → ⋯` of finite free modules over `K[x_σ]` is given by ranks and
matrices (`MatCx`).  Its specialisation at a point `a : σ → F` of an extension field `F` is
`E.map (aeval a)`.

The hypothesis of the paper, `H^j(E(a)) = 0` for `j < s + trdeg_K K(a)`, is used in the form
`SpecHyp`: `H^j(E(a)) = 0` for `j < s + |ι|` whenever `a ∘ f` (`f : ι ↪ σ`) is
algebraically independent over `K`.  Since `|ι| ≤ trdeg_K K(a)` for such a subfamily, the
paper's hypothesis implies `SpecHyp` (`specHyp_of_trdeg`), so `poly_exact_trdeg` is the
statement of the paper.  The proof follows the paper: induction on the number of variables,
Step 1 (pass to `K(x_n)` and clear denominators), Step 2 (pass to `K[x_n]/(g)` for an
irreducible `g`), and induction on the factorisation of the denominator.
-/

namespace GraphPuzzles.CompatibleDecompositions

open MvPolynomial Matrix
open scoped Polynomial

universe u

/-- A cochain complex `E⁰ → E¹ → ⋯` of finite free modules over `R`, in chosen bases. -/
structure MatCx (R : Type*) [CommRing R] where
  /-- rank of `E^j` -/
  d : ℕ → ℕ
  /-- the matrix of `δ : E^j → E^{j+1}` -/
  δ : ∀ j, Matrix (Fin (d (j + 1))) (Fin (d j)) R
  sq : ∀ j, δ (j + 1) * δ j = 0

namespace MatCx

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Base change (specialisation) of a complex along a ring homomorphism. -/
abbrev map (E : MatCx R) (f : R →+* S) : MatCx S where
  d := E.d
  δ j := (E.δ j).map f
  sq j := by rw [← Matrix.map_mul, E.sq j, Matrix.map_zero _ f.map_zero]

/-- `H^j(E) = 0`.  In degree `0` this says that `δ⁰` is injective (`E^{-1} = 0`). -/
def ExactAt (E : MatCx R) : ℕ → Prop
  | 0 => ∀ z : Fin (E.d 0) → R, E.δ 0 *ᵥ z = 0 → z = 0
  | j + 1 => ∀ z : Fin (E.d (j + 1)) → R, E.δ (j + 1) *ᵥ z = 0 → ∃ y, E.δ j *ᵥ y = z

theorem map_map (E : MatCx R) (f : R →+* S) (g : S →+* T) :
    (E.map f).map g = E.map (g.comp f) := by
  simp only [map, Matrix.map_map, RingHom.coe_comp]

theorem map_mulVec_comp (E : MatCx R) (f : R →+* S) (k : ℕ) (v : Fin (E.d k) → R) :
    (E.map f).δ k *ᵥ (f ∘ v) = f ∘ (E.δ k *ᵥ v) := by
  funext i
  exact (RingHom.map_mulVec f (E.δ k) v i).symm

theorem comp_zero' (f : R →+* S) {ι : Type*} : f ∘ (0 : ι → R) = 0 :=
  funext fun _ => map_zero f

/-- Exactness descends along a ring homomorphism with a left inverse. -/
theorem exactAt_of_map (E : MatCx R) {f : R →+* S} {g : S →+* R} (hgf : ∀ x, g (f x) = x)
    {j : ℕ} (h : (E.map f).ExactAt j) : E.ExactAt j := by
  have back : ∀ k (v : Fin (E.d k) → S),
      g ∘ ((E.map f).δ k *ᵥ v) = E.δ k *ᵥ (g ∘ v) := by
    intro k v
    funext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro x _
    change g (f (E.δ k i x)) * g (v x) = E.δ k i x * g (v x)
    rw [hgf]
  cases j with
  | zero =>
    intro z hz
    have h0 := h (f ∘ z) (by rw [map_mulVec_comp, hz]; exact comp_zero' f)
    funext i
    have h1 : f (z i) = 0 := congrFun h0 i
    calc z i = g (f (z i)) := (hgf _).symm
      _ = 0 := by rw [h1, map_zero]
  | succ j =>
    intro z hz
    obtain ⟨y, hy⟩ := h (f ∘ z) (by rw [map_mulVec_comp, hz]; exact comp_zero' f)
    refine ⟨g ∘ y, ?_⟩
    rw [← back, hy]
    funext i
    exact hgf (z i)

/-- In degree `0`, exactness descends along an injective ring homomorphism. -/
theorem exactAt_zero_of_injective (E : MatCx R) {f : R →+* S} (hf : Function.Injective f)
    (h : (E.map f).ExactAt 0) : E.ExactAt 0 := by
  intro z hz
  have h0 := h (f ∘ z) (by rw [map_mulVec_comp, hz]; exact comp_zero' f)
  funext i
  have h1 : f (z i) = 0 := congrFun h0 i
  exact hf (h1.trans (map_zero f).symm)

end MatCx

open MatCx

/-- The hypothesis of Lemma 6.1, phrased with algebraically independent subfamilies of the
specialisation point. -/
def SpecHyp {σ : Type} (K : Type u) [Field K] (E : MatCx (MvPolynomial σ K)) (s : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F] (a : σ → F) (ι : Type) [Fintype ι] (f : ι ↪ σ),
    AlgebraicIndependent K (a ∘ f) → ∀ j, j < s + Fintype.card ι →
      (E.map (aeval a).toRingHom).ExactAt j

/-- Clearing denominators in a finite family of polynomials over a fraction field. -/
theorem exists_clear_denominators {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] {α : Type*} {m : ℕ} (y : Fin m → MvPolynomial α L) :
    ∃ f : R, f ≠ 0 ∧ ∃ w : Fin m → MvPolynomial α R,
      ∀ i, MvPolynomial.map (algebraMap R L) (w i) = C (algebraMap R L f) * y i := by
  classical
  obtain ⟨⟨b, hb⟩, hbint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors R) (Finset.univ.biUnion fun i => (y i).coeffs)
  refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
  have key : ∀ i, C (algebraMap R L b) * y i ∈ Set.range (MvPolynomial.map (algebraMap R L)) := by
    intro i
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨n, -, rfl⟩ := hc
    rw [coeff_C_mul]
    by_cases h0 : (y i).coeff n = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨r, hr⟩ := hbint _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, coeff_mem_coeffs n h0⟩)
      exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  choose w hw using key
  exact ⟨w, hw⟩

section transfer

variable {α : Type} (K : Type u) [Field K]

/-- Step 1 of the proof: the hypothesis passes to `K(x_n)` with `s + 1`. -/
theorem specHyp_fraction (E : MatCx (MvPolynomial (Option α) K)) (s : ℕ) (hE : SpecHyp K E s) :
    SpecHyp (FractionRing K[X])
      ((E.map (optionEquivRight K α : MvPolynomial (Option α) K →+* MvPolynomial α K[X])).map
        (MvPolynomial.map (algebraMap K[X] (FractionRing K[X])))) (s + 1) := by
  intro F _ _ a ι _ f ha j hj
  let : Algebra K F :=
    ((algebraMap (FractionRing K[X]) F).comp (algebraMap K (FractionRing K[X]))).toAlgebra
  have : IsScalarTower K (FractionRing K[X]) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set x : F := algebraMap (FractionRing K[X]) F (algebraMap K[X] (FractionRing K[X]) Polynomial.X)
  set b : Option α → F := fun o => o.elim x a
  rw [MatCx.map_map, MatCx.map_map]
  have hb : ((aeval a).toRingHom.comp (MvPolynomial.map (algebraMap K[X] (FractionRing K[X])))).comp
      (optionEquivRight K α : MvPolynomial (Option α) K →+* MvPolynomial α K[X]) =
      (aeval b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, optionEquivRight_C,
        map_C, AlgHom.toRingHom_eq_coe, aeval_C]
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        IsScalarTower.algebraMap_apply K K[X] (FractionRing K[X]), Polynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    · rintro (_ | i)
      · simp [b, x]
      · simp [b]
  rw [hb]
  have hinj : Function.Injective (Sum.elim (Option.some ∘ f) (fun _ : Unit => (none : Option α))) := by
    rintro (i | u) (i' | u') h <;> simp at h
    · rw [h]
    · rfl
  refine hE F b (ι ⊕ Unit) ⟨_, hinj⟩ ?_ j (by rw [Fintype.card_sum, Fintype.card_unit]; omega)
  have hcomp : b ∘ (⟨_, hinj⟩ : ι ⊕ Unit ↪ Option α) = Sum.elim (a ∘ f) (fun _ : Unit => x) := by
    funext o; rcases o with i | u <;> rfl
  rw [hcomp]
  have hxT : Transcendental K x := by
    rw [transcendental_algebraMap_iff (algebraMap (FractionRing K[X]) F).injective,
      transcendental_algebraMap_iff (IsFractionRing.injective K[X] (FractionRing K[X]))]
    exact Polynomial.transcendental_X K
  refine (algebraicIndependent_unique_type_iff.2 hxT).sumElim_of_tower
    (S := FractionRing K[X]) ?_ ha
  rintro _ ⟨u, rfl⟩
  exact ⟨_, rfl⟩

/-- Step 2 of the proof: the hypothesis passes to `K[x_n]/(g)` with the same `s`. -/
theorem specHyp_adjoinRoot (E : MatCx (MvPolynomial (Option α) K)) (s : ℕ) (hE : SpecHyp K E s)
    (g : K[X]) [Fact (Irreducible g)] :
    SpecHyp (AdjoinRoot g)
      ((E.map (optionEquivRight K α : MvPolynomial (Option α) K →+* MvPolynomial α K[X])).map
        (MvPolynomial.map (AdjoinRoot.mk g))) s := by
  intro F _ _ a ι _ f ha j hj
  let : Algebra K F := ((algebraMap (AdjoinRoot g) F).comp (algebraMap K (AdjoinRoot g))).toAlgebra
  have : IsScalarTower K (AdjoinRoot g) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set b : Option α → F := fun o => o.elim (algebraMap (AdjoinRoot g) F (AdjoinRoot.root g)) a
  rw [MatCx.map_map, MatCx.map_map]
  have hb : ((aeval a).toRingHom.comp (MvPolynomial.map (AdjoinRoot.mk g))).comp
      (optionEquivRight K α : MvPolynomial (Option α) K →+* MvPolynomial α K[X]) =
      (aeval b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, optionEquivRight_C,
        map_C, AlgHom.toRingHom_eq_coe, aeval_C, AdjoinRoot.mk_C]
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, AdjoinRoot.algebraMap_eq]
    · rintro (_ | i)
      · simp [b, AdjoinRoot.mk_X]
      · simp [b]
  rw [hb]
  exact hE F b ι (f.trans Function.Embedding.some)
    (ha.restrictScalars (algebraMap K (AdjoinRoot g)).injective) j hj

end transfer

/-- **Lemma 6.1** (`lem:poly-exact`), in the form with algebraically independent subfamilies.
If every specialisation `E(a)` is exact in degrees `j < s + |ι|` whenever `a ∘ f` is
algebraically independent (`f : ι ↪ σ`), then `E` is exact in degrees `j < s + |σ|`. -/
theorem poly_exact (σ : Type) [Fintype σ] : ∀ (K : Type u) [Field K]
    (E : MatCx (MvPolynomial σ K)) (s : ℕ), SpecHyp K E s →
      ∀ j, j < s + Fintype.card σ → E.ExactAt j := by
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (K : Type u) [Field K]
    (E : MatCx (MvPolynomial σ K)) (s : ℕ), SpecHyp K E s →
      ∀ j, j < s + Fintype.card σ → E.ExactAt j) ?_ ?_ ?_ σ
  · intro α β _ e ih K _ E s hE j hj
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h0 := ih K (E.map (rename e.symm).toRingHom) s ?_ j (by rwa [Fintype.card_congr e])
    · exact E.exactAt_of_map (g := (rename e).toRingHom)
        (fun x => by simp [rename_rename]) h0
    · intro F _ _ a ι _ f ha j hj
      rw [MatCx.map_map]
      have : (aeval a).toRingHom.comp (rename (R := K) e.symm).toRingHom =
          (aeval (R := K) (a ∘ e.symm)).toRingHom := by
        apply RingHom.ext; intro p; simp [aeval_rename]
      rw [this]
      exact hE F (a ∘ e.symm) ι (f.trans e.toEmbedding) (by
        have : (a ∘ e.symm) ∘ (f.trans e.toEmbedding) = a ∘ f := by
          funext i; simp
        rwa [this]) j hj
  · intro K _ E s hE j hj
    have h0 := hE K (fun i => i.elim) PEmpty Function.Embedding.ofIsEmpty
      algebraicIndependent_empty_type j (by simpa using hj)
    refine E.exactAt_of_map (g := C) (fun x => ?_) h0
    induction x using MvPolynomial.induction_on with
    | C k => simp
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i _ => exact i.elim
  · intro α _ ih K _ E s hE j hj
    rw [Fintype.card_option] at hj
    set φ : MvPolynomial (Option α) K →+* MvPolynomial α K[X] :=
      (optionEquivRight K α : MvPolynomial (Option α) K →+* MvPolynomial α K[X]) with hφ
    refine E.exactAt_of_map (f := φ)
      (g := ((optionEquivRight K α).symm : MvPolynomial α K[X] →+* MvPolynomial (Option α) K))
      (fun x => (optionEquivRight K α).symm_apply_apply x) ?_
    set E' := E.map φ with hE'
    -- Step 1: pass to `K(x_n)`.
    set ι₁ : MvPolynomial α K[X] →+* MvPolynomial α (FractionRing K[X]) :=
      MvPolynomial.map (algebraMap K[X] (FractionRing K[X])) with hι₁
    have hι₁inj : Function.Injective ι₁ :=
      MvPolynomial.map_injective _ (IsFractionRing.injective K[X] (FractionRing K[X]))
    have h1 := ih (FractionRing K[X]) (E'.map ι₁) (s + 1) (specHyp_fraction K E s hE) j
      (by omega)
    cases j with
    | zero => exact E'.exactAt_zero_of_injective hι₁inj h1
    | succ j =>
    have hCinj : ∀ g : K[X], g ≠ 0 → ∀ x y : Fin (E'.d (j + 1)) → MvPolynomial α K[X],
        (C g : MvPolynomial α K[X]) • x = (C g : MvPolynomial α K[X]) • y → x = y := by
      intro g hg x y hxy
      funext i
      have := congrFun hxy i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ (by simpa using hg) this
    -- Step 2: divide by an irreducible polynomial.
    have step2 : ∀ g : K[X], Irreducible g → ∀ z' : Fin (E'.d (j + 1)) → MvPolynomial α K[X],
        ∀ w, E'.δ j *ᵥ w = (C g : MvPolynomial α K[X]) • z' → ∃ w', E'.δ j *ᵥ w' = z' := by
      intro g hg z' w hw
      have := Fact.mk hg
      set π : MvPolynomial α K[X] →+* MvPolynomial α (AdjoinRoot g) :=
        MvPolynomial.map (AdjoinRoot.mk g) with hπ
      have h2 := ih (AdjoinRoot g) (E'.map π) s (specHyp_adjoinRoot K E s hE g) j (by omega)
      have hπg : π (C g) = 0 := by simp [π, AdjoinRoot.mk_self]
      have hcoc : (E'.map π).δ j *ᵥ (π ∘ w) = 0 := by
        rw [map_mulVec_comp, hw]; funext i
        show π (C g * z' i) = 0
        rw [map_mul, hπg, zero_mul]
      have hker : ∀ v : Fin (E'.d j) → MvPolynomial α K[X], π ∘ v = 0 →
          ∃ q : Fin (E'.d j) → MvPolynomial α K[X], v = (C g : MvPolynomial α K[X]) • q := by
        intro v hv
        have hdvd : ∀ i, C g ∣ v i := by
          intro i
          rw [C_dvd_iff_dvd_coeff]
          intro m
          have := congrArg (fun p : MvPolynomial α (AdjoinRoot g) => p.coeff m) (congrFun hv i)
          simp only [Function.comp_apply, Pi.zero_apply, coeff_map, π, AddMonoidAlgebra.coeff_zero] at this
          exact AdjoinRoot.mk_eq_zero.1 this
        choose q hq using hdvd
        exact ⟨q, funext fun i => by simp [hq i]⟩
      have hg0 : g ≠ 0 := hg.ne_zero
      cases j with
      | zero =>
        obtain ⟨q, hq⟩ := hker w (h2 _ hcoc)
        refine ⟨q, hCinj g hg0 _ _ ?_⟩
        rw [← hw, hq, Matrix.mulVec_smul]
      | succ k =>
        obtain ⟨vb, hvb⟩ := h2 _ hcoc
        have hsurj : Function.Surjective π :=
          MvPolynomial.map_surjective _ AdjoinRoot.mk_surjective
        choose lift hlift using hsurj
        set v : Fin (E'.d k) → MvPolynomial α K[X] := fun i => lift (vb i)
        have hvb' : (E'.map π).δ k *ᵥ (π ∘ v) = π ∘ w := by
          refine Eq.trans ?_ hvb; funext i
          simp only [Matrix.mulVec, dotProduct, Function.comp_apply, v, hlift]
        have hvb'' := hvb'.symm.trans (map_mulVec_comp E' π k v)
        obtain ⟨q, hq⟩ := hker (w - E'.δ k *ᵥ v) (by
          funext i
          have := congrFun hvb'' i
          show π (w i - (E'.δ k *ᵥ v) i) = 0
          simp only [Function.comp_apply] at this
          rw [map_sub, this, sub_self])
        refine ⟨q, hCinj g hg0 _ _ ?_⟩
        have hw' : w = E'.δ k *ᵥ v + (C g : MvPolynomial α K[X]) • q := by rw [← hq]; abel
        rw [← hw, hw', Matrix.mulVec_add, Matrix.mulVec_mulVec, E'.sq k, Matrix.zero_mulVec,
          zero_add, Matrix.mulVec_smul]
    intro z hz
    -- Step 1 gives `f z = δ w` for a nonzero `f ∈ K[x_n]`.
    obtain ⟨y, hy⟩ := h1 (ι₁ ∘ z) (by rw [map_mulVec_comp, hz]; exact comp_zero' _)
    obtain ⟨f, hf0, w, hw⟩ := exists_clear_denominators (R := K[X]) y
    have hfz : E'.δ j *ᵥ w = (C f : MvPolynomial α K[X]) • z := by
      funext i
      apply hι₁inj
      have hy' : ∑ x, ι₁ (E'.δ j i x) * y x = ι₁ (z i) := congrFun hy i
      set c := algebraMap K[X] (FractionRing K[X]) f
      have hw' : ∀ x, ι₁ (w x) = C c * y x := hw
      calc ι₁ ((E'.δ j *ᵥ w) i) = ∑ x, ι₁ (E'.δ j i x) * ι₁ (w x) := by
            simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
        _ = ∑ x, ι₁ (E'.δ j i x) * (C c * y x) := by simp_rw [hw']
        _ = C c * ∑ x, ι₁ (E'.δ j i x) * y x := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        _ = C c * ι₁ (z i) := by rw [hy']
        _ = ι₁ (((C f : MvPolynomial α K[X]) • z) i) := by
            rw [Pi.smul_apply, smul_eq_mul, map_mul, hι₁, map_C]
    -- Induction on the factorisation of `f`.
    have main : ∀ f : K[X], f ≠ 0 → ∀ z' : Fin (E'.d (j + 1)) → MvPolynomial α K[X],
        (∃ w, E'.δ j *ᵥ w = (C f : MvPolynomial α K[X]) • z') → ∃ w, E'.δ j *ᵥ w = z' := by
      intro f
      induction f using WfDvdMonoid.induction_on_irreducible with
      | zero => intro h; exact absurd rfl h
      | unit u hu =>
        intro _ z' ⟨w, hw⟩
        obtain ⟨v, hv⟩ := hu.exists_left_inv
        refine ⟨(C v : MvPolynomial α K[X]) • w, ?_⟩
        rw [Matrix.mulVec_smul, hw, smul_smul, ← map_mul, hv, map_one, one_smul]
      | mul a i ha hi ih' =>
        intro _ z' ⟨w, hw⟩
        apply ih' ha
        apply step2 i hi ((C a : MvPolynomial α K[X]) • z') w
        rw [hw, map_mul, mul_smul]
    exact main f hf0 z ⟨w, hfz⟩

/-- Algebraically independent subfamilies are bounded by the transcendence degree of `K(a)`. -/
theorem card_le_trdeg_adjoin {σ : Type} {K : Type u} [Field K] {F : Type u} [Field F]
    [Algebra K F] (a : σ → F) {ι : Type} [Fintype ι] (f : ι ↪ σ)
    (ha : AlgebraicIndependent K (a ∘ f)) :
    (Fintype.card ι : Cardinal.{u}) ≤
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) := by
  set A := IntermediateField.adjoin K (Set.range a)
  let a' : ι → A := fun i => ⟨a (f i), IntermediateField.subset_adjoin K _ ⟨f i, rfl⟩⟩
  have ha' : AlgebraicIndependent K a' := AlgebraicIndependent.of_comp A.val ha
  have := ha'.lift_cardinalMk_le_trdeg
  simpa [Cardinal.mk_fintype] using this

/-- The hypothesis of the paper implies `SpecHyp`. -/
theorem specHyp_of_trdeg {σ : Type} (K : Type u) [Field K] (E : MatCx (MvPolynomial σ K)) (s : ℕ)
    (h : ∀ (F : Type u) [Field F] [Algebra K F] (a : σ → F) (j : ℕ),
      (j : Cardinal.{u}) < s + Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) →
      (E.map (aeval a).toRingHom).ExactAt j) : SpecHyp K E s := by
  intro F _ _ a ι _ f ha j hj
  apply h F a j
  have hle := card_le_trdeg_adjoin a f ha
  calc (j : Cardinal.{u}) < ((s + Fintype.card ι : ℕ) : Cardinal.{u}) := by exact_mod_cast hj
    _ = s + (Fintype.card ι : Cardinal.{u}) := by push_cast; rfl
    _ ≤ _ := by gcongr

/-- **Lemma 6.1** (`lem:poly-exact`), as stated in the paper: if for every extension field
`F ⊇ K` and every `a ∈ F^σ` we have `H^j(E(a)) = 0` for all `j < s + trdeg_K K(a)`, then
`H^j(E) = 0` for all `j < s + |σ|`. -/
theorem poly_exact_trdeg (σ : Type) [Fintype σ] (K : Type u) [Field K]
    (E : MatCx (MvPolynomial σ K)) (s : ℕ)
    (h : ∀ (F : Type u) [Field F] [Algebra K F] (a : σ → F) (j : ℕ),
      (j : Cardinal.{u}) < s + Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) →
      (E.map (aeval a).toRingHom).ExactAt j) :
    ∀ j, j < s + Fintype.card σ → E.ExactAt j :=
  poly_exact σ K E s (specHyp_of_trdeg K E s h)

end GraphPuzzles.CompatibleDecompositions
