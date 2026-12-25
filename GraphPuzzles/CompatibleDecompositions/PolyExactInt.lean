module

public import GraphPuzzles.CompatibleDecompositions.PolyExact
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

/-!
# Lemma 6.1 for an integer `s`

`poly_exact_trdeg` is Lemma 6.1 for `s ∈ ℕ`.  The paper allows any integer `s`.  For a point
`a ∈ F^σ` with `σ` finite, `trdeg_K K(a)` is a natural number (`trdeg_adjoin_lt_aleph0`), so the
hypothesis can be stated with integers.  A negative `s` is reduced to `s + 1` by shifting the
complex one step to the right (`MatCx.shift1`, with `E^{-1} = 0` placed in degree `0`), which
moves every cohomology group up by one degree.
-/

namespace GraphPuzzles.CompatibleDecompositions

open MvPolynomial Cardinal Matrix

universe u

/-- For finitely many elements `a`, `trdeg_K K(a)` is finite. -/
theorem trdeg_adjoin_lt_aleph0 {σ : Type} [Finite σ] {K : Type u} [Field K] {F : Type u}
    [Field F] [Algebra K F] (a : σ → F) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) < ℵ₀ := by
  classical
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have : Algebra.FiniteType K (Algebra.adjoin K (Set.range a)) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range a)
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have h2 := trdeg_add_eq K (Algebra.adjoin K (Set.range a))
    (A := IntermediateField.adjoin K (Set.range a))
  open scoped IntermediateField.algebraAdjoinAdjoin in
  rw [trdeg_eq_zero (R := Algebra.adjoin K (Set.range a))
    (A := IntermediateField.adjoin K (Set.range a)), add_zero] at h2
  rw [← h2]
  exact trdeg_lt_aleph0_of_finiteType

/-- `trdeg_K K(a)` as a natural number. -/
theorem exists_trdeg_eq_nat {σ : Type} [Finite σ] {K : Type u} [Field K] {F : Type u}
    [Field F] [Algebra K F] (a : σ → F) :
    ∃ t : ℕ, Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) = t :=
  Cardinal.lt_aleph0.mp (trdeg_adjoin_lt_aleph0 a)

namespace MatCx

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The shift `E[1]`: `E[1]^0 = 0` and `E[1]^{j+1} = E^j`. -/
def shift1 (E : MatCx R) : MatCx R where
  d j := match j with
    | 0 => 0
    | j + 1 => E.d j
  δ j := match j with
    | 0 => 0
    | j + 1 => E.δ j
  sq j := match j with
    | 0 => Matrix.mul_zero _
    | j + 1 => E.sq j

theorem mulVec_fin_zero {n : ℕ} (M : Matrix (Fin n) (Fin 0) S) (y : Fin 0 → S) : M *ᵥ y = 0 := by
  funext i; simp [Matrix.mulVec, dotProduct]

theorem shift1_map_exactAt_zero (E : MatCx R) (f : R →+* S) : (E.shift1.map f).ExactAt 0 :=
  fun _ _ ↦ funext fun i ↦ i.elim0

/-- `H^{j+1}(E[1](a)) = H^j(E(a))`. -/
theorem shift1_map_exactAt_succ (E : MatCx R) (f : R →+* S) (j : ℕ) :
    (E.shift1.map f).ExactAt (j + 1) ↔ (E.map f).ExactAt j := by
  cases j with
  | zero =>
    show (∀ z : Fin (E.d 0) → S, (E.δ 0).map f *ᵥ z = 0 →
        ∃ y : Fin 0 → S, ((0 : Matrix (Fin (E.d 0)) (Fin 0) R).map f) *ᵥ y = z) ↔
      ∀ z : Fin (E.d 0) → S, (E.δ 0).map f *ᵥ z = 0 → z = 0
    constructor
    · intro h z hz
      obtain ⟨y, hy⟩ := h z hz
      rw [← hy, mulVec_fin_zero]
    · intro h z hz
      exact ⟨0, by rw [mulVec_fin_zero, h z hz]⟩
  | succ j => exact Iff.rfl

/-- `H^{j+1}(E[1]) = H^j(E)`. -/
theorem shift1_exactAt_succ (E : MatCx R) (j : ℕ) :
    E.shift1.ExactAt (j + 1) ↔ E.ExactAt j := by
  cases j with
  | zero =>
    show (∀ z : Fin (E.d 0) → R, E.δ 0 *ᵥ z = 0 →
        ∃ y : Fin 0 → R, (0 : Matrix (Fin (E.d 0)) (Fin 0) R) *ᵥ y = z) ↔
      ∀ z : Fin (E.d 0) → R, E.δ 0 *ᵥ z = 0 → z = 0
    constructor
    · intro h z hz
      obtain ⟨y, hy⟩ := h z hz
      rw [← hy, mulVec_fin_zero]
    · intro h z hz
      exact ⟨0, by rw [mulVec_fin_zero, h z hz]⟩
  | succ j => exact Iff.rfl

end MatCx

/-- The hypothesis of Lemma 6.1 with an integer `s`: for every extension field `F ⊇ K` and every
point `a ∈ F^σ`, `H^j(E(a)) = 0` for all `j < s + trdeg_K K(a)`. -/
def SpecHypInt {σ : Type} (K : Type u) [Field K] (E : MatCx (MvPolynomial σ K)) (s : ℤ) :
    Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F] (a : σ → F) (t j : ℕ),
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) = t → (j : ℤ) < s + t →
      (E.map (aeval a).toRingHom).ExactAt j

theorem poly_exact_int_nonneg (σ : Type) [Fintype σ] (K : Type u) [Field K]
    (E : MatCx (MvPolynomial σ K)) (n : ℕ) (h : SpecHypInt K E n) :
    ∀ j : ℕ, (j : ℤ) < n + Fintype.card σ → E.ExactAt j := by
  intro j hj
  refine poly_exact_trdeg σ K E n (fun F _ _ a j' hj' ↦ ?_) j (by omega)
  obtain ⟨t, ht⟩ := exists_trdeg_eq_nat (K := K) a
  refine h F a t j' ht ?_
  rw [ht, ← Nat.cast_add, Nat.cast_lt] at hj'
  omega

theorem poly_exact_int_aux (σ : Type) [Fintype σ] (K : Type u) [Field K] (k : ℕ) :
    ∀ (s : ℤ), 0 ≤ s + k → ∀ E : MatCx (MvPolynomial σ K), SpecHypInt K E s →
      ∀ j : ℕ, (j : ℤ) < s + Fintype.card σ → E.ExactAt j := by
  induction k with
  | zero =>
    intro s hs E hE
    lift s to ℕ using (by omega)
    exact poly_exact_int_nonneg σ K E s hE
  | succ k ih =>
    intro s hs E hE j hj
    have hE' : SpecHypInt K E.shift1 (s + 1) := by
      intro F _ _ a t j' ht hj'
      cases j' with
      | zero => exact MatCx.shift1_map_exactAt_zero _ _
      | succ j' =>
        rw [MatCx.shift1_map_exactAt_succ]
        exact hE F a t j' ht (by push_cast at hj'; omega)
    have := ih (s + 1) (by push_cast at hs; omega) E.shift1 hE' (j + 1) (by push_cast; omega)
    rwa [MatCx.shift1_exactAt_succ] at this

/-- **Lemma 6.1** (`lem:poly-exact`) for an integer `s`: if for every extension field
`F ⊇ K` and every `a ∈ F^σ` we have `H^j(E(a)) = 0` for all `j < s + trdeg_K K(a)`, then
`H^j(E) = 0` for all `j < s + |σ|`. -/
theorem poly_exact_int (σ : Type) [Fintype σ] (K : Type u) [Field K]
    (E : MatCx (MvPolynomial σ K)) (s : ℤ) (h : SpecHypInt K E s) :
    ∀ j : ℕ, (j : ℤ) < s + Fintype.card σ → E.ExactAt j :=
  poly_exact_int_aux σ K s.natAbs s (by omega) E h

end GraphPuzzles.CompatibleDecompositions
