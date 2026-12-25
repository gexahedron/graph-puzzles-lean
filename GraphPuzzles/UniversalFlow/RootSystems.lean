module

public import GraphPuzzles.UniversalFlow.E6
public import GraphPuzzles.UniversalFlow.Covers
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The root systems `Φ₇` (type `E₇`), `P12` (type `A₃`) and `P40` (type `D₅`)

Last paragraphs of Section 5 of the paper.

* `Φ₇ ⊂ ℝ⁷` is the set of unit vectors of the lattice `Λ` of vectors `u ∈ ½ℤ⁷` such that `2u`
  reduces modulo `2` to an element of the code `𝒞` (`InLat7`). As in the paper, a unit vector
  of `Λ` is `±eᵢ` or has four coordinates `±½` at the support of a non-zero code word
  (`mem_roots7_iff`), so `|Φ₇| = 14 + 7 · 16 = 126`; the lattice is even on `𝒞`
  (`two_dvd_dot7`), so `Φ₇` is closed under its reflections. `Φ₇` has a base whose Cartan
  matrix is Mathlib's `CartanMatrix.E 7` and in which every root has integer coefficients of one
  sign (`hasBaseOfCartan_E7`), as `𝒫 ∪ 𝒫₀` has one with `CartanMatrix.E 6` (`E6.lean`). This
  replaces the classification argument of the paper, as for `E₆`.
* `P112` (the `112` vectors of the Introduction: four coordinates `±½` and three `0`, with one of
  the seven supports given by the symmetric differences of the non-empty subfamilies of
  `(A, B, C)`, in the order `A, B, A △ B, C, C △ A, C △ B, C △ A △ B`) is the set of roots of
  `Φ₇` outside `ℤ⁷` (`P112_eq`).
* `Φ₆ = Φ₇ ∩ W` and `ι(Φ₆) = 𝒫 ∪ 𝒫₀` (`iota_image_Phi6`), where `ι` is the isometry of `W` onto
  `ℝ⁶` of Section 3 (`inner_iota`).
* `P12` and `P40` (Covers.lean) are root systems with bases of Cartan matrices
  `CartanMatrix.A 3` (the `3 × 3` matrix of type `A₃`) and `CartanMatrix.D 5` (type `D₅`).

All finite checks are by `decide +kernel`.
-/

namespace GraphPuzzles.UniversalFlow

open scoped BigOperators RealInnerProductSpace

/-! ### Bases with a prescribed Cartan matrix -/

/-- `Φ` has a base with Cartan matrix `C`: `n` linearly independent roots `bᵢ` with
`2⟨bᵢ, bⱼ⟩ / ⟨bⱼ, bⱼ⟩ = C i j`, such that every root is an integer combination of them with all
coefficients `≥ 0` or all `≤ 0`. -/
def HasBaseOfCartan {n : ℕ} (Φ : Finset (EuclideanSpace ℝ (Fin n)))
    (C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ b : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, b i ∈ Φ) ∧ LinearIndependent ℝ b ∧
    (∀ i j, 2 * ⟪b i, b j⟫ / ⟪b j, b j⟫ = C i j) ∧
    ∀ r ∈ Φ, ∃ k : Fin n → ℤ, r = ∑ i, (k i : ℝ) • b i ∧ ((∀ i, 0 ≤ k i) ∨ ∀ i, k i ≤ 0)

/-- The type-`E₆` statement of `E6.lean` is the case `C = (CartanMatrix.E 6)`. -/
theorem hasBaseOfTypeE6_iff (Φ : Finset (EuclideanSpace ℝ (Fin 6))) :
    HasBaseOfTypeE6 Φ ↔ HasBaseOfCartan Φ (CartanMatrix.E 6) := Iff.rfl

section General

variable {n : ℕ}

/-- The matrix with rows `y i`. -/
def rowMat (y : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ y i j

theorem det_sq_rowMat (y : Fin n → EuclideanSpace ℝ (Fin n)) :
    (rowMat y).det ^ 2 = (Matrix.of fun i j ↦ ⟪y i, y j⟫).det := by
  have h : rowMat y * (rowMat y).transpose = Matrix.of fun i j ↦ ⟪y i, y j⟫ := by
    ext i j
    simp only [rowMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [← h, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Vectors with an invertible Gram matrix are linearly independent. -/
theorem linearIndependent_of_gram (y : Fin n → EuclideanSpace ℝ (Fin n))
    (h : (Matrix.of fun i j ↦ ⟪y i, y j⟫).det ≠ 0) : LinearIndependent ℝ y := by
  have hdet : (rowMat y).det ≠ 0 := by
    intro h0
    apply h
    rw [← det_sq_rowMat, h0]
    ring
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap hrows

theorem det_ne_zero_of_mul_eq_smul {C A : Matrix (Fin n) (Fin n) ℤ} {d : ℤ} (hd : d ≠ 0)
    (h : C * A = d • 1) : C.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ hd this.symm

theorem cvec_sum {s : ℝ} (k : Fin n → ℤ) (b : Fin n → Fin n → ℤ) :
    cvec s (∑ i, k i • b i) = ∑ i, (k i : ℝ) • cvec s (b i) := by
  have := map_sum (cvecHom n s) (fun i ↦ k i • b i) Finset.univ
  simp only [cvecHom_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show cvec s (k i • b i) = cvecHom n s (k i • b i) from rfl, map_zsmul, cvecHom_apply,
    Int.cast_smul_eq_zsmul]

/-- **Bases from codes.** If the integer vectors `bᵢ ∈ R` satisfy `2 bᵢ · bⱼ = N Cᵢⱼ` with
`bᵢ · bᵢ = N`, the matrix `C` is invertible over `ℚ`, and every code of `R` is an integer
combination of the `bᵢ` with coefficients of one sign, then the vectors `cvec s r` (`r ∈ R`)
have a base with Cartan matrix `C`. -/
theorem hasBaseOfCartan_of_codes {s : ℝ} (hs : s ≠ 0) (R : Finset (Fin n → ℤ))
    (C : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → Fin n → ℤ) (hb : ∀ i, b i ∈ R) (N : ℤ)
    (hN : N ≠ 0) (hbb : ∀ i, dot (b i) (b i) = N) (hC : ∀ i j, 2 * dot (b i) (b j) = N * C i j)
    (Cadj : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0) (hCadj : C * Cadj = d • 1)
    (coeff : (Fin n → ℤ) → Fin n → ℤ)
    (hexp : ∀ c ∈ R, (∑ i, coeff c i • b i = c) ∧ ((∀ i, 0 ≤ coeff c i) ∨ ∀ i, coeff c i ≤ 0)) :
    HasBaseOfCartan (R.image (cvec s)) C := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  refine ⟨fun i ↦ cvec s (b i), fun i ↦ Finset.mem_image.mpr ⟨_, hb i, rfl⟩, ?_, ?_, ?_⟩
  · apply linearIndependent_of_gram
    have hG : (Matrix.of fun i j ↦ ⟪cvec s (b i), cvec s (b j)⟫) =
        ((N : ℝ) / (2 * s ^ 2)) • (Int.castRingHom ℝ).mapMatrix C := by
      ext i j
      have h := hC i j
      have h' : (2 : ℝ) * (dot (b i) (b j) : ℝ) = (N : ℝ) * (C i j : ℝ) := by exact_mod_cast h
      simp only [Matrix.of_apply, inner_cvec, Matrix.smul_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, eq_intCast, smul_eq_mul]
      field_simp
      linear_combination h'
    rw [hG, Matrix.det_smul, ← RingHom.map_det]
    refine mul_ne_zero (pow_ne_zero _ (div_ne_zero hNR (mul_ne_zero two_ne_zero hs2))) ?_
    simp only [eq_intCast, ne_eq, Int.cast_eq_zero]
    exact det_ne_zero_of_mul_eq_smul hd hCadj
  · intro i j
    rw [inner_cvec, inner_cvec, hbb j]
    have h' : (2 : ℝ) * (dot (b i) (b j) : ℝ) = (N : ℝ) * (C i j : ℝ) := by exact_mod_cast hC i j
    field_simp
    linear_combination h'
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨coeff c, ?_, (hexp c hc).2⟩
    conv_lhs => rw [← (hexp c hc).1]
    exact cvec_sum _ _

/-- **Root systems from codes.** If `R` consists of integer vectors of square norm `N = s²`,
with `N ∣ 2 c · d` and `d - (2 c · d / N) c ∈ R` for `c, d ∈ R`, and the vectors `cvec s r` have a
base, then they form a root system in the sense of the paper. -/
theorem isRootSystem_of_codes {s : ℝ} (hs : 0 < s) (N : ℕ) (hN : s ^ 2 = N) (hN0 : 0 < N)
    (R : Finset (Fin n → ℤ)) (hnorm : ∀ c ∈ R, dot c c = N)
    (hint : ∀ c ∈ R, ∀ d ∈ R, (N : ℤ) ∣ 2 * dot c d)
    (hrefl : ∀ c ∈ R, ∀ d ∈ R, d - (2 * dot c d / N) • c ∈ R)
    {C : Matrix (Fin n) (Fin n) ℤ} (hbase : HasBaseOfCartan (R.image (cvec s)) C) :
    IsRootSystem (R.image (cvec s)) := by
  obtain ⟨b, hb, hli, -, -⟩ := hbase
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  refine ⟨fun r hr ↦ ?_, ?_, fun r hr u hu ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    exact norm_cvec_eq_one hs hN (by rw [hnorm c hc])
  · have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
    rw [eq_top_iff, ← hspan]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.mpr (hb i)
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    have hk : 2 * dot c d = N * (2 * dot c d / N) := (Int.mul_ediv_cancel' (hint c hc d hd)).symm
    have h2 : 2 * ⟪cvec s c, cvec s d⟫ = ((2 * dot c d / N : ℤ) : ℝ) := by
      rw [inner_cvec, hN]
      have : ((2 * dot c d : ℤ) : ℝ) = (N : ℝ) * ((2 * dot c d / N : ℤ) : ℝ) := by
        exact_mod_cast hk
      push_cast at this
      field_simp
      linear_combination this
    refine ⟨⟨_, h2⟩, ?_⟩
    rw [h2]
    have : cvec s d - ((2 * dot c d / N : ℤ) : ℝ) • cvec s c =
        cvec s (d - (2 * dot c d / N) • c) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, cvec_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Int.cast_sub, Int.cast_mul]
      ring
    rw [this]
    exact Finset.mem_image.mpr ⟨_, hrefl c hc d hd, rfl⟩

theorem mem_suppCodes {k m : ℕ} {c : Fin k → ℤ} :
    c ∈ suppCodes k m ↔ (∀ i, c i ∈ trit) ∧ dot c c = m := by
  simp [suppCodes, Fintype.mem_piFinset]

/-- The coefficients `(c · A)ᵢ / D` of `c` in a base with inverse matrix `A / D`. -/
def coeffOf (A : Matrix (Fin n) (Fin n) ℤ) (D : ℤ) (c : Fin n → ℤ) (i : Fin n) : ℤ :=
  (∑ j, c j * A j i) / D

end General

/-! ### `P12` and `P40`: types `A₃` and `D₅` -/

/-- A base of the twelve codes `±eᵢ ± eⱼ` of `ℤ³`. -/
def baseA3 : Fin 3 → Fin 3 → ℤ := ![![0, -1, -1], ![-1, 0, 1], ![0, 1, -1]]

/-- Twice the inverse of the matrix with rows `baseA3`. -/
def invA3 : Matrix (Fin 3) (Fin 3) ℤ := !![-1, -2, -1; -1, 0, 1; -1, 0, -1]

def adjCartanA3 : Matrix (Fin 3) (Fin 3) ℤ := !![3, 2, 1; 2, 4, 2; 1, 2, 3]

theorem reflect_check_3 : ∀ c ∈ suppCodes 3 2, ∀ d ∈ suppCodes 3 2,
    (∀ i, (d - (2 * dot c d / (2 : ℕ)) • c) i ∈ trit) ∧
      dot (d - (2 * dot c d / (2 : ℕ)) • c) (d - (2 * dot c d / (2 : ℕ)) • c) = 2 := by
  decide +kernel

theorem base_check_A3 : (∀ i, baseA3 i ∈ suppCodes 3 2) ∧ (∀ i, dot (baseA3 i) (baseA3 i) = 2) ∧
    (∀ i j, 2 * dot (baseA3 i) (baseA3 j) = 2 * CartanMatrix.A 3 i j) ∧
    CartanMatrix.A 3 * adjCartanA3 = (4 : ℤ) • 1 ∧
    ∀ c ∈ suppCodes 3 2, (∑ i, coeffOf invA3 2 c i • baseA3 i = c) ∧
      ((∀ i, 0 ≤ coeffOf invA3 2 c i) ∨ ∀ i, coeffOf invA3 2 c i ≤ 0) := by
  decide +kernel

/-- **Section 5, last paragraph.** The `12` vectors of `ℝ³` with two coordinates `±1/√2` have a
base with Cartan matrix `CartanMatrix.A 3`, the `3 × 3` Cartan matrix of type `A₃`. -/
theorem hasBaseOfCartan_P12 : HasBaseOfCartan P12 (CartanMatrix.A 3) :=
  hasBaseOfCartan_of_codes sqrt2_ne_zero _ _ baseA3 base_check_A3.1 2 two_ne_zero
    base_check_A3.2.1 base_check_A3.2.2.1 adjCartanA3 4 (by norm_num) base_check_A3.2.2.2.1
    (coeffOf invA3 2) base_check_A3.2.2.2.2

/-- **Section 5, last paragraph.** The `12` vectors form a root system (of type `A₃`). -/
theorem isRootSystem_P12 : IsRootSystem P12 :=
  isRootSystem_of_codes (by positivity) 2 sqrt2_sq (by norm_num) _
    (fun c hc ↦ (mem_suppCodes.mp hc).2) (fun c _ d _ ↦ ⟨dot c d, by push_cast; ring⟩)
    (fun c hc d hd ↦ mem_suppCodes.mpr (reflect_check_3 c hc d hd)) hasBaseOfCartan_P12

/-- A base of the forty codes `±eᵢ ± eⱼ` of `ℤ⁵`. The two short arms have indices
`0` and `1`, as in Mathlib's `CartanMatrix.D 5`. -/
def baseD5 : Fin 5 → Fin 5 → ℤ :=
  ![![-1, 0, 0, 1, 0], ![-1, 0, 0, -1, 0], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, -1],
    ![0, -1, -1, 0, 0]]

/-- Twice the inverse of the matrix with rows `baseD5`. -/
def invD5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, -1, 0, 0, 0; 1, 1, 2, 2, 0; -1, -1, -2, -2, -2; 1, -1, 0, 0, 0; 1, 1, 2, 0, 0]

def adjCartanD5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![5, 3, 6, 4, 2; 3, 5, 6, 4, 2; 6, 6, 12, 8, 4; 4, 4, 8, 8, 4; 2, 2, 4, 4, 4]

theorem reflect_check_5 : ∀ c ∈ suppCodes 5 2, ∀ d ∈ suppCodes 5 2,
    (∀ i, (d - (2 * dot c d / (2 : ℕ)) • c) i ∈ trit) ∧
      dot (d - (2 * dot c d / (2 : ℕ)) • c) (d - (2 * dot c d / (2 : ℕ)) • c) = 2 := by
  decide +kernel

theorem base_check_D5 : (∀ i, baseD5 i ∈ suppCodes 5 2) ∧ (∀ i, dot (baseD5 i) (baseD5 i) = 2) ∧
    (∀ i j, 2 * dot (baseD5 i) (baseD5 j) = 2 * CartanMatrix.D 5 i j) ∧
    CartanMatrix.D 5 * adjCartanD5 = (4 : ℤ) • 1 ∧
    ∀ c ∈ suppCodes 5 2, (∑ i, coeffOf invD5 2 c i • baseD5 i = c) ∧
      ((∀ i, 0 ≤ coeffOf invD5 2 c i) ∨ ∀ i, coeffOf invD5 2 c i ≤ 0) := by
  decide +kernel

/-- **Section 5, last paragraph.** The `40` vectors of `ℝ⁵` with two coordinates `±1/√2` have a
base with Cartan matrix `CartanMatrix.D 5` (type `D₅`). -/
theorem hasBaseOfCartan_P40 : HasBaseOfCartan P40 (CartanMatrix.D 5) :=
  hasBaseOfCartan_of_codes sqrt2_ne_zero _ _ baseD5 base_check_D5.1 2 two_ne_zero
    base_check_D5.2.1 base_check_D5.2.2.1 adjCartanD5 4 (by norm_num) base_check_D5.2.2.2.1
    (coeffOf invD5 2) base_check_D5.2.2.2.2

/-- **Section 5, last paragraph.** The `40` vectors form a root system (of type `D₅`). -/
theorem isRootSystem_P40 : IsRootSystem P40 :=
  isRootSystem_of_codes (by positivity) 2 sqrt2_sq (by norm_num) _
    (fun c hc ↦ (mem_suppCodes.mp hc).2) (fun c _ d _ ↦ ⟨dot c d, by push_cast; ring⟩)
    (fun c hc d hd ↦ mem_suppCodes.mpr (reflect_check_5 c hc d hd)) hasBaseOfCartan_P40

/-! ### The lattice `Λ` and the root system `Φ₇` -/

/-- `u = c / 2 ∈ Λ`: the reduction of `c = 2u` modulo `2` is a word
`(x, y, x + y, z, z + x, z + y, z + x + y)` of the code `𝒞`. -/
def InLat7 (c : Fin 7 → ℤ) : Prop :=
  2 ∣ c 2 - c 0 - c 1 ∧ 2 ∣ c 4 - c 3 - c 0 ∧ 2 ∣ c 5 - c 3 - c 1 ∧ 2 ∣ c 6 - c 3 - c 0 - c 1

instance (c : Fin 7 → ℤ) : Decidable (InLat7 c) := by unfold InLat7; infer_instance

/-- The codes of the `112` roots with four coordinates `±½`. -/
def halfRoots7 : Finset (Fin 7 → ℤ) :=
  (Fintype.piFinset fun _ ↦ trit).filter fun c ↦ InLat7 c ∧ dot c c = 4

/-- The codes of the `14` roots `±eᵢ`. -/
def intRoots7 : Finset (Fin 7 → ℤ) :=
  Finset.univ.biUnion fun i ↦ {Pi.single i 2, Pi.single i (-2)}

/-- The codes `2u` of the roots `u ∈ Φ₇`. -/
def roots7 : Finset (Fin 7 → ℤ) := halfRoots7 ∪ intRoots7

/-- The root system `Φ₇ ⊂ ℝ⁷`. -/
noncomputable def Phi7 : Finset (EuclideanSpace ℝ (Fin 7)) := roots7.image (cvec 2)

theorem card_halfRoots7 : halfRoots7.card = 112 := by decide +kernel

theorem card_roots7 : roots7.card = 126 := by decide +kernel

theorem card_Phi7 : Phi7.card = 126 := by
  rw [Phi7, Finset.card_image_of_injective _ (cvec_injective two_ne_zero), card_roots7]

theorem roots7_check : ∀ c ∈ roots7, InLat7 c ∧ dot c c = 4 := by decide +kernel

/-- The unit vectors of `Λ` (as in the paper: `±eᵢ`, or four coordinates `±½` at a code word). -/
theorem mem_roots7_iff {c : Fin 7 → ℤ} : c ∈ roots7 ↔ InLat7 c ∧ dot c c = 4 := by
  refine ⟨roots7_check c, fun ⟨hl, hn⟩ ↦ ?_⟩
  by_cases ht : ∀ i, c i ∈ trit
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ht, hl, hn⟩)
  · push Not at ht
    obtain ⟨i, hi⟩ := ht
    rw [mem_trit] at hi
    have hsq : ∀ j, 0 ≤ c j * c j := fun j ↦ mul_self_nonneg _
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ c j * c j) (Finset.mem_univ i)
    rw [← dot, hn] at hsplit
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, c j * c j :=
      Finset.sum_nonneg fun j _ ↦ hsq j
    have hci : c i * c i ≥ 4 := by
      rcases not_and_or.mp hi with h | h <;> nlinarith
    have hci4 : c i * c i = 4 := by linarith
    have hzero : ∑ j ∈ Finset.univ.erase i, c j * c j = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hsq j] at hzero
    have hc : c = Pi.single i (c i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Pi.single_eq_of_ne hj]
        exact mul_self_eq_zero.mp (hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
    have h2 : c i = 2 ∨ c i = -2 := by
      have : (c i - 2) * (c i + 2) = 0 := by linear_combination hci4
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
    rw [hc]
    rcases h2 with h | h <;> rw [h] <;> simp

theorem InLat7.sub {c d : Fin 7 → ℤ} (hc : InLat7 c) (hd : InLat7 d) : InLat7 (c - d) := by
  obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩, ⟨x4, h4⟩⟩ := hc
  obtain ⟨⟨y1, k1⟩, ⟨y2, k2⟩, ⟨y3, k3⟩, ⟨y4, k4⟩⟩ := hd
  refine ⟨⟨x1 - y1, ?_⟩, ⟨x2 - y2, ?_⟩, ⟨x3 - y3, ?_⟩, ⟨x4 - y4, ?_⟩⟩ <;>
    simp only [Pi.sub_apply] <;> linarith

theorem InLat7.zsmul {c : Fin 7 → ℤ} (hc : InLat7 c) (k : ℤ) : InLat7 (k • c) := by
  obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩, ⟨x4, h4⟩⟩ := hc
  refine ⟨⟨k * x1, ?_⟩, ⟨k * x2, ?_⟩, ⟨k * x3, ?_⟩, ⟨k * x4, ?_⟩⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul]
  · linear_combination k * h1
  · linear_combination k * h2
  · linear_combination k * h3
  · linear_combination k * h4

/-- `2⟨r, u⟩ ∈ ℤ` for `r, u ∈ Λ` (the paper: two words of `𝒞` meet in an even number of
coordinates). -/
theorem two_dvd_dot7 {r u : Fin 7 → ℤ} (hr : InLat7 r) (hu : InLat7 u) : 2 ∣ dot r u := by
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩, ⟨s4, h4⟩⟩ := hr
  obtain ⟨⟨t1, k1⟩, ⟨t2, k2⟩, ⟨t3, k3⟩, ⟨t4, k4⟩⟩ := hu
  have e1 : r 2 = r 0 + r 1 + 2 * s1 := by linarith
  have e2 : r 4 = r 3 + r 0 + 2 * s2 := by linarith
  have e3 : r 5 = r 3 + r 1 + 2 * s3 := by linarith
  have e4 : r 6 = r 3 + r 0 + r 1 + 2 * s4 := by linarith
  have f1 : u 2 = u 0 + u 1 + 2 * t1 := by linarith
  have f2 : u 4 = u 3 + u 0 + 2 * t2 := by linarith
  have f3 : u 5 = u 3 + u 1 + 2 * t3 := by linarith
  have f4 : u 6 = u 3 + u 0 + u 1 + 2 * t4 := by linarith
  simp only [dot, Fin.sum_univ_seven]
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  set r0 := r 0
  set r1 := r 1
  set r3 := r 3
  set u0 := u 0
  set u1 := u 1
  set u3 := u 3
  exact ⟨r0*t1 + r0*t2 + r0*t4 + 2*r0*u0 + r0*u1 + r0*u3 + r1*t1 + r1*t3 + r1*t4 + r1*u0 +
    2*r1*u1 + r1*u3 + r3*t2 + r3*t3 + r3*t4 + r3*u0 + r3*u1 + 2*r3*u3 + 2*s1*t1 + s1*u0 +
    s1*u1 + 2*s2*t2 + s2*u0 + s2*u3 + 2*s3*t3 + s3*u1 + s3*u3 + 2*s4*t4 + s4*u0 + s4*u1 +
    s4*u3, by ring⟩

theorem dot_sub_smul {n : ℕ} (d c : Fin n → ℤ) (k : ℤ) :
    dot (d - k • c) (d - k • c) = dot d d - 2 * k * dot c d + k ^ 2 * dot c c := by
  have h : ∀ i, (d - k • c) i * (d - k • c) i =
      d i * d i - 2 * k * (c i * d i) + k ^ 2 * (c i * c i) := by
    intro i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [dot]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

theorem reflect_mem_roots7 {c d : Fin 7 → ℤ} (hc : c ∈ roots7) (hd : d ∈ roots7) :
    d - (2 * dot c d / (4 : ℕ)) • c ∈ roots7 := by
  rw [mem_roots7_iff] at hc hd ⊢
  obtain ⟨k, hk⟩ := two_dvd_dot7 hc.1 hd.1
  have hq : 2 * dot c d / (4 : ℕ) = k := by rw [hk]; push_cast; omega
  rw [hq]
  refine ⟨hd.1.sub (hc.1.zsmul k), ?_⟩
  rw [dot_sub_smul, hc.2, hd.2, hk]
  ring

/-- The simple roots of `Φ₇` (codes `2u`), in Bourbaki's order (`1-3-4-5-6-7`, `2-4`). -/
def baseE7 : Fin 7 → Fin 7 → ℤ :=
  ![![0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -2], ![0, -1, 1, 1, -1, 0, 0],
    ![1, 1, 0, -1, 0, 0, 1], ![-1, -1, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, -2, 0],
    ![-1, 1, 0, 0, -1, 1, 0]]

/-- Twice the inverse of the matrix with rows `baseE7`, scaled so that `coeff = (c · A) / 2`. -/
def invE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, -1, -1, -1; -1, -1, -2, -2, -2, -1, 0; -1, 0, 0, 0, 0, 0, 0;
    -1, -2, -2, -4, -3, -2, -1; -1, -1, -2, -2, -1, -1, -1; 0, 0, 0, 0, 0, -1, 0;
    0, -1, 0, 0, 0, 0, 0]

def adjCartanE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![4, 4, 6, 8, 6, 4, 2; 4, 7, 8, 12, 9, 6, 3; 6, 8, 12, 16, 12, 8, 4;
    8, 12, 16, 24, 18, 12, 6; 6, 9, 12, 18, 15, 10, 5; 4, 6, 8, 12, 10, 8, 4;
    2, 3, 4, 6, 5, 4, 3]

theorem base_check_E7 : (∀ i, baseE7 i ∈ roots7) ∧ (∀ i, dot (baseE7 i) (baseE7 i) = 4) ∧
    (∀ i j, 2 * dot (baseE7 i) (baseE7 j) = 4 * CartanMatrix.E 7 i j) ∧
    CartanMatrix.E 7 * adjCartanE7 = (2 : ℤ) • 1 := by
  decide +kernel

theorem expand_check_E7 : ∀ c ∈ roots7, (∑ i, coeffOf invE7 2 c i • baseE7 i = c) ∧
    ((∀ i, 0 ≤ coeffOf invE7 2 c i) ∨ ∀ i, coeffOf invE7 2 c i ≤ 0) := by
  decide +kernel

/-- **Section 5, proof of Proposition 5.1: `Φ₇` has type `E₇`.** It has a base with Cartan matrix
`CartanMatrix.E 7`. -/
theorem hasBaseOfCartan_E7 : HasBaseOfCartan Phi7 (CartanMatrix.E 7) :=
  hasBaseOfCartan_of_codes two_ne_zero _ _ baseE7 base_check_E7.1 4 (by norm_num)
    base_check_E7.2.1 base_check_E7.2.2.1 adjCartanE7 2 (by norm_num) base_check_E7.2.2.2
    (coeffOf invE7 2) expand_check_E7

/-- **Section 5, proof of Proposition 5.1: `Φ₇` is a root system in `ℝ⁷` with `126` roots.** -/
theorem isRootSystem_Phi7 : IsRootSystem Phi7 :=
  isRootSystem_of_codes (by norm_num) 4 (by norm_num) (by norm_num) _
    (fun c hc ↦ (mem_roots7_iff.mp hc).2)
    (fun c hc d hd ↦ by
      obtain ⟨k, hk⟩ := two_dvd_dot7 (mem_roots7_iff.mp hc).1 (mem_roots7_iff.mp hd).1
      exact ⟨k, by rw [hk]; push_cast; ring⟩)
    (fun c hc d hd ↦ reflect_mem_roots7 hc hd) hasBaseOfCartan_E7

/-! ### The `112` vectors of the Introduction -/

/-- The seven nonzero linear forms on `(x, y, z) ∈ 𝔽₂³` in the order of the coordinates:
`x, y, x + y, z, z + x, z + y, z + x + y`, i.e. the subgraphs `A, B, A △ B, C, C △ A, C △ B,
C △ A △ B`. -/
def form7 : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- The subgraphs among the seven that contain an edge with membership vector `p = (x, y, z)` in
`(A, B, C)`. -/
def supportOf (p : Fin 3 → ZMod 2) : Finset (Fin 7) :=
  Finset.univ.filter fun t ↦ ∑ j, form7 t j * p j = 1

/-- The seven supports that occur: those of the non-zero membership vectors. -/
def sevenSupports : Finset (Finset (Fin 7)) :=
  (Finset.univ.filter fun p : Fin 3 → ZMod 2 ↦ p ≠ 0).image supportOf

/-- The support of an integer vector. -/
def supp7 (c : Fin 7 → ℤ) : Finset (Fin 7) := Finset.univ.filter fun i ↦ c i ≠ 0

/-- The codes `2u` of the `112` vectors of the Introduction: values `±½` on one of the seven
supports and `0` elsewhere. -/
def codes112 : Finset (Fin 7 → ℤ) :=
  (Fintype.piFinset fun _ ↦ trit).filter fun c ↦ supp7 c ∈ sevenSupports

/-- The `112` vectors of the Introduction. -/
noncomputable def P112 : Finset (EuclideanSpace ℝ (Fin 7)) := codes112.image (cvec 2)

theorem sevenSupports_spec : sevenSupports.card = 7 ∧ ∀ S ∈ sevenSupports, S.card = 4 := by
  decide +kernel

theorem codes112_eq : codes112 = halfRoots7 := by decide +kernel

theorem card_P112 : P112.card = 112 := by
  rw [P112, Finset.card_image_of_injective _ (cvec_injective two_ne_zero), codes112_eq,
    card_halfRoots7]

theorem halfRoots7_odd : ∀ c ∈ halfRoots7, ∃ i, ¬ 2 ∣ c i := by decide +kernel

/-- **Section 5, last paragraph.** For the coordinate order `A, B, A △ B, C, C △ A, C △ B,
C △ A △ B`, the `112` vectors of the Introduction are the roots of `Φ₇` outside `ℤ⁷`. -/
theorem P112_eq : ((Phi7 : Set (EuclideanSpace ℝ (Fin 7))) \ {x | ∀ i, ∃ m : ℤ, x i = m}) =
    P112 := by
  ext x
  simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_ofPred_eq, Phi7, P112, codes112_eq,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hnot⟩
    refine ⟨c, ?_, rfl⟩
    rcases Finset.mem_union.mp hc with h | h
    · exact h
    · exfalso
      apply hnot
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h
      intro j
      rcases Finset.mem_insert.mp hi with h' | h'
      · rw [h']
        by_cases hj : j = i
        · subst hj; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [Pi.single_eq_of_ne hj]⟩
      · rw [Finset.mem_singleton.mp h']
        by_cases hj : j = i
        · subst hj; exact ⟨-1, by simp⟩
        · exact ⟨0, by simp [Pi.single_eq_of_ne hj]⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨c, Finset.mem_union_left _ hc, rfl⟩, fun h ↦ ?_⟩
    obtain ⟨i, hi⟩ := halfRoots7_odd c hc
    obtain ⟨m, hm⟩ := h i
    rw [cvec_apply] at hm
    apply hi
    refine ⟨m, ?_⟩
    have : (c i : ℝ) = 2 * m := by linarith [show (c i : ℝ) / 2 * 2 = c i by ring]
    exact_mod_cast this

/-! ### `Φ₆ = Φ₇ ∩ W` and the isometry `ι` -/

/-- The codes of `Φ₆ = Φ₇ ∩ W`: the first three coordinates sum to zero. -/
def roots6 : Finset (Fin 7 → ℤ) := roots7.filter fun c ↦ c 0 + c 1 + c 2 = 0

/-- `Φ₆ = Φ₇ ∩ W`. -/
noncomputable def Phi6 : Finset (EuclideanSpace ℝ (Fin 7)) := roots6.image (cvec 2)

theorem card_Phi6 : Phi6.card = 72 := by
  rw [Phi6, Finset.card_image_of_injective _ (cvec_injective two_ne_zero)]
  decide +kernel

theorem Phi6_eq : (Phi6 : Set (EuclideanSpace ℝ (Fin 7))) =
    (Phi7 : Set (EuclideanSpace ℝ (Fin 7))) ∩ {x | x 0 + x 1 + x 2 = 0} := by
  ext x
  simp only [Phi6, Phi7, roots6, Finset.coe_image, Finset.coe_filter, Set.mem_image,
    Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe]
  constructor
  · rintro ⟨c, ⟨hc, h0⟩, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    simp only [cvec_apply]
    have : ((c 0 + c 1 + c 2 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
    push_cast at this
    linarith
  · rintro ⟨⟨c, hc, rfl⟩, h0⟩
    refine ⟨c, ⟨hc, ?_⟩, rfl⟩
    simp only [cvec_apply] at h0
    have : ((c 0 + c 1 + c 2 : ℤ) : ℝ) = 0 := by push_cast; linarith
    exact_mod_cast this

/-- The positions of the last four coordinates of `ℝ⁷`. -/
def last4 : Fin 4 → Fin 7 := ![3, 4, 5, 6]

/-- The map `ι`: on `W` it is the linear isometry of Section 3, which sends `½(s, t, -s-t)` to
`sU + tV` and keeps the last four coordinates. -/
noncomputable def iota (x : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 6) :=
  join ((2 * x 0) • U + (2 * x 1) • V) fun i ↦ x (last4 i)

theorem iota_cvec (c : Fin 7 → ℤ) : iota (cvec 2 c) = vec (c 0, c 1, fun i ↦ c (last4 i)) := by
  ext j
  fin_cases j <;> simp [iota, vec, join, cvec_apply, last4] <;> ring

/-- `ι` preserves inner products on `W`. -/
theorem inner_iota {x y : EuclideanSpace ℝ (Fin 7)} (hx : x 0 + x 1 + x 2 = 0)
    (hy : y 0 + y 1 + y 2 = 0) : ⟪iota x, iota y⟫ = ⟪x, y⟫ := by
  have h3 := sqrt3_sq
  have hx2 : x 2 = -x 0 - x 1 := by linarith
  have hy2 : y 2 = -y 0 - y 1 := by linarith
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp [iota, join, U, V, last4, hx2, hy2]
  ring_nf
  rw [h3]
  ring

theorem roots6_image : roots6.image (fun c ↦ ((c 0, c 1, fun i ↦ c (last4 i)) : Code)) =
    rootCodes := by
  decide +kernel

/-- **Section 5, proof of Proposition 5.1.** `ι(Φ₆) = 𝒫 ∪ 𝒫₀`. -/
theorem iota_image_Phi6 : Phi6.image iota = Phi := by
  rw [Phi6, Finset.image_image, Phi, ← roots6_image, Finset.image_image]
  exact Finset.image_congr fun c _ ↦ iota_cvec c

end GraphPuzzles.UniversalFlow
