module

public import GraphPuzzles.UniversalFlow.Values
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

@[expose] public section

/-!
# `𝒫 ∪ 𝒫₀` is a root system of type `E₆` (Proposition 5.1 of the paper)

Codes `c = (a, b, w)` stand for the vectors `2u = (a, b, -a-b, w₀₀, w₁₀, w₀₁, w₁₁)` of the
hyperplane `W ⊂ ℝ⁷`; `vec` is the isometry `ι` of the paper composed with this encoding, and
`ip7 c d = ⟨2u, 2u'⟩ = 4 ⟨vec c, vec d⟩`.

* `InLat c` says that `u` lies in the lattice `Λ` (the reduction of `2u` modulo `2` lies in the
  code `𝒞`); `rootCodes_eq_filter` identifies the codes of `𝒫 ∪ 𝒫₀` with the unit vectors of
  `Λ ∩ W` (a finite check), as in the paper.
* Closure under reflections follows the paper: `ip7` is even on `Λ` (`two_dvd_ip7`), so a
  reflection keeps `Λ`, and it keeps the norm.
* Type `E₆`: instead of the classification of root systems used in the paper, we exhibit a base
  (`base`) whose Cartan matrix is Mathlib's `CartanMatrix.E 6` and express every root as an
  integer combination of the base with coefficients all `≥ 0` or all `≤ 0` (finite checks).
* `sqrt3_mem_of_isometric`: if a map preserving the distances between the points of `𝒫` takes
  `𝒫` into `L⁶` for a subfield `L ⊆ ℝ`, then `√3 ∈ L`. The proof follows the paper, with the
  six vectors `g(p) - g(-p)` for the base roots `p` in place of the basis `b₁, …, b₆` of `W`:
  their Gram matrix is `2 E₆`, of determinant `192 = 3 · 8²`.
-/

namespace GraphPuzzles.UniversalFlow

open scoped BigOperators RealInnerProductSpace

/-! ### Codes of the roots -/

/-- `u ∈ Λ`: the reduction of `2u = (a, b, -a-b, w₀₀, w₁₀, w₀₁, w₁₁)` modulo `2` lies in `𝒞`. -/
def InLat (c : Code) : Prop :=
  2 ∣ c.2.2 1 - c.2.2 0 - c.1 ∧ 2 ∣ c.2.2 2 - c.2.2 0 - c.2.1 ∧
    2 ∣ c.2.2 3 - c.2.2 0 - c.1 - c.2.1

instance (c : Code) : Decidable (InLat c) := by unfold InLat; infer_instance

/-- The values `{-2, 0, 2}`. -/
def evenTrit : Finset ℤ := {-2, 0, 2}

/-- The codes of `𝒫₀`: `w` has one coordinate `±2` (that is, `±1` in `ℝ⁶`) and three zeros. -/
def P0codes : Finset Code :=
  ((Fintype.piFinset fun _ : Fin 4 ↦ evenTrit).filter fun w ↦ ∑ i, w i * w i = 4).image
    fun w ↦ ((0 : ℤ), (0 : ℤ), w)

/-- The codes of `𝒫 ∪ 𝒫₀`. -/
def rootCodes : Finset Code := Pcodes ∪ P0codes

/-- The values `{-2, …, 2}`. -/
def penta : Finset ℤ := {-2, -1, 0, 1, 2}

/-- A box containing all unit vectors of `Λ ∩ W`. -/
def bigBox : Finset Code := trit ×ˢ trit ×ˢ Fintype.piFinset fun _ ↦ penta

theorem card_P0codes : P0codes.card = 8 := by decide +kernel

theorem card_rootCodes : rootCodes.card = 72 := by decide +kernel

theorem disjoint_Pcodes_P0codes : Disjoint Pcodes P0codes := by decide +kernel

/-- The codes of `𝒫 ∪ 𝒫₀` are exactly the unit vectors of `Λ ∩ W` (finite check). -/
theorem rootCodes_eq_filter : rootCodes = bigBox.filter fun c ↦ InLat c ∧ ip7 c c = 4 := by
  decide +kernel

theorem mem_bigBox_of_ip7 {c : Code} (h : ip7 c c = 4) : c ∈ bigBox := by
  obtain ⟨a, b, w⟩ := c
  simp only [ip7, Fin.sum_univ_four] at h
  have h0 := mul_self_nonneg (w 0)
  have h1 := mul_self_nonneg (w 1)
  have h2 := mul_self_nonneg (w 2)
  have h3 := mul_self_nonneg (w 3)
  have hab := mul_self_nonneg (a + 2 * b)
  have hba := mul_self_nonneg (b + 2 * a)
  have hpenta : ∀ x : ℤ, x * x ≤ 4 → x ∈ penta := fun x hx ↦ by
    have : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
    simp only [penta, Finset.mem_insert, Finset.mem_singleton]
    omega
  have htrit : ∀ x : ℤ, 3 * (x * x) ≤ 8 → x ∈ trit := fun x hx ↦ by
    have : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
    exact mem_trit.mpr this
  simp only [bigBox, Finset.mem_product, Fintype.mem_piFinset]
  refine ⟨htrit a (by nlinarith), htrit b (by nlinarith), fun i ↦ hpenta _ ?_⟩
  fin_cases i <;> simp <;> nlinarith

theorem mem_rootCodes_iff {c : Code} : c ∈ rootCodes ↔ InLat c ∧ ip7 c c = 4 := by
  rw [rootCodes_eq_filter, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_bigBox_of_ip7 h.2, h⟩⟩

/-! ### Bilinearity of `ip7` and the lattice -/

theorem ip7_comm (c d : Code) : ip7 c d = ip7 d c := by
  simp only [ip7, Fin.sum_univ_four]; ring

theorem ip7_sub_left (c d e : Code) : ip7 (c - d) e = ip7 c e - ip7 d e := by
  simp only [ip7, Fin.sum_univ_four, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring

theorem ip7_smul_left (k : ℤ) (c d : Code) : ip7 (k • c) d = k * ip7 c d := by
  simp only [ip7, Fin.sum_univ_four, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

theorem InLat.sub {c d : Code} (hc : InLat c) (hd : InLat d) : InLat (c - d) := by
  obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩⟩ := hc
  obtain ⟨⟨y1, h1'⟩, ⟨y2, h2'⟩, ⟨y3, h3'⟩⟩ := hd
  refine ⟨⟨x1 - y1, ?_⟩, ⟨x2 - y2, ?_⟩, ⟨x3 - y3, ?_⟩⟩ <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] <;> linarith

theorem InLat.zsmul {c : Code} (hc : InLat c) (k : ℤ) : InLat (k • c) := by
  obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩⟩ := hc
  refine ⟨⟨k * x1, ?_⟩, ⟨k * x2, ?_⟩, ⟨k * x3, ?_⟩⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  · linear_combination k * h1
  · linear_combination k * h2
  · linear_combination k * h3

theorem ip7_sub_smul (u r : Code) (k : ℤ) :
    ip7 (u - k • r) (u - k • r) = ip7 u u - 2 * k * ip7 r u + k ^ 2 * ip7 r r := by
  simp only [ip7, Fin.sum_univ_four, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Prod.smul_fst,
    Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

/-- `2 ⟨r, u⟩ ∈ ℤ` for `r, u ∈ Λ`: the code `𝒞` has even intersections. -/
theorem two_dvd_ip7 {r u : Code} (hr : InLat r) (hu : InLat u) : 2 ∣ ip7 r u := by
  obtain ⟨a, b, w⟩ := r
  obtain ⟨A, B, W⟩ := u
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩⟩ := hr
  obtain ⟨⟨t1, k1⟩, ⟨t2, k2⟩, ⟨t3, k3⟩⟩ := hu
  simp only at h1 h2 h3 k1 k2 k3
  have e1 : w 1 = w 0 + a + 2 * s1 := by linarith
  have e2 : w 2 = w 0 + b + 2 * s2 := by linarith
  have e3 : w 3 = w 0 + a + b + 2 * s3 := by linarith
  have f1 : W 1 = W 0 + A + 2 * t1 := by linarith
  have f2 : W 2 = W 0 + B + 2 * t2 := by linarith
  have f3 : W 3 = W 0 + A + B + 2 * t3 := by linarith
  simp only [ip7, Fin.sum_univ_four, e1, e2, e3, f1, f2, f3]
  set z := w 0
  set Z := W 0
  exact ⟨2*A*a + A*b + A*s1 + A*s3 + A*z + B*a + 2*B*b + B*s2 + B*s3 + B*z + Z*a + Z*b +
    Z*s1 + Z*s2 + Z*s3 + 2*Z*z + a*t1 + a*t3 + b*t2 + b*t3 + 2*s1*t1 + 2*s2*t2 + 2*s3*t3 +
    t1*z + t2*z + t3*z, by ring⟩

/-- The reflection of a root code in another one is a root code. -/
theorem reflect_mem_rootCodes {r u : Code} (hr : r ∈ rootCodes) (hu : u ∈ rootCodes) :
    u - (ip7 r u / 2) • r ∈ rootCodes := by
  rw [mem_rootCodes_iff] at hr hu ⊢
  have hk : ip7 r u = 2 * (ip7 r u / 2) := (Int.mul_ediv_cancel' (two_dvd_ip7 hr.1 hu.1)).symm
  set k := ip7 r u / 2
  refine ⟨hu.1.sub (hr.1.zsmul k), ?_⟩
  rw [ip7_sub_smul, hr.2, hu.2]
  linear_combination (-2 * k) * hk

/-! ### The root system `Φ = 𝒫 ∪ 𝒫₀` -/

/-- The set `𝒫₀ ⊂ ℝ⁶` of the eight vectors `(0, ±e_i)`. -/
noncomputable def P0 : Finset (EuclideanSpace ℝ (Fin 6)) := P0codes.image vec

/-- The root system `𝒫 ∪ 𝒫₀`. -/
noncomputable def Phi : Finset (EuclideanSpace ℝ (Fin 6)) := rootCodes.image vec

theorem Phi_eq : Phi = P ∪ P0 := by
  simp [Phi, P, P0, rootCodes, Finset.image_union]

theorem card_Phi : Phi.card = 72 := by
  rw [Phi, Finset.card_image_of_injective _ vec_injective, card_rootCodes]

/-- A crystallographic root system in the sense of the paper (Humphreys §2.9): a finite set of
unit vectors spanning the space, with `2⟨r, u⟩ ∈ ℤ` and `u - 2⟨r, u⟩ r ∈ Φ` for `r, u ∈ Φ`. -/
def IsRootSystem {n : ℕ} (Φ : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ r ∈ Φ, ‖r‖ = 1) ∧ Submodule.span ℝ (Φ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ ∧
    ∀ r ∈ Φ, ∀ u ∈ Φ, (∃ m : ℤ, 2 * ⟪r, u⟫ = m) ∧ u - (2 * ⟪r, u⟫) • r ∈ Φ

/-- `Φ` has a base of type `E₆`: six roots, linearly independent, with Cartan matrix
`2⟨bᵢ, bⱼ⟩ / ⟨bⱼ, bⱼ⟩ = (CartanMatrix.E 6)`, such that every root is an integer combination of them
with all coefficients `≥ 0` or all `≤ 0`. -/
def HasBaseOfTypeE6 (Φ : Finset (EuclideanSpace ℝ (Fin 6))) : Prop :=
  ∃ b : Fin 6 → EuclideanSpace ℝ (Fin 6), (∀ i, b i ∈ Φ) ∧ LinearIndependent ℝ b ∧
    (∀ i j, 2 * ⟪b i, b j⟫ / ⟪b j, b j⟫ = CartanMatrix.E 6 i j) ∧
    ∀ r ∈ Φ, ∃ k : Fin 6 → ℤ, r = ∑ i, (k i : ℝ) • b i ∧ ((∀ i, 0 ≤ k i) ∨ ∀ i, k i ≤ 0)

/-- The simple roots, in Bourbaki's order (`1 - 3 - 4 - 5 - 6`, `2 - 4`). -/
def base : Fin 6 → Code :=
  ![((0 : ℤ), (0 : ℤ), ![-1, -1, 1, 1]), (1, 0, ![1, 0, 1, 0]), (-1, 1, ![1, 0, 0, -1]),
    (0, -1, ![0, 0, -1, 1]), (0, 0, ![-1, 1, 1, -1]), (0, 1, ![0, 0, -1, 1])]

/-- Twice the inverse of the base matrix: `coeff c i = (twoBinv c i) / 2`. -/
def twoBinv (c : Code) : Fin 6 → ℤ :=
  ![-c.1 + c.2.2 2 + c.2.2 3, c.2.2 0 + c.2.2 1 + c.2.2 2 + c.2.2 3,
    -2 * c.1 + c.2.2 0 + c.2.2 1 + c.2.2 2 + c.2.2 3,
    -2 * c.1 - c.2.1 + c.2.2 0 + 2 * c.2.2 1 + c.2.2 2 + 2 * c.2.2 3,
    -c.1 + 2 * c.2.2 1 + c.2.2 2 + c.2.2 3, c.2.1 + c.2.2 1 + c.2.2 3]

/-- The coordinates of a code in the base. -/
def coeff (c : Code) (i : Fin 6) : ℤ := twoBinv c i / 2

theorem base_mem_Pcodes : ∀ i, base i ∈ Pcodes := by decide +kernel

theorem base_ip7 : ∀ i j, ip7 (base i) (base j) = 2 * CartanMatrix.E 6 i j := by decide +kernel

theorem rootCodes_expand : ∀ c ∈ rootCodes, (∑ i, coeff c i • base i = c) ∧
    ((∀ i, 0 ≤ coeff c i) ∨ ∀ i, coeff c i ≤ 0) := by
  decide +kernel

theorem vec_zero : vec 0 = 0 := by
  simpa using vec_zsmul 0 (0 : Code)

theorem vec_sub (c d : Code) : vec (c - d) = vec c - vec d := by
  rw [sub_eq_add_neg, vec_add, vec_neg, ← sub_eq_add_neg]

theorem vec_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Code) :
    vec (∑ i ∈ s, f i) = ∑ i ∈ s, vec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vec_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, vec_add, ih]

theorem base_mem_P (i : Fin 6) : vec (base i) ∈ P :=
  Finset.mem_image.mpr ⟨_, base_mem_Pcodes i, rfl⟩

/-! ### Gram matrices and determinants -/

/-- The matrix with rows `y i`. -/
def rowMatrix (y : Fin 6 → EuclideanSpace ℝ (Fin 6)) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ y i j

theorem rowMatrix_mul_transpose (y : Fin 6 → EuclideanSpace ℝ (Fin 6)) :
    rowMatrix y * (rowMatrix y).transpose = Matrix.of fun i j ↦ ⟪y i, y j⟫ := by
  ext i j
  simp only [rowMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem det_sq_rowMatrix (y : Fin 6 → EuclideanSpace ℝ (Fin 6)) :
    (rowMatrix y).det ^ 2 = (Matrix.of fun i j ↦ ⟪y i, y j⟫).det := by
  rw [← rowMatrix_mul_transpose, Matrix.det_mul, Matrix.det_transpose, sq]

theorem E₆_det : (CartanMatrix.E 6).det = 3 := by decide +kernel

/-- Polarization for a pair of differences. -/
theorem two_inner_sub_sub (a b c d : EuclideanSpace ℝ (Fin 6)) :
    2 * ⟪a - b, c - d⟫ = ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2 - ‖b - d‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    inner_sub_right, inner_sub_right]
  ring

/-- A map preserving the distances on the centrally symmetric set `𝒫` multiplies the inner
products of the differences `g(p) - g(-p)` by `4`. -/
theorem inner_pair_eq (g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (hg : ∀ x ∈ P, ∀ y ∈ P, dist (g x) (g y) = dist x y) {p q : EuclideanSpace ℝ (Fin 6)}
    (hp : p ∈ P) (hq : q ∈ P) : ⟪g p - g (-p), g q - g (-q)⟫ = 4 * ⟪p, q⟫ := by
  have h := two_inner_sub_sub (g p) (g (-p)) (g q) (g (-q))
  have h' := two_inner_sub_sub p (-p) q (-q)
  simp only [← dist_eq_norm] at h h'
  rw [hg _ hp _ (neg_mem_P hq), hg _ (neg_mem_P hp) _ hq, hg _ hp _ hq,
    hg _ (neg_mem_P hp) _ (neg_mem_P hq)] at h
  have h4 : ⟪p - -p, q - -q⟫ = 4 * ⟪p, q⟫ := by
    simp only [sub_neg_eq_add, inner_add_left, inner_add_right]
    ring
  linarith

/-- The rows `g(bᵢ) - g(-bᵢ)` for the base roots `bᵢ`. -/
noncomputable def pairRows (g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (i : Fin 6) : EuclideanSpace ℝ (Fin 6) :=
  g (vec (base i)) - g (-vec (base i))

theorem det_sq_pairRows (g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (hg : ∀ x ∈ P, ∀ y ∈ P, dist (g x) (g y) = dist x y) :
    (rowMatrix (pairRows g)).det ^ 2 = 192 := by
  rw [det_sq_rowMatrix]
  have hG : (Matrix.of fun i j ↦ ⟪pairRows g i, pairRows g j⟫) =
      (Int.castRingHom ℝ).mapMatrix ((2 : ℤ) • CartanMatrix.E 6) := by
    ext i j
    simp only [Matrix.of_apply, pairRows, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [inner_pair_eq g hg (base_mem_P i) (base_mem_P j), inner_vec, base_ip7]
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [hG, ← RingHom.map_det, Matrix.det_smul, E₆_det]
  norm_num

/-- The base vectors are linearly independent: their Gram matrix is `E₆ / 2`. -/
theorem base_linearIndependent : LinearIndependent ℝ fun i ↦ vec (base i) := by
  have hG : (Matrix.of fun i j ↦ ⟪vec (base i), vec (base j)⟫) =
      ((1 : ℝ) / 2) • (Int.castRingHom ℝ).mapMatrix (CartanMatrix.E 6) := by
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [inner_vec, base_ip7]
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat]
    ring
  have hdet : (rowMatrix fun i ↦ vec (base i)).det ≠ 0 := by
    intro h0
    have := det_sq_rowMatrix fun i ↦ vec (base i)
    rw [hG, Matrix.det_smul, ← RingHom.map_det, E₆_det, h0] at this
    norm_num at this
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).toLinearMap hrows

/-! ### Proposition 5.1 -/

theorem unit_of_mem_Phi {r : EuclideanSpace ℝ (Fin 6)} (hr : r ∈ Phi) : ‖r‖ = 1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
  have h := norm_sq_vec c
  rw [(mem_rootCodes_iff.mp hc).2] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (vec c)]

theorem vec_eq_sum_base {c : Code} (hc : c ∈ rootCodes) :
    vec c = ∑ i, ((coeff c i : ℤ) : ℝ) • vec (base i) := by
  conv_lhs => rw [← (rootCodes_expand c hc).1]
  rw [vec_finsetSum]
  simp_rw [vec_zsmul]

/-- **Proposition 5.1, first part.** `𝒫 ∪ 𝒫₀` is a crystallographic root system in `ℝ⁶`. -/
theorem isRootSystem_Phi : IsRootSystem Phi := by
  refine ⟨fun r hr ↦ unit_of_mem_Phi hr, ?_, ?_⟩
  · have hspan := base_linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
    rw [eq_top_iff, ← hspan]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_union_left _
      (base_mem_Pcodes i), rfl⟩)
  · intro r hr u hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    have hk : ip7 c d = 2 * (ip7 c d / 2) :=
      (Int.mul_ediv_cancel' (two_dvd_ip7 (mem_rootCodes_iff.mp hc).1
        (mem_rootCodes_iff.mp hd).1)).symm
    have h2 : 2 * ⟪vec c, vec d⟫ = ((ip7 c d / 2 : ℤ) : ℝ) := by
      rw [inner_vec]
      have : (ip7 c d : ℝ) = 2 * ((ip7 c d / 2 : ℤ) : ℝ) := by exact_mod_cast hk
      rw [this]
      ring
    refine ⟨⟨_, h2⟩, ?_⟩
    rw [h2, ← vec_zsmul, ← vec_sub]
    exact Finset.mem_image.mpr ⟨_, reflect_mem_rootCodes hc hd, rfl⟩

/-- **Proposition 5.1, type `E₆`.** -/
theorem hasBaseOfTypeE6_Phi : HasBaseOfTypeE6 Phi := by
  refine ⟨fun i ↦ vec (base i), fun i ↦ Finset.mem_image.mpr ⟨_, Finset.mem_union_left _
    (base_mem_Pcodes i), rfl⟩, base_linearIndependent, fun i j ↦ ?_, fun r hr ↦ ?_⟩
  · rw [inner_vec, inner_vec, base_ip7, base_ip7, CartanMatrix.E_diag]
    push_cast
    ring
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨coeff c, vec_eq_sum_base hc, (rootCodes_expand c hc).2⟩

/-- **Proposition 5.1, second part.** If a map that preserves the distances between the points
of `𝒫` takes `𝒫` into `L⁶` for a subfield `L` of `ℝ`, then `√3 ∈ L`. -/
theorem sqrt3_mem_of_isometric (L : Subfield ℝ)
    (g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (hg : ∀ x ∈ P, ∀ y ∈ P, dist (g x) (g y) = dist x y) (hL : ∀ x ∈ P, ∀ i, g x i ∈ L) :
    √3 ∈ L := by
  set M := rowMatrix (pairRows g)
  have hdet : M.det ^ 2 = 192 := det_sq_pairRows g hg
  have hmem : M.det ∈ L := by
    let ML : Matrix (Fin 6) (Fin 6) L := Matrix.of fun i j ↦
      ⟨M i j, L.sub_mem (hL _ (base_mem_P i) j) (hL _ (neg_mem_P (base_mem_P i)) j)⟩
    have hM : M = L.subtype.mapMatrix ML := by
      ext i j
      rfl
    rw [hM, ← RingHom.map_det]
    exact (ML.det).2
  have habs : |M.det| ∈ L := by
    rcases abs_choice M.det with h | h <;> rw [h]
    · exact hmem
    · exact L.neg_mem hmem
  have hpos : 0 < |M.det| := by
    rw [abs_pos]
    intro h0
    rw [h0] at hdet
    norm_num at hdet
  have hsq : √3 = |M.det| / 8 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    have : |M.det| * |M.det| = 192 := by rw [abs_mul_abs_self, ← sq, hdet]
    field_simp
    linarith
  rw [hsq]
  have h8 : (8 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 8
  exact L.div_mem habs h8

/-- The same with a set congruent to `𝒫`, i.e. the image of `𝒫` under an isometry of `ℝ⁶`. -/
theorem sqrt3_mem_of_congruent (L : Subfield ℝ)
    {g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)} (hg : Isometry g)
    (hL : ∀ x ∈ P, ∀ i, g x i ∈ L) : √3 ∈ L :=
  sqrt3_mem_of_isometric L g (fun x _ y _ ↦ hg.dist_eq x y) hL

end GraphPuzzles.UniversalFlow
