module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# The set of values `𝒫` (Section 4 of the paper)

We write `ℝ⁶ = ℝ² × ℝ⁴` and index the last four coordinates by `00, 10, 01, 11`, in this order
(Lean indices `2, 3, 4, 5` of `EuclideanSpace ℝ (Fin 6)`, and `0, 1, 2, 3` of `Fin 4`). With
`U = (1/2, 1/2)` and `V = ((1+√3)/4, (1-√3)/4)`, the paper's set is `𝒫 = 𝒫₁ ∪ 𝒫₂` where

* `𝒫₁` consists of the vectors `(p, w)` with `w ∈ {0, ±1/2}⁴` such that `p = ±U` and
  `supp w ∈ {{10,11}, {00,01}}`, or `p = ±V` and `supp w ∈ {{01,11}, {00,10}}`, or
  `p = ±(U - V)` and `supp w ∈ {{10,01}, {00,11}}`;
* `𝒫₂` consists of the vectors `(0, w)` with `w ∈ {±1/2}⁴`.

Every element is encoded by a `Code`: a triple `(a, b, w)` of integers and an integer vector
`w ∈ ℤ⁴`, standing for the vector `vec (a, b, w) = (a U + b V, w / 2)`. The six vectors `±U`,
`±V`, `±(U - V)` are `a U + b V` for `(a, b) = ±(1,0), ±(0,1), ±(1,-1)`. The encoding is
injective, so the cardinality, central symmetry and norm computations reduce to finite checks on
codes, carried out by the kernel. The membership conditions are `IsP1Code` and `IsP2Code`, and
`vec_apply` writes the encoded vectors out coordinatewise.
-/

namespace GraphPuzzles.UniversalFlow

open scoped BigOperators RealInnerProductSpace

/-- An encoded vector `(a U + b V, w / 2)`. -/
abbrev Code := ℤ × ℤ × (Fin 4 → ℤ)

/-- `U = (1/2, 1/2)`. -/
noncomputable def U : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]

/-- `V = ((1+√3)/4, (1-√3)/4)`. -/
noncomputable def V : EuclideanSpace ℝ (Fin 2) := !₂[(1 + √3) / 4, (1 - √3) / 4]

/-- The vector `(p, w) ∈ ℝ² × ℝ⁴ = ℝ⁶`. -/
noncomputable def join (p : EuclideanSpace ℝ (Fin 2)) (w : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 6) :=
  !₂[p 0, p 1, w 0, w 1, w 2, w 3]

/-- The vector `(a U + b V, w / 2)` encoded by a code. -/
noncomputable def vec (c : Code) : EuclideanSpace ℝ (Fin 6) :=
  join ((c.1 : ℝ) • U + (c.2.1 : ℝ) • V) (fun i ↦ (c.2.2 i : ℝ) / 2)

/-! ### Codes -/

/-- `(a, b) ∈ {±(1,0), ±(0,1), ±(1,-1)}`, i.e. `a U + b V ∈ {±U, ±V, ±(U - V)}`. -/
def IsPair (a b : ℤ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
    (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)

instance (a b : ℤ) : Decidable (IsPair a b) := by unfold IsPair; infer_instance

/-- The support of an integer vector of length four. -/
def supp (w : Fin 4 → ℤ) : Finset (Fin 4) := Finset.univ.filter fun i ↦ w i ≠ 0

/-- The two supports allowed for `p = a U + b V` (indices `0,1,2,3` = `00,10,01,11`):
`{10,11}, {00,01}` for `p = ±U`; `{01,11}, {00,10}` for `p = ±V`; `{10,01}, {00,11}` for
`p = ±(U - V)`. -/
def allowedSupports (a b : ℤ) : Finset (Fin 4) × Finset (Fin 4) :=
  if b = 0 then ({1, 3}, {0, 2}) else if a = 0 then ({2, 3}, {0, 1}) else ({1, 2}, {0, 3})

/-- Codes of `𝒫₁`. -/
def IsP1Code (c : Code) : Prop :=
  IsPair c.1 c.2.1 ∧ (∀ i, c.2.2 i = -1 ∨ c.2.2 i = 0 ∨ c.2.2 i = 1) ∧
    (supp c.2.2 = (allowedSupports c.1 c.2.1).1 ∨ supp c.2.2 = (allowedSupports c.1 c.2.1).2)

/-- Codes of `𝒫₂`. -/
def IsP2Code (c : Code) : Prop :=
  c.1 = 0 ∧ c.2.1 = 0 ∧ ∀ i, c.2.2 i = -1 ∨ c.2.2 i = 1

instance (c : Code) : Decidable (IsP1Code c) := by unfold IsP1Code; infer_instance
instance (c : Code) : Decidable (IsP2Code c) := by unfold IsP2Code; infer_instance

/-- The values `{-1, 0, 1}`. -/
def trit : Finset ℤ := {-1, 0, 1}

/-- The box `{-1,0,1}⁶` of codes. -/
def box : Finset Code :=
  trit ×ˢ trit ×ˢ Fintype.piFinset fun _ ↦ trit

/-- The codes of `𝒫₁`. -/
def P1codes : Finset Code := box.filter IsP1Code

/-- The codes of `𝒫₂`. -/
def P2codes : Finset Code := box.filter IsP2Code

/-- The codes of `𝒫`. -/
def Pcodes : Finset Code := P1codes ∪ P2codes

theorem mem_trit {x : ℤ} : x ∈ trit ↔ -1 ≤ x ∧ x ≤ 1 := by
  simp only [trit, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_box_iff (c : Code) :
    c ∈ box ↔ (-1 ≤ c.1 ∧ c.1 ≤ 1) ∧ (-1 ≤ c.2.1 ∧ c.2.1 ≤ 1) ∧
      ∀ i, -1 ≤ c.2.2 i ∧ c.2.2 i ≤ 1 := by
  simp only [box, Finset.mem_product, Fintype.mem_piFinset, mem_trit]

theorem mem_P1codes {c : Code} : c ∈ P1codes ↔ IsP1Code c := by
  unfold P1codes
  rw [Finset.mem_filter, mem_box_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨⟨?_, ?_, fun i ↦ ?_⟩, h⟩
    · rcases h.1 with h | h | h | h | h | h <;> omega
    · rcases h.1 with h | h | h | h | h | h <;> omega
    · rcases h.2.1 i with h | h | h <;> omega

theorem mem_P2codes {c : Code} : c ∈ P2codes ↔ IsP2Code c := by
  unfold P2codes
  rw [Finset.mem_filter, mem_box_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have ha := h.1
    have hb := h.2.1
    refine ⟨⟨by omega, by omega, fun i ↦ ?_⟩, h⟩
    rcases h.2.2 i with h | h <;> omega

theorem card_P1codes : P1codes.card = 48 := by decide +kernel

theorem card_P2codes : P2codes.card = 16 := by decide +kernel

theorem disjoint_P1codes_P2codes : Disjoint P1codes P2codes := by decide +kernel

theorem card_Pcodes : Pcodes.card = 64 := by decide +kernel

theorem Pcodes_neg : ∀ c ∈ Pcodes, -c ∈ Pcodes := by decide +kernel

/-! ### The set `𝒫` -/

/-- The set `𝒫₁ ⊂ ℝ⁶` of 48 vectors. -/
noncomputable def P1 : Finset (EuclideanSpace ℝ (Fin 6)) := P1codes.image vec

/-- The set `𝒫₂ ⊂ ℝ⁶` of 16 vectors. -/
noncomputable def P2 : Finset (EuclideanSpace ℝ (Fin 6)) := P2codes.image vec

/-- The set `𝒫 = 𝒫₁ ∪ 𝒫₂ ⊂ S⁵ ∩ ℚ(√3)⁶` of Theorem 1.1. -/
noncomputable def P : Finset (EuclideanSpace ℝ (Fin 6)) := Pcodes.image vec

theorem P_eq_union : P = P1 ∪ P2 := by
  simp [P, P1, P2, Pcodes, Finset.image_union]

/-! ### Coordinates of `vec` -/

theorem vec_apply (c : Code) (i : Fin 6) :
    vec c i = ![(c.1 : ℝ) / 2 + c.2.1 * (1 + √3) / 4, (c.1 : ℝ) / 2 + c.2.1 * (1 - √3) / 4,
      (c.2.2 0 : ℝ) / 2, (c.2.2 1 : ℝ) / 2, (c.2.2 2 : ℝ) / 2, (c.2.2 3 : ℝ) / 2] i := by
  fin_cases i <;> simp [vec, join, U, V] <;> ring

theorem sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt3_ne_zero : (√3 : ℝ) ≠ 0 := by positivity

theorem vec_injective : Function.Injective vec := by
  rintro ⟨a, b, w⟩ ⟨a', b', w'⟩ h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 1) h
  have hw : ∀ i : Fin 4, w i = w' i := by
    intro i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x (Fin.natAdd 2 i)) h
    fin_cases i <;> simpa [vec_apply] using this
  simp only [vec_apply] at h0 h1
  simp at h0 h1
  have hb : ((b : ℝ) - b') * √3 = 0 := by linarith
  have hb' : b = b' := by
    rcases mul_eq_zero.mp hb with h | h
    · exact_mod_cast sub_eq_zero.mp h
    · exact absurd h sqrt3_ne_zero
  subst hb'
  have ha : a = a' := by
    have : (a : ℝ) = a' := by linarith
    exact_mod_cast this
  subst ha
  simp [funext hw]

theorem card_P : P.card = 64 := by
  rw [P, Finset.card_image_of_injective _ vec_injective, card_Pcodes]

theorem card_P1 : P1.card = 48 := by
  rw [P1, Finset.card_image_of_injective _ vec_injective, card_P1codes]

theorem card_P2 : P2.card = 16 := by
  rw [P2, Finset.card_image_of_injective _ vec_injective, card_P2codes]

theorem vec_neg (c : Code) : vec (-c) = -vec c := by
  ext i
  fin_cases i <;> simp [vec_apply] <;> ring

theorem vec_add (c d : Code) : vec (c + d) = vec c + vec d := by
  ext i
  fin_cases i <;> simp [vec_apply] <;> ring

theorem vec_zsmul (k : ℤ) (c : Code) : vec (k • c) = (k : ℝ) • vec c := by
  ext i
  fin_cases i <;> simp [vec_apply] <;> ring

/-- `𝒫` is centrally symmetric. -/
theorem neg_mem_P {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P) : -x ∈ P := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨-c, Pcodes_neg c hc, vec_neg c⟩

theorem P_centrallySymmetric (x : EuclideanSpace ℝ (Fin 6)) : -x ∈ P ↔ x ∈ P :=
  ⟨fun h ↦ by simpa using neg_mem_P h, neg_mem_P⟩

/-! ### Inner products and norms -/

/-- The integer inner product of the doubled vectors `(a, b, -a-b, w) ∈ ℤ⁷`. -/
def ip7 (c d : Code) : ℤ :=
  c.1 * d.1 + c.2.1 * d.2.1 + (c.1 + c.2.1) * (d.1 + d.2.1) + ∑ i, c.2.2 i * d.2.2 i

/-- The isometry `ι` of the paper: inner products of encoded vectors are a quarter of the
integer inner products of the doubled vectors in `W ⊂ ℝ⁷`. -/
theorem inner_vec (c d : Code) : ⟪vec c, vec d⟫ = (ip7 c d : ℝ) / 4 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, vec_apply, ip7]
  simp
  have h3 := sqrt3_sq
  ring_nf
  rw [h3]
  ring

theorem norm_sq_vec (c : Code) : ‖vec c‖ ^ 2 = (ip7 c c : ℝ) / 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec]

theorem Pcodes_ip7 : ∀ c ∈ Pcodes, ip7 c c = 4 := by decide +kernel

/-- The elements of `𝒫` are unit vectors. -/
theorem norm_of_mem_P {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P) : ‖x‖ = 1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  have h := norm_sq_vec c
  rw [Pcodes_ip7 c hc] at h
  norm_num at h
  have h0 : 0 ≤ ‖vec c‖ := norm_nonneg _
  rcases h with h | h
  · exact h
  · linarith

/-- The coordinates of the elements of `𝒫` lie in `ℚ(√3)`. -/
theorem coord_of_mem_P {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P) (i : Fin 6) :
    ∃ q r : ℚ, x i = q + r * √3 := by
  obtain ⟨⟨a, b, w⟩, _, rfl⟩ := Finset.mem_image.mp hx
  rw [vec_apply]
  fin_cases i
  · exact ⟨a / 2 + b / 4, b / 4, by simp; ring⟩
  · exact ⟨a / 2 + b / 4, -b / 4, by simp; ring⟩
  · exact ⟨w 0 / 2, 0, by simp⟩
  · exact ⟨w 1 / 2, 0, by simp⟩
  · exact ⟨w 2 / 2, 0, by simp⟩
  · exact ⟨w 3 / 2, 0, by simp⟩

end GraphPuzzles.UniversalFlow
