module

public import GraphPuzzles.ComplexFlow.Main
public import GraphPuzzles.ComplexFlow.Attain
public import GraphPuzzles.ComplexFlow.ExpansionGraph

@[expose] public section

/-!
# Theorem 6.1 (expansion) and Corollary 6.2 (flower)

`φ_c(P_S) ≥ φ_c(P)` for every `S ⊆ V(P)`, with equality iff `V(P) ∖ S` contains four pairwise
nonadjacent vertices.

* The four points `0, ξ₀, ξ₁, ξ₂` (triangle values at an expanded vertex) have all six distances
  in `[1, R]`.  Where the paper argues with a convex quadrilateral and angles, we use the
  Cayley–Menger determinant: it vanishes for four points of the plane (`cm_zero`) and is positive
  when the triangle `ξ` has squared sides `(1,1,1)` or `(1, 7/3, 7/3)` and `|ξ_j|² ∈ [1, 7/3]`
  (`cm_pos_*`).  This rules out the vertices `s, w_i` of the optimal flow.
* At a vertex `u_i` or `v_i` two outward values are perpendicular, and the triangle
  `(D_{k+1} - D_k, -D_k, D_{k+1})` extends the flow (`right_ext`), as in the paper.
* Which vertices of the optimal flow are of which kind, and that every four pairwise nonadjacent
  vertices are mapped to `{s, w₀, w₁, w₂}` by an automorphism, are kernel-checked finite facts
  over the list `auts` (the paper uses the Kneser model for the latter).
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph ComplexConjugate

/-! ### The Cayley–Menger determinant -/

/-- The Cayley–Menger determinant of `O, A, B, C` in terms of `|OA|², |OB|², |OC|², |AB|²,
|BC|², |CA|²` (it equals `288 vol²`). -/
noncomputable def cmF (a b c p q r : ℝ) : ℝ :=
  -2*a^2*q - 2*a*b*p + 2*a*b*q + 2*a*b*r + 2*a*c*p + 2*a*c*q - 2*a*c*r + 2*a*p*q - 2*a*q^2
  + 2*a*q*r - 2*b^2*r + 2*b*c*p - 2*b*c*q + 2*b*c*r + 2*b*p*r + 2*b*q*r - 2*b*r^2 - 2*c^2*p
  - 2*c*p^2 + 2*c*p*q + 2*c*p*r - 2*p*q*r

/-- Four points of the plane have vanishing Cayley–Menger determinant. -/
theorem cm_zero (A B C : ℂ) : cmF (Complex.normSq A) (Complex.normSq B) (Complex.normSq C)
    (Complex.normSq (A - B)) (Complex.normSq (B - C)) (Complex.normSq (C - A)) = 0 := by
  simp only [cmF, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

section CM

variable {a b c : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 7 / 3) (hb : 1 ≤ b) (hb' : b ≤ 7 / 3)
  (hc : 1 ≤ c) (hc' : c ≤ 7 / 3)
include ha ha' hb hb' hc hc'

theorem cm_pos_111 : 0 < cmF a b c 1 1 1 := by
  unfold cmF
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha'),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hc')]

theorem cm_pos_rr1 : 0 < cmF a b c (7 / 3) (7 / 3) 1 := by
  unfold cmF
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha'),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb'), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hc)]

theorem cm_pos_1rr : 0 < cmF a b c 1 (7 / 3) (7 / 3) := by
  unfold cmF
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha'),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb'), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hc)]

theorem cm_pos_r1r : 0 < cmF a b c (7 / 3) 1 (7 / 3) := by
  unfold cmF
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha'),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb'), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc'),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb),
    mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hc)]

end CM

theorem normSq_InR {z : ℂ} (h : InR ‖z‖) : 1 ≤ Complex.normSq z ∧ Complex.normSq z ≤ 7 / 3 := by
  rw [Complex.normSq_eq_norm_sq]
  have := h.1; have := h.2; have := RR_sq
  constructor <;> nlinarith

/-- **No quadrilateral.** If the triangle `ξ₀ξ₁ξ₂` has squared sides `(1,1,1)` or a rotation of
`(1, 7/3, 7/3)`, then not all of `|ξ_j|` lie in `[1, R]`. -/
theorem no_quad {ξ D : Fin 3 → ℂ} (hξ : ∀ j, ξ (j - 1) - ξ j = D j) (hn : ∀ j, InR ‖ξ j‖)
    (hD : (Complex.normSq (D 1) = 1 ∧ Complex.normSq (D 2) = 1 ∧ Complex.normSq (D 0) = 1) ∨
      (Complex.normSq (D 1) = 7 / 3 ∧ Complex.normSq (D 2) = 7 / 3 ∧ Complex.normSq (D 0) = 1) ∨
      (Complex.normSq (D 1) = 1 ∧ Complex.normSq (D 2) = 7 / 3 ∧ Complex.normSq (D 0) = 7 / 3) ∨
      (Complex.normSq (D 1) = 7 / 3 ∧ Complex.normSq (D 2) = 1 ∧ Complex.normSq (D 0) = 7 / 3)) :
    False := by
  have h := cm_zero (ξ 0) (ξ 1) (ξ 2)
  have e1 : ξ 0 - ξ 1 = D 1 := hξ 1
  have e2 : ξ 1 - ξ 2 = D 2 := hξ 2
  have e0 : ξ 2 - ξ 0 = D 0 := hξ 0
  rw [e1, e2, e0] at h
  obtain ⟨a1, a2⟩ := normSq_InR (hn 0)
  obtain ⟨b1, b2⟩ := normSq_InR (hn 1)
  obtain ⟨c1, c2⟩ := normSq_InR (hn 2)
  rcases hD with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ <;> rw [p, q, r] at h
  · linarith [cm_pos_111 a1 a2 b1 b2 c1 c2]
  · linarith [cm_pos_rr1 a1 a2 b1 b2 c1 c2]
  · linarith [cm_pos_1rr a1 a2 b1 b2 c1 c2]
  · linarith [cm_pos_r1r a1 a2 b1 b2 c1 c2]

/-! ### Extension at a right angle -/

theorem norm_eq_of_normSq {z w : ℂ} (h : Complex.normSq z = Complex.normSq w) : ‖z‖ = ‖w‖ := by
  rw [Complex.norm_def, Complex.norm_def, h]

theorem re_conj_comm (z w : ℂ) : (z * conj w).re = (w * conj z).re := by
  simp [Complex.mul_re]; ring

/-- At a vertex with two perpendicular outward values, the paper's triangle
`(D_{k+1} - D_k, -D_k, D_{k+1})` has lengths among `|D_j|`. -/
theorem right_ext {D : Fin 3 → ℂ} (hs : D 0 + D 1 + D 2 = 0) (hn : ∀ j, InR ‖D j‖) {k : Fin 3}
    (hk : (D k * conj (D (k + 1))).re = 0) :
    ∃ t : ℂ, InR ‖t‖ ∧ InR ‖t - D 1‖ ∧ InR ‖t + D 0‖ := by
  have e2 : D 2 = -D 0 - D 1 := by linear_combination hs
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp only [zero_add] at hk
    refine ⟨D 1 - D 0, ?_, ?_, ?_⟩
    · have : ‖D 1 - D 0‖ = ‖D 2‖ := by
        apply norm_eq_of_normSq
        rw [e2, Complex.normSq_sub, show -D 0 - D 1 = -(D 0 + D 1) by ring, Complex.normSq_neg,
          Complex.normSq_add, re_conj_comm (D 1), hk]
        ring
      rw [this]; exact hn 2
    · rw [show D 1 - D 0 - D 1 = -D 0 by ring, norm_neg]; exact hn 0
    · rw [show D 1 - D 0 + D 0 = D 1 by ring]; exact hn 1
  · simp only [Fin.reduceAdd] at hk
    refine ⟨D 2, hn 2, ?_, ?_⟩
    · have : ‖D 2 - D 1‖ = ‖D 0‖ := by
        apply norm_eq_of_normSq
        rw [show D 0 = -(D 1 + D 2) by linear_combination hs, Complex.normSq_neg,
          Complex.normSq_sub, Complex.normSq_add, re_conj_comm (D 2), hk]
        ring
      rw [this]; exact hn 0
    · rw [show D 2 + D 0 = -D 1 by linear_combination hs, norm_neg]; exact hn 1
  · simp only [Fin.reduceAdd] at hk
    refine ⟨-D 2, ?_, ?_, ?_⟩
    · rw [norm_neg]; exact hn 2
    · rw [show -D 2 - D 1 = D 0 by linear_combination -hs]; exact hn 0
    · have : ‖-D 2 + D 0‖ = ‖D 1‖ := by
        apply norm_eq_of_normSq
        rw [show -D 2 + D 0 = D 0 - D 2 by ring, show D 1 = -(D 0 + D 2) by linear_combination hs,
          Complex.normSq_neg, Complex.normSq_sub, Complex.normSq_add, re_conj_comm (D 0), hk]
        ring
      rw [this]; exact hn 1

/-! ### Finite data on the optimal flow -/

/-- Coordinates of `dartOf f7 c y` in the basis `1, ω`. -/
def sA (c y : Fin 10) : ℤ := if eor c y then A1 (eix c y) else -A1 (eix c y)
/-- Coordinates of `dartOf f7 c y` in the basis `1, ω`. -/
def sB (c y : Fin 10) : ℤ := if eor c y then B1 (eix c y) else -B1 (eix c y)

theorem dartOf_f7 (c y : Fin 10) : dartOf f7 c y = (sA c y : ℂ) + (sB c y : ℂ) * om := by
  unfold dartOf sA sB
  rw [f7_val]
  split_ifs <;> push_cast <;> ring

theorem dartOf_fopt (c y : Fin 10) : dartOf fopt c y = ((RR / 7 : ℝ) : ℂ) * dartOf f7 c y :=
  dartOf_mul _ _ _ _

/-- Twice the inner product of two outward values of `f7`, as an integer. -/
def dotInt (c y z : Fin 10) : ℤ :=
  2 * (sA c y * sA c z + sB c y * sB c z) - (sA c y * sB c z + sB c y * sA c z)

theorem re_ab (a b c d : ℝ) :
    (((a : ℂ) + (b : ℂ) * om) * conj ((c : ℂ) + (d : ℂ) * om)).re =
      a * c + b * d - (a * d + b * c) / 2 := by
  simp [om, Complex.mul_re]
  ring_nf
  rw [sqrt3_sq]
  ring

theorem re_fopt (c y z : Fin 10) :
    (dartOf fopt c y * conj (dartOf fopt c z)).re = (RR / 7) ^ 2 * (dotInt c y z / 2) := by
  rw [dartOf_fopt, dartOf_fopt, dartOf_f7, dartOf_f7, map_mul, Complex.conj_ofReal]
  have := re_ab (sA c y) (sB c y) (sA c z) (sB c z)
  push_cast at this
  rw [show ((RR / 7 : ℝ) : ℂ) * ((sA c y : ℂ) + (sB c y : ℂ) * om) *
      (((RR / 7 : ℝ) : ℂ) * conj ((sA c z : ℂ) + (sB c z : ℂ) * om)) =
      (((RR / 7) ^ 2 : ℝ) : ℂ) * (((sA c y : ℂ) + (sB c y : ℂ) * om) *
      conj ((sA c z : ℂ) + (sB c z : ℂ) * om)) by push_cast; ring, Complex.re_ofReal_mul, this,
    dotInt]
  push_cast
  ring

/-- The vertices `s, w₀, w₁, w₂` of the paper. -/
def qB (c : Fin 10) : Bool := c == 0 || c == 3 || c == 6 || c == 7

/-- The squared lengths `(|D₁|², |D₂|², |D₀|²) · 21` are `(21,21,21)` or a rotation of
`(49,49,21)`. -/
def comboB (v0 v1 v2 : ℤ) : Bool :=
  (v1 == 21 && v2 == 21 && v0 == 21) || (v1 == 49 && v2 == 49 && v0 == 21) ||
  (v1 == 21 && v2 == 49 && v0 == 49) || (v1 == 49 && v2 == 21 && v0 == 49)

/-- At a vertex mapped to `s` or `w_i`, the outward lengths are `(1,1,1)` or `(1,R,R)`. -/
def checkQB : Bool := auts.all fun ψ => (List.finRange 10).all fun x =>
  !qB (ψ x) || comboB (n1 (eix (ψ x) (ψ (nb x 0)))) (n1 (eix (ψ x) (ψ (nb x 1))))
    (n1 (eix (ψ x) (ψ (nb x 2))))

theorem checkQB_eq : checkQB = true := by decide +kernel

/-- At a vertex mapped to `u_i` or `v_i`, two consecutive outward values are perpendicular. -/
def checkRAB : Bool := auts.all fun ψ => (List.finRange 10).all fun x =>
  qB (ψ x) || (List.finRange 3).any fun k => dotInt (ψ x) (ψ (nb x k)) (ψ (nb x (k + 1))) == 0

theorem checkRAB_eq : checkRAB = true := by decide +kernel

/-- Four pairwise nonadjacent vertices are mapped onto `{s, w₀, w₁, w₂}` by an automorphism. -/
def checkIndepB : Bool :=
  (List.finRange 10).all fun a => (List.finRange 10).all fun b => (List.finRange 10).all fun c =>
  (List.finRange 10).all fun d =>
    !(a != b && a != c && a != d && b != c && b != d && c != d && !adjB a b && !adjB a c &&
      !adjB a d && !adjB b c && !adjB b d && !adjB c d) ||
    auts.any fun ψ => (List.finRange 10).all fun x =>
      !qB (ψ x) || (x == a || x == b || x == c || x == d)

theorem checkIndepB_eq : checkIndepB = true := by decide +kernel

theorem qB_indep : ∀ c d : Fin 10, qB c = true → qB d = true → adjB c d = false := by decide

/-! ### Theorem 6.1 -/

/-- Adjacency in `petersen`. -/
def PAdj (x y : Fin 10) : Prop := ∃ e, (pE e 0 = x ∧ pE e 1 = y) ∨ (pE e 0 = y ∧ pE e 1 = x)

theorem pAdj_iff : ∀ x y : Fin 10, PAdj x y ↔ adjB x y = true := by
  unfold PAdj pE petersen; decide

/-- `V(P) ∖ S` contains four pairwise nonadjacent vertices. -/
def FourIndep (S : Finset (Fin 10)) : Prop :=
  ∃ v : Fin 4 → Fin 10, Function.Injective v ∧ (∀ i j, ¬ PAdj (v i) (v j)) ∧ ∀ i, v i ∉ S

variable (S : Finset (Fin 10))

instance : Nonempty (ES S) := ⟨Sum.inl 0⟩

theorem norm_extend_inl (f : Fin 15 → ℂ) (ξ : Fin 10 → Fin 3 → ℂ) (e : Fin 15) :
    ‖extend S f ξ (Sum.inl e)‖ = ‖f e‖ := rfl

theorem norm_extend_inr (f : Fin 15 → ℂ) (ξ : Fin 10 → Fin 3 → ℂ) (q : TS S) :
    ‖extend S f ξ (Sum.inr q)‖ = ‖ξ q.1.1 q.1.2‖ := rfl

/-- `P_S` has an `8`-flow (so its complex flow number is a genuine infimum). -/
theorem PS_nonempty : ∃ r, ∃ g : ES S → ℂ, IsRFlow (PS S) r g := by
  set t : Fin 10 → ℂ := fun _ => 5
  refine ⟨8, extend S fopt (fun x => ![t x, t x - dartOf fopt x (nb x 1),
    t x + dartOf fopt x (nb x 0)]), extend_flow S isVFlow_fopt
    (fun x _ j => tri_vals_ok isVFlow_fopt t x j), ?_⟩
  have hR := RR_lt_two
  have hD : ∀ x y, ‖dartOf fopt x y‖ ≤ RR := fun x y => by
    rw [norm_dartOf]; exact (fopt_InR _).2
  rintro (e | ⟨⟨x, j⟩, hx⟩)
  · rw [norm_extend_inl]
    exact ⟨(fopt_InR e).1, by linarith [(fopt_InR e).2]⟩
  · rw [norm_extend_inr]
    have h5 : ‖(5 : ℂ)‖ = 5 := by simp
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · show 1 ≤ ‖(5 : ℂ)‖ ∧ ‖(5 : ℂ)‖ ≤ 8 - 1
      rw [h5]; norm_num
    · show 1 ≤ ‖(5 : ℂ) - dartOf fopt x (nb x 1)‖ ∧ ‖(5 : ℂ) - dartOf fopt x (nb x 1)‖ ≤ 8 - 1
      have h1 := norm_sub_norm_le (5 : ℂ) (dartOf fopt x (nb x 1))
      have h2 := norm_sub_le (5 : ℂ) (dartOf fopt x (nb x 1))
      have h3 := hD x (nb x 1)
      rw [h5] at h1 h2
      constructor <;> linarith
    · show 1 ≤ ‖(5 : ℂ) + dartOf fopt x (nb x 0)‖ ∧ ‖(5 : ℂ) + dartOf fopt x (nb x 0)‖ ≤ 8 - 1
      have h1 := norm_sub_norm_le (5 : ℂ) (-dartOf fopt x (nb x 0))
      have h2 := norm_add_le (5 : ℂ) (dartOf fopt x (nb x 0))
      have h3 := hD x (nb x 0)
      rw [h5, norm_neg, sub_neg_eq_add] at h1
      rw [h5] at h2
      constructor <;> linarith

/-- Every set of admissible `r` for `P_S` is contained in that of `P`. -/
theorem contract_rflow {r : ℝ} {g : ES S → ℂ} (hg : IsRFlow (PS S) r g) :
    IsRFlow petersen r (fun e => g (Sum.inl e)) :=
  ⟨contract_flow S hg.1, fun e => hg.2 (Sum.inl e)⟩

/-- **Theorem 6.1, inequality.** -/
theorem phiC_le_PS : phiC petersen ≤ phiC (PS S) := by
  obtain ⟨r, g, hg⟩ := PS_nonempty S
  refine csInf_le_csInf phiC_isLeast.bddBelow ⟨r, g, hg⟩ ?_
  rintro r ⟨g, hg⟩
  exact ⟨_, contract_rflow S hg⟩

theorem InR_of_rflow {r : ℝ} (hr : r = 1 + RR) {z : ℂ} (h : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r - 1) : InR ‖z‖ :=
  ⟨h.1, by linarith [h.2]⟩

/-- **Theorem 6.1, sufficiency.** -/
theorem PS_of_indep (h : FourIndep S) : phiC (PS S) = phiC petersen := by
  obtain ⟨v, hv, hadj, hS⟩ := h
  have hadj' : ∀ i j, adjB (v i) (v j) = false := fun i j => by
    have := hadj i j; rw [pAdj_iff] at this; simpa using this
  -- an automorphism mapping the four vertices onto `{s, w₀, w₁, w₂}`
  have hc := List.all_eq_true.1 checkIndepB_eq (v 0) (List.mem_finRange _)
  have hc := List.all_eq_true.1 hc (v 1) (List.mem_finRange _)
  have hc := List.all_eq_true.1 hc (v 2) (List.mem_finRange _)
  have hc := List.all_eq_true.1 hc (v 3) (List.mem_finRange _)
  have hne : ∀ i j, i ≠ j → v i ≠ v j := fun i j h e => h (hv e)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
  rcases hc with hc | hc
  · exfalso
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hc
    simp only [hadj', hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
      hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide)] at hc
    simp at hc
  obtain ⟨ψ, hψm, hψ⟩ := List.any_eq_true.1 hc
  have hψa := auts_isAut hψm
  have hT : ∀ x ∈ S, qB (ψ x) = false := fun x hx => by
    have := List.all_eq_true.1 hψ x (List.mem_finRange x)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    rcases this with h | ((h | h) | h) | h
    · exact h
    all_goals exact absurd (h ▸ hx) (hS _)
  -- the flow `f = fopt ∘ ψ`
  set σ := isoOfAut ψ hψa
  set f := pullIso σ fopt with hf
  have hfl : IsVFlow petersen f := isVFlow_pullIso σ isVFlow_fopt
  have hD : ∀ x j, dartOf f x (nb x j) = dartOf fopt (ψ x) (ψ (nb x j)) := fun x j =>
    dartOf_pullIso hψa fopt (adjB_nb x j)
  have hDn : ∀ x j, InR ‖dartOf f x (nb x j)‖ := fun x j => by
    rw [hD, norm_dartOf]; exact fopt_InR _
  have hext : ∀ x ∈ S, ∃ t : ℂ, InR ‖t‖ ∧ InR ‖t - dartOf f x (nb x 1)‖ ∧
      InR ‖t + dartOf f x (nb x 0)‖ := fun x hx => by
    have := List.all_eq_true.1 (List.all_eq_true.1 checkRAB_eq ψ hψm) x (List.mem_finRange x)
    rw [hT x hx, Bool.false_or] at this
    obtain ⟨k, -, hk⟩ := List.any_eq_true.1 this
    have hk' : dotInt (ψ x) (ψ (nb x k)) (ψ (nb x (k + 1))) = 0 := by simpa using hk
    refine right_ext (D := fun j => dartOf f x (nb x j)) ((dartFlow_of hfl).cons3 x)
      (hDn x) (k := k) ?_
    simp only [hD, re_fopt, hk']
    simp
  set t : Fin 10 → ℂ := fun x => if hx : x ∈ S then Classical.choose (hext x hx) else 0
  have ht : ∀ x ∈ S, InR ‖t x‖ ∧ InR ‖t x - dartOf f x (nb x 1)‖ ∧
      InR ‖t x + dartOf f x (nb x 0)‖ := fun x hx => by
    simp only [t, dite_eq_left hx]; exact Classical.choose_spec (hext x hx)
  set g := extend S f (fun x => ![t x, t x - dartOf f x (nb x 1), t x + dartOf f x (nb x 0)])
  have hg : IsRFlow (PS S) (1 + RR) g := by
    refine ⟨extend_flow S hfl (fun x _ j => tri_vals_ok hfl t x j), ?_⟩
    have key : ∀ z : ℂ, InR ‖z‖ → 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + RR - 1 := fun z h => ⟨h.1, by linarith [h.2]⟩
    rintro (e | ⟨⟨x, j⟩, hx⟩)
    · apply key; rw [norm_extend_inl, hf, norm_pullIso]; exact fopt_InR _
    · apply key
      rw [norm_extend_inr]
      obtain ⟨h0, h1, h2⟩ := ht x hx
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
  apply le_antisymm _ (phiC_le_PS S)
  rw [phiC_petersen]
  exact flowNum_le (PS S) hg

/-- **Theorem 6.1, necessity.** -/
theorem indep_of_PS (h : phiC (PS S) = phiC petersen) : FourIndep S := by
  rw [phiC_petersen] at h
  obtain ⟨g, hg⟩ := flowNum_attained (PS S) (PS_nonempty S)
  change IsRFlow (PS S) (phiC (PS S)) g at hg
  rw [h] at hg
  set f : Fin 15 → ℂ := fun e => g (Sum.inl e) with hf
  have hfr := contract_rflow S hg
  have hfN : ∀ e, InR ‖f e‖ := fun e => InR_of_rflow rfl (hfr.2 e)
  obtain ⟨ψ, hψm, L, hL⟩ := rigid (dartFlow_of hfr.1) (normed_of hfN)
  have hψa := auts_isAut hψm
  -- no vertex of `S` is mapped to `s` or `w_i`
  have hQ : ∀ x ∈ S, qB (ψ x) = false := by
    intro x hx
    by_contra hq
    rw [Bool.not_eq_false] at hq
    have hc := List.all_eq_true.1 (List.all_eq_true.1 checkQB_eq ψ hψm) x (List.mem_finRange x)
    rw [hq, Bool.not_true, Bool.false_or] at hc
    set D : Fin 3 → ℂ := fun j => dartOf f x (nb x j) with hDdef
    have hDn : ∀ j, Complex.normSq (D j) = (n1 (eix (ψ x) (ψ (nb x j))) : ℝ) / 21 := fun j => by
      rw [Complex.normSq_eq_norm_sq, hDdef]
      simp only
      rw [hL x (nb x j) (adjB_nb x j), LinearIsometryEquiv.norm_map, norm_dartOf, norm_fopt_sq]
    refine no_quad (ξ := fun j => g (Sum.inr ⟨(x, j), hx⟩)) (D := D)
      (fun j => flow_triangle S hg.1 hx j) (fun j => InR_of_rflow rfl (hg.2 _)) ?_
    rw [hDn, hDn, hDn]
    unfold comboB at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ((⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩ <;>
      rw [a, b, c] <;> norm_num
  -- the four vertices `ψ⁻¹ {s, w₀, w₁, w₂}`
  obtain ⟨ψ', hψ'm, hψ'⟩ := auts_inv hψm
  have hψ'a := auts_isAut hψ'm
  have hinv : ∀ y, ψ (ψ' y) = y := fun y => by
    obtain ⟨x, rfl⟩ := hψa.bijective.2 y
    rw [hψ']
  set q : Fin 4 → Fin 10 := ![0, 3, 6, 7]
  have hq : ∀ i, qB (q i) = true := by decide
  refine ⟨fun i => ψ' (q i), hψ'a.1.comp (by decide : Function.Injective q), fun i j => ?_,
    fun i hi => ?_⟩
  · rw [pAdj_iff, hψ'a.2, qB_indep _ _ (hq i) (hq j)]; decide
  · have := hQ _ hi
    rw [hinv, hq i] at this
    exact Bool.noConfusion this

/-- **Theorem 6.1 (expansion).** -/
theorem expansion : phiC petersen ≤ phiC (PS S) ∧
    (phiC (PS S) = phiC petersen ↔ FourIndep S) :=
  ⟨phiC_le_PS S, ⟨indep_of_PS S, PS_of_indep S⟩⟩

/-! ### Corollary 6.2 -/

theorem not_fourIndep_univ : ¬ FourIndep Finset.univ := fun ⟨_, _, _, h⟩ =>
  h 0 (Finset.mem_univ _)

/-- `J₃` as the expansion of `u₀` (Isaacs). -/
abbrev PJ3 := PS {1}

theorem fourIndep_J3 : FourIndep {1} := by
  refine ⟨![0, 3, 6, 7], by decide, fun i j => ?_, by decide⟩
  rw [pAdj_iff]; revert i j; decide

/-- **Corollary 6.2 (flower).** -/
theorem flower : phiC petersen < phiC PDelta ∧ phiC petersen = phiC PJ3 ∧
    phiC PJ3 = 1 + RR := by
  refine ⟨lt_of_le_of_ne (phiC_le_PS _) fun h => not_fourIndep_univ ((expansion _).2.1 h.symm),
    (PS_of_indep _ fourIndep_J3).symm, ?_⟩
  rw [PS_of_indep _ fourIndep_J3, phiC_petersen]

end GraphPuzzles.ComplexFlow
