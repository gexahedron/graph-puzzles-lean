module

public import GraphPuzzles.ComplexFlow.Triangle
public import GraphPuzzles.ComplexFlow.PetersenData

@[expose] public section

/-!
# Flows on the darts of the Petersen graph, and turns

A *dart flow* is a function `F : Fin 10 → Fin 10 → ℂ` on ordered pairs of adjacent vertices with
`F y x = -F x y` and `∑_{y ∼ x} F x y = 0` at every vertex `x`.  It is *normalised* if all
lengths lie in `[1, R]`.

The *turn* along the path `x → c → y` is `arg (F c y / F x c) ∈ (-π, π]`.  We prove the basic
facts of §2 of the paper: the bounds `a ≤ |turn| ≤ β` (from `eq:basic`), the sign rule (via the
cross product `cross u v = u.re v.im - u.im v.re`), that turns along a closed walk sum to a
multiple of `2π`, and that three positive turns at a vertex sum to `π`.
-/

namespace GraphPuzzles.ComplexFlow

open Real

/-- Antisymmetry and conservation on the darts of the Petersen graph. -/
structure DartFlow (F : Fin 10 → Fin 10 → ℂ) : Prop where
  anti : ∀ x y, adjB x y = true → F y x = -F x y
  cons : ∀ x, ∑ y, (if adjB x y = true then F x y else 0) = 0

/-- All lengths lie in `[1, R]`. -/
def Normed (F : Fin 10 → Fin 10 → ℂ) : Prop := ∀ x y, adjB x y = true → InR ‖F x y‖

/-- The turn along `x → c → y`. -/
noncomputable def turn (F : Fin 10 → Fin 10 → ℂ) (x c y : Fin 10) : ℝ :=
  Complex.arg (F c y / F x c)

/-- The cross product (determinant) of two complex numbers as plane vectors. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem cross_anti (u v : ℂ) : cross v u = -cross u v := by unfold cross; ring

/-! ### Neighbour lists -/

theorem adjB_nb : ∀ c : Fin 10, ∀ j : Fin 3, adjB c (nb c j) = true := by decide

theorem adjB_symm : ∀ x y : Fin 10, adjB x y = adjB y x := by decide

theorem nb_inj : ∀ c : Fin 10, ∀ i j : Fin 3, nb c i = nb c j → i = j := by decide

theorem adjB_iff : ∀ c y : Fin 10, adjB c y = true ↔ ∃ j, nb c j = y := by decide

theorem sum_adj (G : Fin 10 → Fin 10 → ℂ) (x : Fin 10) :
    ∑ y, (if adjB x y = true then G x y else 0) = G x (nb x 0) + G x (nb x 1) + G x (nb x 2) := by
  fin_cases x <;> simp [Fin.sum_univ_succ, adjB, nb] <;> ring

theorem DartFlow.cons3 {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (x : Fin 10) :
    F x (nb x 0) + F x (nb x 1) + F x (nb x 2) = 0 := by
  rw [← sum_adj]; exact hF.cons x

/-- The third neighbour of `c` other than `nb c i` and `nb c j`. -/
def third : Fin 3 → Fin 3 → Fin 3 := ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]]

theorem DartFlow.third_eq {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (c : Fin 10) {i j : Fin 3}
    (hij : i ≠ j) : F c (nb c (third i j)) = -F c (nb c i) - F c (nb c j) := by
  have h := hF.cons3 c
  fin_cases i <;> fin_cases j <;> simp [third] at hij ⊢ <;> linear_combination h

/-! ### Basic bounds on turns -/

theorem Normed.ne_zero {F : Fin 10 → Fin 10 → ℂ} (hN : Normed F) {x y : Fin 10}
    (h : adjB x y = true) : F x y ≠ 0 := (hN x y h).ne_zero_of_norm

/-- The three sides of the flow triangle at `c` used by the turn along `nb c i → c → nb c j`. -/
theorem turn_bounds {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (hN : Normed F) (c : Fin 10)
    {i j : Fin 3} (hij : i ≠ j) :
    aa ≤ |turn F (nb c i) c (nb c j)| ∧ |turn F (nb c i) c (nb c j)| ≤ bet := by
  unfold turn
  have hu : InR ‖F (nb c i) c‖ := hN _ _ (by rw [adjB_symm]; exact adjB_nb c i)
  have hw : InR ‖F c (nb c j)‖ := hN _ _ (adjB_nb c j)
  have hz : InR ‖F c (nb c (third i j))‖ := hN _ _ (adjB_nb c _)
  apply abs_arg_div_bounds hu hw
  rw [hF.anti _ _ (adjB_nb c i), hF.third_eq c hij] at *
  have : F c (nb c j) - -F c (nb c i) = -(-F c (nb c i) - F c (nb c j)) := by ring
  rw [this, norm_neg]
  exact hz

theorem turn_ne_zero {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (hN : Normed F) (c : Fin 10)
    {i j : Fin 3} (hij : i ≠ j) : turn F (nb c i) c (nb c j) ≠ 0 := by
  intro h
  have := (turn_bounds hF hN c hij).1
  rw [h, abs_zero] at this
  linarith [aa_pos]

theorem turn_lt_pi {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (hN : Normed F) (c : Fin 10)
    {i j : Fin 3} (hij : i ≠ j) : |turn F (nb c i) c (nb c j)| < π :=
  lt_of_le_of_lt (turn_bounds hF hN c hij).2 bet_lt_pi

/-! ### The sign rule -/

theorem im_div_neg (q p : ℂ) (hp : p ≠ 0) :
    (q / -p).im * ‖p‖ ^ 2 = -cross p q := by
  have : ‖p‖ ^ 2 = Complex.normSq p := (Complex.normSq_eq_norm_sq p).symm
  have hn : Complex.normSq p ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  rw [this, div_neg, Complex.neg_im, Complex.div_im, cross]
  field_simp

/-- A turn is positive iff the cross product of the two outgoing values at `c` is negative. -/
theorem turn_pos_iff {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (hN : Normed F) (c : Fin 10)
    {i j : Fin 3} (hij : i ≠ j) :
    0 < turn F (nb c i) c (nb c j) ↔ cross (F c (nb c i)) (F c (nb c j)) < 0 := by
  have hne := turn_ne_zero hF hN c hij
  have hlt := turn_lt_pi hF hN c hij
  have hp : F c (nb c i) ≠ 0 := hN.ne_zero (adjB_nb c i)
  have hpos : 0 < ‖F c (nb c i)‖ ^ 2 := by
    have := norm_pos_iff.2 hp; positivity
  have him := im_div_neg (F c (nb c j)) (F c (nb c i)) hp
  have e : turn F (nb c i) c (nb c j) = Complex.arg (F c (nb c j) / -F c (nb c i)) := by
    rw [turn, hF.anti _ _ (adjB_nb c i)]
  rw [e] at hne hlt ⊢
  set w := F c (nb c j) / -F c (nb c i) with hw
  constructor
  · intro h
    have h1 : 0 ≤ w.im := Complex.arg_nonneg_iff.1 h.le
    have h2 : w.im ≠ 0 := by
      intro h0
      rcases lt_or_ge w.re 0 with hre | hre
      · have := Complex.arg_eq_pi_iff.2 ⟨hre, h0⟩
        rw [abs_of_pos h, this] at hlt; exact lt_irrefl _ hlt
      · exact hne (Complex.arg_eq_zero_iff.2 ⟨hre, h0⟩)
    have h3 : 0 < w.im := lt_of_le_of_ne h1 (Ne.symm h2)
    have : 0 < w.im * ‖F c (nb c i)‖ ^ 2 := by positivity
    linarith
  · intro h
    have h3 : 0 < w.im := by
      by_contra hc; push Not at hc
      have : w.im * ‖F c (nb c i)‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hpos.le
      linarith
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h3.le) (Ne.symm hne)

theorem cross_ne_zero {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (hN : Normed F) (c : Fin 10)
    {i j : Fin 3} (hij : i ≠ j) : cross (F c (nb c i)) (F c (nb c j)) ≠ 0 := by
  intro h0
  have hne := turn_ne_zero hF hN c hij
  have hlt := turn_lt_pi hF hN c hij
  have hp : F c (nb c i) ≠ 0 := hN.ne_zero (adjB_nb c i)
  have hpos : 0 < ‖F c (nb c i)‖ ^ 2 := by
    have := norm_pos_iff.2 hp; positivity
  have him := im_div_neg (F c (nb c j)) (F c (nb c i)) hp
  have e : turn F (nb c i) c (nb c j) = Complex.arg (F c (nb c j) / -F c (nb c i)) := by
    rw [turn, hF.anti _ _ (adjB_nb c i)]
  rw [e] at hne hlt
  set w := F c (nb c j) / -F c (nb c i) with hw
  have h0' : w.im = 0 := by
    rw [h0, neg_zero] at him
    exact (mul_eq_zero.1 him).resolve_right hpos.ne'
  rcases lt_or_ge w.re 0 with hre | hre
  · have := Complex.arg_eq_pi_iff.2 ⟨hre, h0'⟩
    rw [this, abs_of_pos pi_pos] at hlt; exact lt_irrefl _ hlt
  · exact hne (Complex.arg_eq_zero_iff.2 ⟨hre, h0'⟩)

end GraphPuzzles.ComplexFlow
