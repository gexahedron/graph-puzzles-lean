module

public import GraphPuzzles.SignedFlowSix.Statements

@[expose] public section

/-!
# Section 4: Lemmas 4.1 and 4.2

The separation of the absolute values at the two terminals of `piece d`, and the two families
of integer flows used for the upper bound.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Circ

/-- `||x| - |y||` is the smaller of `|x - y|` and `|x + y|`. -/
theorem le_abs_sub_abs {t x y : ℝ} (h₁ : t ≤ |x - y|) (h₂ : t ≤ |x + y|) :
    t ≤ |(|x| - |y|)| := by
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rw [hx, hy]
  · exact h₁
  · rwa [sub_neg_eq_add]
  · rwa [show -x - y = -(x + y) by ring, abs_neg]
  · rwa [show -x - -y = -(x - y) by ring, abs_neg]

/-- A number of absolute value at least `1`, doubled and moved by at most `D`. -/
theorem le_abs_two_mul_add {j w D : ℝ} (hj : 1 ≤ |j|) (hw : |w| ≤ D) : 2 - D ≤ |2 * j + w| := by
  have h := abs_le.1 hw
  rcases le_abs'.1 hj with hj | hj
  · exact le_abs'.2 (Or.inl (by linarith))
  · exact le_abs'.2 (Or.inr (by linarith))

/-- The first half of the induction step of Lemma 4.1. -/
theorem outer_close {U M V D δ : ℝ} (hD : D + δ < 2) (hD0 : 0 ≤ D)
    (hU : 1 ≤ U) (hU' : U ≤ 3 + δ) (hM : 1 ≤ M) (hM' : M ≤ 3 + δ) (hV : 1 ≤ V)
    (hV' : V ≤ 3 + δ) (h₁ : 2 ≤ |U - M|) (h₂ : 2 - D ≤ |M - V|) : |U - V| ≤ D + δ := by
  rw [abs_le]
  rcases le_abs'.1 h₁ with h₁ | h₁ <;> rcases le_abs'.1 h₂ with h₂ | h₂ <;>
    constructor <;> linarith

/-- The induction step of Lemma 4.1 as a statement about real numbers. -/
theorem step {j k l h u m v x y D δ : ℝ} (hD : D + δ < 2) (hD0 : 0 ≤ D)
    (hj : 1 ≤ |j|) (hk : 1 ≤ |k|) (hl : 1 ≤ |l|) (hh : 1 ≤ |h|)
    (hu : 1 ≤ |u| ∧ |u| ≤ 3 + δ) (hm : 1 ≤ |m| ∧ |m| ≤ 3 + δ) (hv : 1 ≤ |v| ∧ |v| ≤ 3 + δ)
    (h₁ : 2 ≤ |(|u| - |m|)|) (h₂ : 2 - D ≤ |(|m| - |v|)|)
    (ex : x = j + k) (el : l = -j - u) (eh : h = k + v) (ey : y = l + h) :
    2 - (D + δ) ≤ |(|x| - |y|)| := by
  have huv := outer_close hD hD0 hu.1 hu.2 hm.1 hm.2 hv.1 hv.2 h₁ h₂
  have key : |u - v| ≤ D + δ ∨ |u + v| ≤ D + δ := by
    rcases abs_cases u with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases v with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      rw [hx, hy] at huv
    · exact Or.inl huv
    · right; rwa [sub_neg_eq_add] at huv
    · right; rwa [show -u - v = -(u + v) by ring, abs_neg] at huv
    · left; rwa [show -u - -v = -(u - v) by ring, abs_neg] at huv
  rcases key with key | key
  · apply le_abs_sub_abs
    · rw [show x - y = 2 * j + (u - v) by rw [ey, eh, el, ex]; ring]
      exact le_abs_two_mul_add hj key
    · rw [show x + y = 2 * k + -(u - v) by rw [ey, eh, el, ex]; ring]
      exact le_abs_two_mul_add hk (by rwa [abs_neg])
  · apply le_abs_sub_abs
    · rw [show x - y = -(2 * l + (u + v)) by rw [ey, eh, el, ex]; ring, abs_neg]
      exact le_abs_two_mul_add hl key
    · rw [show x + y = 2 * h + -(u + v) by rw [ey, eh, el, ex]; ring]
      exact le_abs_two_mul_add hh (by rwa [abs_neg])

/-- Lemma 4.1 for the digon, without an upper bound on the values. -/
theorem digon_separation (hd : DigonStatement) {x y : ℝ} {φ : Fin 2 → Fin 2 → ℝ}
    (hφ : digon.IsFlowFromTo x y φ) (h : ∀ e, 1 ≤ |φ e 0|) : 2 ≤ |(|x| - |y|)| := by
  obtain ⟨h0, -, h1, -⟩ := (hd x y φ).1 hφ
  have a0 := h 0
  have a1 := h 1
  rw [h0] at a0
  rw [h1] at a1
  apply le_abs_sub_abs
  · have := le_abs_two_mul_add (w := 0) (D := 0) a1 (by simp)
    rwa [sub_zero, show 2 * ((x - y) / 2) + 0 = x - y by ring] at this
  · have := le_abs_two_mul_add (w := 0) (D := 0) a0 (by simp)
    rwa [sub_zero, show 2 * ((x + y) / 2) + 0 = x + y by ring] at this

/-- The function on the edge ends of `frame P Q` with the contributions `w i` of the seven new
edges at their ends number `0`. -/
def frameFlow (P Q : TT) (w : Fin 7 → ℝ) (α : P.S.E → Fin 2 → ℝ) (β : Q.S.E → Fin 2 → ℝ) :
    Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ
  | .inl e, i => if i = 0 then w e else -((frame P Q).S.sgn (.inl e)) * w e
  | .inr (.inl e), i => α e i
  | .inr (.inr e), i => β e i

/-- Lemma 3.3, read as a construction. -/
theorem frameFlow_isFlow (hf : FrameStatement) (P Q : TT) {x y : ℝ} (w : Fin 7 → ℝ)
    {α : P.S.E → Fin 2 → ℝ} {β : Q.S.E → Fin 2 → ℝ}
    (hα : P.IsFlowFromTo (w 4) (w 5) α) (hβ : Q.IsFlowFromTo (w 5) (w 6) β)
    (ex : x = w 0 + w 1) (el : w 2 = -w 0 - w 4) (eh : w 3 = w 1 + w 6) (ey : y = w 2 + w 3) :
    (frame P Q).IsFlowFromTo x y (frameFlow P Q w α β) := by
  refine (hf P Q x y _).2 ⟨?_, hα, hβ, ex, el, eh, ey⟩
  rintro (e | e | e)
  · rfl
  · exact hα.1 e
  · exact hβ.1 e

/-- The digon flow from `x` to `y`. -/
theorem exists_digon_flow (hd : DigonStatement) {x y a b : ℝ} (ha : a = (x + y) / 2)
    (hb : b = (x - y) / 2) :
    ∃ φ : Fin 2 → Fin 2 → ℝ, digon.IsFlowFromTo x y φ ∧ φ 0 0 = a ∧ φ 1 0 = b :=
  ⟨![![a, -a], ![b, b]], (hd x y _).2 ⟨ha, congrArg Neg.neg ha, hb, hb⟩, rfl, rfl⟩

/-- An integer value whose absolute value lies in `[n, 3n+2]`. -/
def Good (n : ℕ) (t : ℝ) : Prop := ∃ z : ℤ, t = z ∧ (n : ℤ) ≤ |z| ∧ |z| ≤ 3 * n + 2

theorem good_pos {n : ℕ} {t : ℝ} (z : ℤ) (ht : t = z) (h₁ : (n : ℤ) ≤ z) (h₂ : z ≤ 3 * n + 2) :
    Good n t := by
  have : |z| = z := abs_of_nonneg (by omega)
  exact ⟨z, ht, by omega, by omega⟩

theorem good_neg {n : ℕ} {t : ℝ} (z : ℤ) (ht : t = -z) (h₁ : (n : ℤ) ≤ z) (h₂ : z ≤ 3 * n + 2) :
    Good n t := by
  have : |z| = z := abs_of_nonneg (by omega)
  exact ⟨-z, by rw [ht]; push_cast; rfl, by rw [abs_neg]; omega, by rw [abs_neg]; omega⟩

/-- The inductive step common to the two rows of the table. -/
theorem row_step (hd : DigonStatement) (hf : FrameStatement) {n d : ℕ} {x y a b : ℝ}
    (w : Fin 7 → ℝ) (ha : a = (w 4 + w 5) / 2) (hb : b = (w 4 - w 5) / 2)
    (hβ : ∃ β : (piece d).S.E → Fin 2 → ℝ, (piece d).IsFlowFromTo (w 5) (w 6) β ∧
      ∀ e, Good n (β e 0))
    (ga : Good n a) (gb : Good n b) (gw : ∀ i, Good n (w i))
    (ex : x = w 0 + w 1) (el : w 2 = -w 0 - w 4) (eh : w 3 = w 1 + w 6) (ey : y = w 2 + w 3) :
    ∃ φ : (piece (d + 1)).S.E → Fin 2 → ℝ, (piece (d + 1)).IsFlowFromTo x y φ ∧
      ∀ e, Good n (φ e 0) := by
  obtain ⟨α, hα, α0, α1⟩ := exists_digon_flow hd ha hb
  obtain ⟨β, hβ, gβ⟩ := hβ
  refine ⟨frameFlow digon (piece d) w α β, frameFlow_isFlow hf _ _ w hα hβ ex el eh ey, ?_⟩
  rintro (e | e | e)
  · exact gw e
  · change Fin 2 at e
    change Good n (α e 0)
    fin_cases e
    · exact α0 ▸ ga
    · exact α1 ▸ gb
  · exact gβ e

end Circ
end SignedFlowSix
end GraphPuzzles
