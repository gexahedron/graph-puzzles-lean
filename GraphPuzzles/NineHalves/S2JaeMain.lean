module

public import GraphPuzzles.NineHalves.S2Statements
public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.FiveFlowOddness.SignMain

@[expose] public section

/-!
# Balanced signings and circular flows (v1 Lemma 2.4)

Let `s` be an `(a, c)`-balanced signing of a cubic graph, `0 < c < a`. Hoffman's theorem gives an
edge function `g` with values `±1` and divergence `s`, and an edge function `h` with values in
`{-c, …, c}` and divergence `-a s`. Then `a g + h` is a flow whose values have absolute value in
`{a - c, …, a + c}`. Division by `a - c` gives the circular flow.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S2Jae

open LoopMultigraph SixFlow FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq E] in
/-- For the bounds `-c` and `c` the capacity of a cut is `c` times its size. -/
theorem cap_symm (c : ℤ) (Y : Finset V) :
    cap G (fun _ ↦ -c) (fun _ ↦ c) Y = c * (cutCard G Y : ℤ) := by
  rw [cap, cutCard, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold capTerm Crosses
  by_cases h0 : G.endAt e 0 ∈ Y <;> by_cases h1 : G.endAt e 1 ∈ Y <;> simp [h0, h1]

omit [DecidableEq E] in
/-- For the bounds `0` and `1`, twice the capacity of a cut is its size plus the divergence of the
constant function one. -/
theorem two_mul_cap (Y : Finset V) :
    2 * cap G (fun _ ↦ 0) (fun _ ↦ 1) Y =
      (cutCard G Y : ℤ) + ∑ w ∈ Y, div G (fun _ ↦ (1 : ℤ)) w := by
  rw [sum_div_eq_cross, cap, cutCard, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold capTerm Crosses
  by_cases h0 : G.endAt e 0 ∈ Y <;> by_cases h1 : G.endAt e 1 ∈ Y <;> simp [h0, h1]

omit [DecidableEq E] in
/-- The sum of a balanced function over all vertices is zero. -/
theorem sum_eq_zero {a c : ℤ} (ha : 0 < a) {s : V → ℤ} (hbal : IsBalanced G a c s) :
    ∑ w, s w = 0 := by
  have h := hbal Finset.univ
  have h0 : cutCard G Finset.univ = 0 := by simp [cutCard, Crosses]
  rw [h0, Nat.cast_zero, mul_zero] at h
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h ha)

/-- An edge function with values `±1` whose divergence is the given signing. -/
theorem exists_unit (hcubic : ∀ v, G.degree v = 3) {s : V → ℤ} (hs : IsSigning s)
    (hsum : ∑ w, s w = 0) (hcut : ∀ Y : Finset V, |∑ w ∈ Y, s w| ≤ (cutCard G Y : ℤ)) :
    ∃ g : E → ℤ, (∀ e, g e = 1 ∨ g e = -1) ∧ ∀ w, div G g w = s w := by
  have hd : ∀ w, ∃ d : ℤ, 2 * d = s w + div G (fun _ ↦ (1 : ℤ)) w := by
    intro w
    obtain ⟨k, hk⟩ := Sign.exists_degree_eq (G := G) w
    rw [hcubic w] at hk
    rcases hs w with h | h
    · exact ⟨2 - k, by rw [hk, h]; push_cast; ring⟩
    · exact ⟨1 - k, by rw [hk, h]; push_cast; ring⟩
  choose d hd using hd
  have hsumY : ∀ Y : Finset V, 2 * ∑ w ∈ Y, d w =
      ∑ w ∈ Y, s w + ∑ w ∈ Y, div G (fun _ ↦ (1 : ℤ)) w := by
    intro Y
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ hd w
  have hd0 : ∑ w, d w = 0 := by
    have h := hsumY Finset.univ
    rw [hsum, sum_univ_div] at h
    linarith
  obtain ⟨t, ht, hdiv⟩ := hoffman (G := G) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by norm_num) d hd0
    (by
      intro Y
      have h1 := hsumY Y
      have h2 := two_mul_cap (G := G) Y
      have h3 := (le_abs_self _).trans (hcut Y)
      linarith)
  refine ⟨(2 : ℤ) • t - fun _ ↦ 1, fun e ↦ ?_, fun w ↦ ?_⟩
  · have h := ht e
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    omega
  · rw [div_sub, div_zsmul, hdiv, smul_eq_mul, hd w]
    ring

/-- The integer flow of v1 Lemma 2.4. -/
theorem exists_flow {a c : ℤ} (hcubic : ∀ v, G.degree v = 3) (hc : 0 < c) (hca : c < a)
    {s : V → ℤ} (hs : IsSigning s) (hbal : IsBalanced G a c s) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, a - c ≤ |φ e| ∧ |φ e| ≤ a + c := by
  have hsum := sum_eq_zero (hc.trans hca) hbal
  obtain ⟨g, hg, hgdiv⟩ := exists_unit hcubic hs hsum (by
    intro Y
    have h := hbal Y
    have h0 : (0 : ℤ) ≤ (cutCard G Y : ℤ) := Int.natCast_nonneg _
    by_contra hlt
    nlinarith)
  obtain ⟨h, hh, hhdiv⟩ := hoffman (G := G) (fun _ ↦ -c) (fun _ ↦ c) (fun _ ↦ by linarith)
    (fun w ↦ -a * s w) (by rw [← Finset.mul_sum, hsum, mul_zero])
    (by
      intro Y
      rw [cap_symm, ← Finset.mul_sum]
      have h1 := hbal Y
      have h2 := neg_abs_le (∑ w ∈ Y, s w)
      nlinarith)
  refine ⟨a • g + h, fun w ↦ ?_, fun e ↦ ?_⟩
  · rw [div_add, div_zsmul, hgdiv, hhdiv, smul_eq_mul]
    ring
  · obtain ⟨h1, h2⟩ := hh e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hg e with h3 | h3 <;> rw [h3]
    · rw [abs_of_pos (by linarith)]
      constructor <;> linarith
    · rw [abs_of_neg (by linarith)]
      constructor <;> linarith

omit [DecidableEq E] in
/-- An integer flow with absolute values in `[a - c, a + c]`, divided by `a - c`. -/
theorem hasCircularFlow_of_flow {a c : ℤ} (hca : c < a) {φ : E → ℤ} (hφ : IsFlow G φ)
    (hb : ∀ e, a - c ≤ |φ e| ∧ |φ e| ≤ a + c) :
    HasCircularFlow G (2 * (a : ℝ) / ((a : ℝ) - (c : ℝ))) := by
  have hpos : (0 : ℝ) < (a : ℝ) - c := sub_pos.mpr (by exact_mod_cast hca)
  refine ⟨fun e ↦ ((AddMonoidHom.mulRight ((a : ℝ) - c)⁻¹).comp (Int.castAddHom ℝ)) (φ e),
    hφ.map _, fun e ↦ ?_⟩
  have h1 : (a : ℝ) - c ≤ |(φ e : ℝ)| := by exact_mod_cast (hb e).1
  have h2 : |(φ e : ℝ)| ≤ (a : ℝ) + c := by exact_mod_cast (hb e).2
  have he : |((AddMonoidHom.mulRight ((a : ℝ) - c)⁻¹).comp (Int.castAddHom ℝ)) (φ e)| =
      |(φ e : ℝ)| / ((a : ℝ) - c) := by
    simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, AddMonoidHom.mulRight_apply]
    rw [abs_mul, abs_inv, abs_of_pos hpos, div_eq_mul_inv]
  rw [he]
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_le_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
    linarith

/-- **v1 Lemma 2.4** (`pre:jaeger`), the flow. -/
theorem preJaegerStatement1 : PreJaegerStatement1.{u, v} := by
  intro V E _ _ _ _ G a c hcubic hc hca ⟨s, hs, hbal⟩
  obtain ⟨φ, hφ, hb⟩ := exists_flow hcubic hc hca hs hbal
  exact ⟨⟨φ, hφ, hb⟩, hasCircularFlow_of_flow hca hφ hb⟩

/-- The first assertion of v1 Lemma 2.4 under the name used in Section 9 of v2. -/
theorem fcJaegerStatement : FcJaegerStatement.{u, v} := preJaegerStatement1

end S2Jae
end NineHalves
end GraphPuzzles
