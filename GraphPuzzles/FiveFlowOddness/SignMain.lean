module

public import GraphPuzzles.FiveFlowOddness.Statements

@[expose] public section

/-!
# Jaeger's balanced valuations for cubic graphs and flow number five

If the signs `σ = ±1` of the vertices of a cubic graph satisfy `5 |σ(X)| ≤ 3 d(X)` for every
vertex set `X`, then the graph has a nowhere-zero 5-flow. Hoffman's theorem with the bounds
`0 ≤ y ≤ 3` and the demand `(5 σ(v) + 3 div 1 (v)) / 2` gives `y`; the function `2 y - 3` takes
values in `{±1, ±3}`, has divergence `5 σ`, and reduces to the flow modulo five.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Sign

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq E] in
/-- The degree is the number of tails plus the number of heads at the vertex. -/
theorem degree_eq_sum (w : V) :
    (G.degree w : ℤ) = (∑ e, if G.endAt e 0 = w then (1 : ℤ) else 0) +
      ∑ e, if G.endAt e 1 = w then (1 : ℤ) else 0 := by
  have h : G.degree w = ∑ h : E × Fin 2, if G.endAt h.1 h.2 = w then 1 else 0 := by
    rw [← Finset.card_filter]
    exact Fintype.card_subtype _
  rw [h, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  push_cast
  rfl

omit [DecidableEq E] in
/-- The divergence of the constant function one has the parity of the degree. -/
theorem exists_degree_eq (w : V) :
    ∃ k : ℤ, div G (fun _ ↦ (1 : ℤ)) w = G.degree w - 2 * k :=
  ⟨∑ e, if G.endAt e 1 = w then (1 : ℤ) else 0, by rw [degree_eq_sum, div]; ring⟩

omit [DecidableEq E] in
/-- For the bounds `0` and `3`, twice the capacity of a cut is three times its size plus three
times the divergence of the constant function one. -/
theorem two_mul_cap (Y : Finset V) :
    2 * cap G (fun _ ↦ 0) (fun _ ↦ 3) Y =
      3 * (cutCard G Y : ℤ) + 3 * ∑ w ∈ Y, div G (fun _ ↦ (1 : ℤ)) w := by
  rw [sum_div_eq_cross, cap, cutCard, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold capTerm Crosses
  by_cases h0 : G.endAt e 0 ∈ Y <;> by_cases h1 : G.endAt e 1 ∈ Y <;> simp [h0, h1]

/-- Jaeger's balanced-valuation lemma for cubic graphs and flow number five. -/
theorem signStatement : SignStatement.{u, v} := by
  intro V E _ _ _ _ G hcubic σ hσ hbal
  have hd : ∀ w, ∃ d : ℤ, 2 * d = 5 * σ w + 3 * div G (fun _ ↦ (1 : ℤ)) w := by
    intro w
    obtain ⟨k, hk⟩ := exists_degree_eq (G := G) w
    rw [hcubic w] at hk
    rcases hσ w with h | h
    · exact ⟨7 - 3 * k, by rw [hk, h]; push_cast; ring⟩
    · exact ⟨2 - 3 * k, by rw [hk, h]; push_cast; ring⟩
  choose d hd using hd
  have hsumY : ∀ Y : Finset V, 2 * ∑ w ∈ Y, d w =
      5 * ∑ w ∈ Y, σ w + 3 * ∑ w ∈ Y, div G (fun _ ↦ (1 : ℤ)) w := by
    intro Y
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ hd w
  have hσV : ∑ w, σ w = 0 := by
    have h := hbal Finset.univ
    have h0 : cutCard G Finset.univ = 0 := by simp [cutCard, Crosses]
    rw [h0] at h
    exact abs_nonpos_iff.mp (by push_cast at h; linarith)
  have hsum : ∑ w, d w = 0 := by
    have h := hsumY Finset.univ
    rw [hσV, sum_univ_div] at h
    linarith
  have hcut : CutCondition G (fun _ ↦ 0) (fun _ ↦ 3) d := by
    intro Y
    have h1 := hsumY Y
    have h2 := two_mul_cap (G := G) Y
    have h3 := hbal Y
    have h4 := le_abs_self (∑ w ∈ Y, σ w)
    linarith
  obtain ⟨y, hy, hdiv⟩ := hoffman (G := G) (fun _ ↦ 0) (fun _ ↦ 3) (fun _ ↦ by norm_num) d
    hsum hcut
  have hf : ∀ w, div G (fun e ↦ 2 * y e - 3) w = 5 * σ w := by
    intro w
    have he : (fun e ↦ 2 * y e - 3) = (2 : ℤ) • y - (3 : ℤ) • (fun _ : E ↦ (1 : ℤ)) := by
      funext e
      simp
    rw [he, div_sub, div_zsmul, div_zsmul, hdiv, smul_eq_mul, smul_eq_mul, hd w]
    ring
  refine ⟨fun e ↦ ((2 * y e - 3 : ℤ) : ZMod 5), fun w ↦ ?_, fun e h ↦ ?_⟩
  · rw [div_intCast, hf w]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr ⟨σ w, by push_cast; ring⟩
  · have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h
    have h6 := hy e
    push_cast at h5
    omega

end Sign
end FiveFlowOddness
end GraphPuzzles
