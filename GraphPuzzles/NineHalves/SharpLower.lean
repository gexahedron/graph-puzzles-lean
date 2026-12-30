module

public import GraphPuzzles.NineHalves.SharpCases

@[expose] public section

/-! # The cut obstruction on the sharp example -/

namespace GraphPuzzles.NineHalves.Sharp

open LoopMultigraph SixFlow S13Pet

theorem odd_signs (σ : E → ℤ) (hσ : ∀ e, σ e = 1 ∨ σ e = -1) (v : V) :
    div G σ v ≠ 0 := by
  intro h
  have h1 := div_map (G := G) (Int.castAddHom (ZMod 2)) σ v
  have h2 : (fun e ↦ Int.castAddHom (ZMod 2) (σ e)) = fun _ ↦ (1 : ZMod 2) := by
    funext e
    rcases hσ e with h|h <;> rw [h] <;> decide
  rw [h2,parity,h,map_zero] at h1
  exact absurd h1 (by decide)

theorem strict {r : ℝ} (hr : r < 9/2) {φ : E → ℝ} (hf : IsFlow G φ)
    (hb : ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ r - 1) (X : Finset V) :
    let s := ∑ v ∈ X, div G (fun e ↦ sgn (φ e)) v
    s = 0 ∨ 9 * |s| < 5 * (cutCard G X : ℤ) := by
  dsimp only
  have he := sign_cut_le hf hb X
  have hr2 : 2 ≤ r := by have := hb (.inr 0); linarith
  rw [abs_mul,abs_of_nonneg (by linarith)] at he
  generalize (∑ v ∈ X, div G (fun e ↦ sgn (φ e)) v) = s at he ⊢
  generalize cutCard G X = k at he ⊢
  by_cases hs : s = 0
  · exact .inl hs
  right
  have hx : 0 < |(s : ℝ)| := abs_pos.mpr (by exact_mod_cast hs)
  have hk : 0 < (k : ℝ) := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr2) h]
  have hc : 9 * |(s : ℝ)| < 5 * (k : ℝ) := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ r),
      mul_pos (by linarith : 0 < 9 - 2*r) hk]
  exact_mod_cast hc

theorem not_below (r : ℝ) (hr : r < 9/2) : ¬ HasCircularFlow G r := by
  rintro ⟨φ,hf,hb⟩
  have hcut := strict hr hf hb
  have hodd := odd_signs (fun e ↦ sgn (φ e)) (fun e ↦ sgn_cases _)
  generalize div G (fun e ↦ sgn (φ e)) = s at hcut hodd
  let t (v : V) := decide (0 < s v)
  have hv (v : V) : s v = val (t v) := by
    have hh := hcut {v}
    simp only [Finset.sum_singleton,single] at hh
    have ho := hodd v
    have h1 := abs_lt.mp (show |s v| < 2 by omega)
    simp [t,val]
    split <;> omega
  have path (a b c : V) (hp : cutCard G {a,b,c} = 5 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
      ¬(t a = t b ∧ t b = t c) := by
    obtain ⟨hc,hab,hac,hbc⟩ := hp
    rintro ⟨h1,h2⟩
    have hh := hcut {a,b,c}
    simp only [hc,Finset.sum_insert (by simp [hab,hac] : a ∉ ({b,c} : Finset V)),
      Finset.sum_insert (by simp [hbc] : b ∉ ({c} : Finset V)),Finset.sum_singleton,hv,h1,h2] at hh
    cases he : t c <;> rw [he] at hh <;> exact absurd hh (by decide)
  apply incompatible t (fun b i ↦ path _ _ _ (rim_path b i))
    (fun b d i ↦ path _ _ _ (spoke_path b d i))
  intro p hp
  have hh := hcut p.2
  simp only [hv,cut_sizes _ hp] at hh
  exact hh

end GraphPuzzles.NineHalves.Sharp
