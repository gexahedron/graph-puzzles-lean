module

public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.SixFlow.Tutte
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Circular and modular flows

* `fcRoundStatement`: rounding a real flow to an integer flow (Hoffman's theorem);
* `fcLiftStatement`: lifting a modular `(9, 2)`-flow (Tutte's lifting theorem);
* `fcModularStatement`: equivalence of the two flow conditions.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Mod

open LoopMultigraph SixFlow

universe u v

/-- Integer bounds that contain a real flow up to an error `δ` on every edge, where
`δ |E| < 1`, contain an integer flow. -/
theorem exists_flow_of_near {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} (l u : E → ℤ) (hlu : ∀ e, l e ≤ u e) (δ : ℝ)
    (hδ : 0 ≤ δ) (hE : δ * (Fintype.card E : ℝ) < 1) (φ : E → ℝ) (hφ : IsFlow G φ)
    (hb : ∀ e, (l e : ℝ) - δ ≤ φ e ∧ φ e ≤ u e + δ) :
    ∃ ψ : E → ℤ, IsFlow G ψ ∧ ∀ e, l e ≤ ψ e ∧ ψ e ≤ u e := by
  have hcut : CutCondition G l u fun _ ↦ 0 := by
    intro Y
    have h0 : ∑ w ∈ Y, div G φ w = 0 := Finset.sum_eq_zero fun w _ ↦ hφ w
    rw [sum_div_eq_cross, ← Finset.sum_sub_distrib] at h0
    have h1 : ∑ e, (((if G.endAt e 0 ∈ Y ∧ G.endAt e 1 ∉ Y then φ e else 0) -
        if G.endAt e 0 ∉ Y ∧ G.endAt e 1 ∈ Y then φ e else 0) - δ) ≤
        ∑ e, (capTerm G l u Y e : ℝ) := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have h := hb e
      unfold capTerm
      by_cases h0 : G.endAt e 0 ∈ Y <;> by_cases h1 : G.endAt e 1 ∈ Y <;>
        simp [h0, h1] <;> linarith
    rw [Finset.sum_sub_distrib, h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (-1 : ℝ) < (cap G l u Y : ℤ) := by
      unfold cap
      push_cast
      linarith
    have h3 : (-1 : ℤ) < cap G l u Y := by exact_mod_cast h2
    rw [Finset.sum_const_zero]
    omega
  obtain ⟨ψ, h1, h2⟩ := hoffman (G := G) l u hlu (fun _ ↦ 0) (by simp) hcut
  exact ⟨ψ, h2, h1⟩

/-- **Rounding** (Lemma 2.1 of [U26b] with an error term). -/
theorem fcRoundStatement : FcRoundStatement.{u, v} := by
  intro V E _ _ _ _ G a b δ φ ha hδ hE hφ hb
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hab : E → a ≤ b := by
    intro e
    have hc : (1 : ℝ) ≤ Fintype.card E := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
    have h1 : δ ≤ δ * (Fintype.card E : ℝ) := le_mul_of_one_le_right hδ hc
    have h2 := hb e
    have h3 : (a : ℝ) < b + 1 := by linarith [h2.1, h2.2]
    have h4 : a < b + 1 := by exact_mod_cast h3
    omega
  obtain ⟨ψ, h1, h2⟩ := exists_flow_of_near (G := G) (fun e ↦ if 0 ≤ φ e then a else -b)
    (fun e ↦ if 0 ≤ φ e then b else -a)
    (fun e ↦ by have := hab e; split_ifs <;> omega) δ hδ hE φ hφ (fun e ↦ by
      obtain ⟨h1, h2⟩ := hb e
      split_ifs with h
      · rw [abs_of_nonneg h] at h1 h2
        constructor <;> linarith
      · rw [abs_of_neg (not_le.mp h)] at h1 h2
        push_cast
        constructor <;> linarith)
  refine ⟨ψ, h1, fun e ↦ ?_⟩
  have h := h2 e
  have h3 := hab e
  split_ifs at h
  · rw [abs_of_nonneg (by omega)]
    exact h
  · rw [abs_of_nonpos (by omega)]
    omega

/-- An integer has its residue modulo `9` in `S` if its absolute value is in `{2, …, 7}`. -/
theorem intCast_mem_S9 {x : ℤ} (h : 2 ≤ |x| ∧ |x| ≤ 7) : (x : ZMod 9) ∈ S9 := by
  have h1 : (((x : ZMod 9).val : ℕ) : ℤ) = x % 9 := by
    exact_mod_cast ZMod.val_intCast (n := 9) x
  simp only [S9, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases abs_cases x with h2 | h2 <;> omega

/-- An integer smaller than `9` in absolute value whose residue modulo `9` lies in `S` has
absolute value in `{2, …, 7}`. -/
theorem abs_of_intCast_mem_S9 {x : ℤ} (h : (x : ZMod 9) ∈ S9) (hx : |x| < 9) :
    2 ≤ |x| ∧ |x| ≤ 7 := by
  have h1 : (((x : ZMod 9).val : ℕ) : ℤ) = x % 9 := by
    exact_mod_cast ZMod.val_intCast (n := 9) x
  simp only [S9, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases abs_cases x with h2 | h2 <;> omega

/-- **Lifting** at modulus nine. -/
theorem fcLiftStatement : FcLiftStatement.{u, v} := by
  intro V E _ _ _ _ G φ hφ hS
  obtain ⟨ψ, h1, h2, h3⟩ := tutte_lift_zmod 9 φ hφ
  refine ⟨ψ, h1, fun e ↦ ⟨h2 e, abs_of_intCast_mem_S9 ?_ (by exact_mod_cast h3 e)⟩⟩
  rw [h2 e]
  exact hS e

/-- **Modular**. -/
theorem fcModularStatement : FcModularStatement.{u, v} := by
  intro V E _ _ _ _ G
  constructor
  · rintro ⟨φ, hφ, hb⟩
    obtain ⟨ψ, h1, h2⟩ := fcRoundStatement V E G 2 7 0 (fun e ↦ 2 * φ e) (by norm_num) le_rfl
      (by simp) (hφ.map (AddMonoidHom.mulLeft (2 : ℝ))) (fun e ↦ by
        have h := hb e
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast
        constructor <;> linarith [h.1, h.2])
    exact ⟨fun e ↦ (ψ e : ZMod 9), h1.map (Int.castAddHom (ZMod 9)),
      fun e ↦ intCast_mem_S9 (h2 e)⟩
  · rintro ⟨φ, hφ, hS⟩
    obtain ⟨ψ, h1, h2⟩ := fcLiftStatement V E G φ hφ hS
    refine ⟨fun e ↦ 1 / 2 * (ψ e : ℝ),
      (h1.map (Int.castAddHom ℝ)).map (AddMonoidHom.mulLeft (1 / 2 : ℝ)), fun e ↦ ?_⟩
    obtain ⟨-, h3, h4⟩ := h2 e
    have h3' : (2 : ℝ) ≤ |(ψ e : ℝ)| := by exact_mod_cast h3
    have h4' : |(ψ e : ℝ)| ≤ 7 := by exact_mod_cast h4
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    constructor <;> linarith

end S13Mod
end NineHalves
end GraphPuzzles
