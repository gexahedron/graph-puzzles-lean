module

public import GraphPuzzles.SignedFlowSix.RoundCubic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Lemma 2.1, Theorem 1.5 and Corollary 1.4
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Round

open LoopMultigraph

/-- Lemma 2.1. -/
theorem belowFour : BelowFourStatement := by
  intro S hS hV r hr h
  have h3 := hasNZFlow_three hS hr h
  refine ⟨⟨h3, fun k hk ↦ ?_⟩, fun x hx ↦ three_le hS hV hx, fun b hb ↦ ?_⟩
  · exact_mod_cast three_le hS hV (HasNZFlow.circular hk)
  · exact_mod_cast hb (HasNZFlow.circular h3)

/-- Values of `Φ - Φ_c` arbitrarily close to `2` occur. -/
theorem gapLower : GapFamilyStatement → GapLowerStatement := by
  intro H ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  obtain ⟨hc, hconn, hbr, -, hk, hr, -⟩ := H n (by exact_mod_cast hn0)
  refine ⟨((6 : ℕ) : ℝ) - (4 + 2 / n),
    ⟨gapGraph n, 6, _, hc, hconn, hbr, ⟨6, hk.1⟩, hk, hr, rfl⟩, ?_⟩
  have : (2 : ℝ) / n < ε := by
    rw [div_lt_iff₀ hε] at hn
    rw [div_lt_iff₀ hn0]
    linarith
  push_cast
  linarith

theorem gapSetConn_subset : gapSetConn ⊆ gapSet := by
  rintro x ⟨S, k, r, hc, -, -, h⟩
  exact ⟨S, k, r, hc, h⟩

/-- The upper bound of Theorem 1.5. -/
theorem gap_le_two (hB : BouchetBound) : (2 : ℝ) ∈ upperBounds gapSet := by
  rintro x ⟨S, k, r, hc, hadm, hk, hr, rfl⟩
  have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast hk.2 (hB S hadm)
  have hr2 : 2 ≤ r := hr.2 fun _ h ↦ h.1
  by_cases h : ∃ r', r' < 4 ∧ S.HasCircularFlow r'
  · obtain ⟨r', hr', hf⟩ := h
    have : (k : ℝ) ≤ 3 := by exact_mod_cast hk.2 (hasNZFlow_three hc hr' hf)
    linarith
  · have : 4 ≤ r := hr.2 fun r' hf ↦ not_lt.mp fun hlt ↦ h ⟨r', hlt, hf⟩
    linarith

/-- Theorem 1.5. -/
theorem supremum : GapFamilyStatement → SupremumStatement := by
  intro H hB
  have hlow : ∀ b ∈ upperBounds gapSetConn, (2 : ℝ) ≤ b := by
    intro b hb
    by_contra hlt
    obtain ⟨x, hx, h⟩ := gapLower H (2 - b) (by linarith)
    linarith [hb hx]
  exact ⟨⟨gap_le_two hB, fun b hb ↦ hlow b fun x hx ↦ hb (gapSetConn_subset hx)⟩,
    ⟨fun x hx ↦ gap_le_two hB (gapSetConn_subset hx), hlow⟩⟩

/-- Every signed graph is switching isomorphic to itself. -/
theorem switchIso_refl (S : SG) : SwitchIso S S :=
  ⟨fun _ ↦ false, ⟨Equiv.refl _, Equiv.refl _, fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl⟩,
    fun e ↦ by
      change S.neg e = xor (S.neg e) (xor false false)
      simp⟩

/-- Corollary 1.4. -/
theorem conjectures :
    GapFamilyStatement → IrreducibleRingsStatement → ConjecturesStatement := by
  intro H I
  have hgap : ∀ n : ℕ, 3 ≤ n → ∀ (k : ℕ) (r : ℝ), (gapGraph n).IsFlowNumber k →
      (gapGraph n).IsCircularFlowNumber r → 1 < (k : ℝ) - r := by
    intro n hn k r hk hr
    obtain ⟨-, -, -, -, hk', hr', -⟩ := H n (by omega)
    rw [hk.unique hk', hr.unique hr']
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : (2 : ℝ) / n < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    push_cast
    linarith
  have hfam : ∀ n : ℕ, 2 ≤ n → (gapGraph n).FlowAdmissible ∧ ¬ (gapGraph n).HasNZFlow 5 ∧
      ∀ M : SG, InM M → ¬ SwitchIso (gapGraph n) M := by
    intro n hn
    obtain ⟨-, -, -, -, hk, -, -⟩ := H n (by omega)
    refine ⟨⟨6, hk.1⟩, fun h5 ↦ absurd (hk.2 h5) (by norm_num), ?_⟩
    refine (I 3 ![(n - 1) / 2, n / 2, 0] (by norm_num)).2 ⟨1, ?_⟩
    change 1 ≤ n / 2
    omega
  refine ⟨fun hG ↦ ?_, fun hF ↦ ?_, hfam, hgap⟩
  · obtain ⟨hc, -, -, -, hk, hr, -⟩ := H 3 (by norm_num)
    exact absurd (hG _ _ _ hc ⟨6, hk.1⟩ hk hr) (not_le.mpr (hgap 3 le_rfl _ _ hk hr))
  · obtain ⟨hadm, h5, hM⟩ := hfam 2 le_rfl
    exact hM _ (hF _ hadm h5) (switchIso_refl _)

end Round
end SignedFlowSix
end GraphPuzzles
