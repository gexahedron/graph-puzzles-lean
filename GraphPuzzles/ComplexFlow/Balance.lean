module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Lemma 3.2 (balance) of the paper, from the properties of `g`

Lemma 3.1 (arcbound) provides a function `g` with a list of properties.  Lemma 3.2 derives,
from these properties alone, that the three arcs subtend equal angles.  We formalize the
properties as the structure `GProps` and prove Lemma 3.2 as a statement about real numbers.

Indexing.  For chord `i` (`i : Fin 3`), `A i` is the deficit of the side `Y_i X_i`, which is
the last side of arc `i - 1`, and `B i` is the deficit of the side `Y_{i+1} Z_{i+1}`, which is
the first side of arc `i + 1`.  Thus arc `i` has first side of deficit `B (i - 1)` and last
side of deficit `A (i + 1)`.
-/

namespace GraphPuzzles.ComplexFlow

open Finset

/-- The properties of the function `g` listed in Lemma 3.1 (arcbound) that are used in the
proof of Lemma 3.2. -/
structure GProps (g : ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ g p
  le_one : ∀ p, g p ≤ 1
  zero : g 0 = 0
  antitoneNeg : AntitoneOn g (Set.Iic 0)
  mono : MonotoneOn g (Set.Icc 0 M)
  concave : ConcaveOn ℝ (Set.Icc 0 M) g
  M_gt : 4 < M
  M_lt : M < 4.1
  g_three_halves : 11 / 20 < g (3 / 2)
  g_M_sub_one : 11 / 12 < g (M - 1)
  g_M : g M = 1
  tail_ge : ∀ p, M ≤ p → 0.74 ≤ g p
  tail : ∀ μ ν, 0 ≤ μ → 0 ≤ ν → 1 - g (M + μ + ν) ≤ μ / 6 + 3 / 4 * g (-ν)
  tail_strict : ∀ μ ν, 0 ≤ μ → 0 ≤ ν → 0 < μ + ν →
    1 - g (M + μ + ν) < μ / 6 + 3 / 4 * g (-ν)

namespace GProps

variable {g : ℝ → ℝ} {M : ℝ} (hg : GProps g M)
include hg

/-- Concavity between two points of `[0, M]`, in interpolation form. -/
theorem interp {x y θ : ℝ} (hx : x ∈ Set.Icc 0 M) (hy : y ∈ Set.Icc 0 M) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : (1 - θ) * g x + θ * g y ≤ g ((1 - θ) * x + θ * y) := by
  have := hg.concave.2 hx hy (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0 (by ring)
  simpa [smul_eq_mul] using this

omit hg in
theorem memI {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ M) : x ∈ Set.Icc 0 M := ⟨h0, h1⟩

/-- The chord inequality of a concave function. -/
theorem chord {x y z : ℝ} (hx : x ∈ Set.Icc 0 M) (hy : y ∈ Set.Icc 0 M) (hxy : x < y)
    (hxz : x ≤ z) (hzy : z ≤ y) : (y - z) * g x + (z - x) * g y ≤ (y - x) * g z := by
  have hd : 0 < y - x := by linarith
  set θ := (z - x) / (y - x) with hθ
  have hθd : θ * (y - x) = z - x := div_mul_cancel₀ _ hd.ne'
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
  have h := hg.interp hx hy hθ0 hθ1
  have hpt : (1 - θ) * x + θ * y = z := by linear_combination hθd
  rw [hpt] at h
  have : (y - x) * ((1 - θ) * g x + θ * g y) = (y - z) * g x + (z - x) * g y := by
    linear_combination (g y - g x) * hθd
  rw [← this]
  exact mul_le_mul_of_nonneg_left h hd.le

/-- A concave function vanishing at `0` lies above its chord from `0`. -/
theorem ge_ratio {t y : ℝ} (ht0 : 0 ≤ t) (hty : t ≤ y) (hyM : y ≤ M) (hy0 : 0 < y) :
    t * g y ≤ y * g t := by
  have h := hg.chord (x := 0) (y := y) (z := t) (memI le_rfl (by linarith))
    (memI (by linarith) hyM) hy0 ht0 hty
  rw [hg.zero] at h
  linarith

theorem g_M_sub_two : 2 / 3 < g (M - 2) := by
  have hM4 := hg.M_gt
  have hM41 := hg.M_lt
  have h := hg.chord (x := 3 / 2) (y := M - 1) (z := M - 2) (memI (by norm_num) (by linarith))
    (memI (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith)
  have h1 := hg.g_three_halves
  have h2 := hg.g_M_sub_one
  nlinarith [mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < M - 2 - 3 / 2)]

/-- Concavity between `M - 2` and `M`: `g (M - d) ≥ 1 - d / 6` for `0 ≤ d ≤ 2`. -/
theorem g_M_sub_ge {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) : 1 - d / 6 ≤ g (M - d) := by
  have hM4 := hg.M_gt
  have h := hg.chord (x := M - 2) (y := M) (z := M - d) (memI (by linarith) (by linarith))
    (memI (by linarith) le_rfl) (by linarith) (by linarith) (by linarith)
  rw [hg.g_M] at h
  have := hg.g_M_sub_two
  nlinarith

/-- Concavity between `M - 1` and `M`. -/
theorem one_sub_le_of_near_M {p : ℝ} (hp1 : M - 1 ≤ p) (hpM : p ≤ M) :
    1 - g p ≤ (M - p) * (1 - g (M - 1)) := by
  have hM4 := hg.M_gt
  have h := hg.chord (x := M - 1) (y := M) (z := p) (memI (by linarith) (by linarith))
    (memI (by linarith) le_rfl) (by linarith) hp1 hpM
  rw [hg.g_M] at h
  nlinarith

/-- A concave function vanishing at `0` is subadditive. -/
theorem subadd {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ M) :
    g (p + q) ≤ g p + g q := by
  rcases eq_or_lt_of_le (add_nonneg hp hq) with h0 | hpos
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hp0; subst hq0; simp [hg.zero]
  · have h1 := hg.ge_ratio hp (by linarith) hpq hpos
    have h2 := hg.ge_ratio hq (by linarith) hpq hpos
    have : (p + q) * g (p + q) ≤ (p + q) * (g p + g q) := by linarith
    exact le_of_mul_le_mul_left this hpos

/-- `g` is at least `11 / 20` from `3 / 2` on. -/
theorem gt_of_ge_three_halves {t : ℝ} (ht : 3 / 2 ≤ t) : 11 / 20 < g t := by
  have hM4 := hg.M_gt
  by_cases htM : t ≤ M
  · exact lt_of_lt_of_le hg.g_three_halves
      (hg.mono (memI (by norm_num) (by linarith)) (memI (by linarith) htM) ht)
  · have := hg.tail_ge t (by linarith)
    linarith

/-- `g (t) ≥ 11 t / 30` on `[0, 3/2]`. -/
theorem ge_linear_three_halves {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 3 / 2) : 11 * t / 30 ≤ g t := by
  have hM4 := hg.M_gt
  have h := hg.ge_ratio ht0 ht (by linarith) (by norm_num)
  have h2 := hg.g_three_halves
  nlinarith

/-- `g (t) > 11 / 30` for `t > 1`. -/
theorem gt_of_one_lt {t : ℝ} (ht : 1 < t) : 11 / 30 < g t := by
  by_cases h : t ≤ 3 / 2
  · have := hg.ge_linear_three_halves (by linarith) h
    linarith
  · have := hg.gt_of_ge_three_halves (le_of_not_ge h)
    linarith

/-- `g (t) > 1 / 2` for `t > 41 / 30`. -/
theorem gt_half {t : ℝ} (ht : 41 / 30 < t) : 1 / 2 < g t := by
  by_cases h : t ≤ 3 / 2
  · have := hg.ge_linear_three_halves (by linarith) h
    linarith
  · have := hg.gt_of_ge_three_halves (le_of_not_ge h)
    linarith

/-- Concavity between `3/2` and `M - 1`, at `t₀ = (M + 1) / 2`. -/
theorem g_t0 : 0.79 < g ((M + 1) / 2) := by
  have hM4 := hg.M_gt
  have hM41 := hg.M_lt
  have h := hg.chord (x := 3 / 2) (y := M - 1) (z := (M + 1) / 2)
    (memI (by norm_num) (by linarith)) (memI (by linarith) (by linarith)) (by linarith)
    (by linarith) (by linarith)
  have h1 := hg.g_three_halves
  have h2 := hg.g_M_sub_one
  nlinarith [mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < (M + 1) / 2 - 3 / 2),
    mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < M - 1 - (M + 1) / 2)]

/-- `g (t) ≥ 3 t / 10` on `[0, (M + 1) / 2]`. -/
theorem ge_three_tenths {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (M + 1) / 2) : 3 * t / 10 ≤ g t := by
  have hM4 := hg.M_gt
  have hM41 := hg.M_lt
  have h := hg.ge_ratio ht0 ht (by linarith) (by linarith)
  have h2 := hg.g_t0
  nlinarith

/-- `g (t) ≥ 3 t₊ / 10` for `t ≤ (M + 1) / 2`. -/
theorem ge_three_tenths_pos {t : ℝ} (ht : t ≤ (M + 1) / 2) : 3 * max t 0 / 10 ≤ g t := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]; exact hg.ge_three_tenths h ht
  · rw [max_eq_right h]; simpa using hg.nonneg t

theorem g_two : 4 / 7 < g 2 := by
  have hM4 := hg.M_gt
  have hM41 := hg.M_lt
  have h := hg.chord (x := 3 / 2) (y := M - 1) (z := 2)
    (memI (by norm_num) (by linarith)) (memI (by linarith) (by linarith)) (by linarith)
    (by linarith) (by linarith)
  have h1 := hg.g_three_halves
  have h2 := hg.g_M_sub_one
  nlinarith [mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < 2 - 3 / 2),
    mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < M - 1 - 2)]

/-- Display `eq:own`: `g p + g q ≥ 1 - d / 6` when `p + q = M - d`, `0 ≤ d ≤ 2`. -/
theorem own {p q d : ℝ} (hqp : q ≤ p) (hs : p + q = M - d) (hd0 : 0 ≤ d) (hd2 : d ≤ 2) :
    1 - d / 6 ≤ g p + g q := by
  have hM4 := hg.M_gt
  have hMd := hg.g_M_sub_ge hd0 hd2
  rcases le_or_gt 0 q with hq | hq
  · -- both nonnegative: subadditivity
    have hp : 0 ≤ p := le_trans hq hqp
    have := hg.subadd hp hq (by linarith)
    rw [hs] at this
    linarith
  · rcases le_or_gt p M with hpM | hpM
    · -- `q < 0`, `p ≤ M`: monotonicity
      have hmono := hg.mono (memI (by linarith) (by linarith)) (memI (by linarith) hpM)
        (by linarith : M - d ≤ p)
      have := hg.nonneg q
      linarith
    · -- `p > M`: the tail bound with `μ = 0`
      have hν : 0 ≤ p - M := by linarith
      have ht := hg.tail 0 (p - M) le_rfl hν
      have hpt : M + 0 + (p - M) = p := by ring
      rw [hpt] at ht
      have hanti := hg.antitoneNeg (show q ∈ Set.Iic (0 : ℝ) from hq.le)
        (show -(p - M) ∈ Set.Iic (0 : ℝ) by simp; linarith) (by linarith : q ≤ -(p - M))
      have := hg.nonneg q
      have := hg.nonneg (-(p - M))
      linarith

/-- Display `eq:sigma`, in interpolation form at the two ends. -/
theorem sigma_bound {σ t : ℝ} (hσ1 : M - 1 ≤ σ) (hσM : σ ≤ M) (ht0 : 0 ≤ t) (ht : t ≤ σ / 2) :
    1 - (M - σ) / 12 ≤ g (σ - t) + 3 / 4 * g t ∧
      ((t ≠ 0 ∨ σ ≠ M) → 1 - (M - σ) / 12 < g (σ - t) + 3 / 4 * g t) := by
  have hM4 := hg.M_gt
  have hM41 := hg.M_lt
  have hσ0 : 0 < σ := by linarith
  -- value at `0`
  have h0 : 1 - (M - σ) / 12 ≤ g σ ∧ (σ ≠ M → 1 - (M - σ) / 12 < g σ) := by
    have := hg.one_sub_le_of_near_M hσ1 hσM
    have h2 := hg.g_M_sub_one
    refine ⟨by nlinarith, fun hne => ?_⟩
    have : 0 < M - σ := lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))
    nlinarith
  -- value at `σ / 2`
  have hhalf : 1 - (M - σ) / 12 < 7 / 4 * g (σ / 2) := by
    have hend1 : 1 - 1 / 12 < 7 / 4 * g ((M - 1) / 2) := by
      have := hg.gt_of_ge_three_halves (by linarith : (3 : ℝ) / 2 ≤ (M - 1) / 2)
      linarith
    have hend2 : 1 < 7 / 4 * g (M / 2) := by
      have hmono := hg.mono (memI (by norm_num) (by linarith))
        (memI (by linarith) (by linarith)) (by linarith : (2 : ℝ) ≤ M / 2)
      have := hg.g_two
      linarith
    have h := hg.chord (x := (M - 1) / 2) (y := M / 2) (z := σ / 2)
      (memI (by linarith) (by linarith)) (memI (by linarith) (by linarith)) (by linarith)
      (by linarith) (by linarith)
    rcases le_total σ (M - 1 / 2) with hs | hs
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < M - σ) (by linarith : (0 : ℝ) <
        7 / 4 * g ((M - 1) / 2) - 11 / 12), mul_nonneg (by linarith : (0 : ℝ) ≤ σ - M + 1)
        (by linarith : (0 : ℝ) ≤ 7 / 4 * g (M / 2) - 1)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M - σ) (by linarith : (0 : ℝ) ≤
        7 / 4 * g ((M - 1) / 2) - 11 / 12), mul_pos (by linarith : (0 : ℝ) < σ - M + 1)
        (by linarith : (0 : ℝ) < 7 / 4 * g (M / 2) - 1)]
  -- concavity in `t`
  have hc1 := hg.chord (x := σ / 2) (y := σ) (z := σ - t) (memI (by linarith) (by linarith))
    (memI hσ0.le hσM) (by linarith) (by linarith) (by linarith)
  have hc2 := hg.chord (x := 0) (y := σ / 2) (z := t) (memI le_rfl (by linarith))
    (memI (by linarith) (by linarith)) (by linarith) ht0 ht
  rw [hg.zero] at hc2
  -- `(σ / 2) * (φ t) ≥ (σ/2 - t) φ(0) + t φ(σ/2)` with `φ t = g (σ - t) + 3/4 g t`
  have hcomb : (σ / 2 - t) * g σ + t * (7 / 4 * g (σ / 2)) ≤
      σ / 2 * (g (σ - t) + 3 / 4 * g t) := by
    nlinarith
  have hσ2 : 0 < σ / 2 := by linarith
  refine ⟨?_, fun hne => ?_⟩
  · have : σ / 2 * (1 - (M - σ) / 12) ≤ σ / 2 * (g (σ - t) + 3 / 4 * g t) := by
      nlinarith [h0.1]
    exact le_of_mul_le_mul_left this hσ2
  · rcases hne with htne | hσne
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
      have : σ / 2 * (1 - (M - σ) / 12) < σ / 2 * (g (σ - t) + 3 / 4 * g t) := by
        nlinarith [h0.1]
      exact lt_of_mul_lt_mul_left this hσ2.le
    · have hgs := h0.2 hσne
      have : σ / 2 * (1 - (M - σ) / 12) < σ / 2 * (g (σ - t) + 3 / 4 * g t) := by
        rcases eq_or_lt_of_le ht0 with ht' | ht'
        · rw [← ht'] at hcomb ⊢
          nlinarith
        · nlinarith [mul_pos ht' (by linarith : (0 : ℝ) < 7 / 4 * g (σ / 2) - (1 - (M - σ) / 12)),
            mul_nonneg (by linarith : (0 : ℝ) ≤ σ / 2 - t)
              (by linarith : (0 : ℝ) ≤ g σ - (1 - (M - σ) / 12))]
      exact lt_of_mul_lt_mul_left this hσ2.le

/-- Display `eq:balance`: for `-1 ≤ d ≤ 1`, `p + q = M - d` and `q ≤ p`,
`1 - g p ≤ d₊ / 12 + (-d)₊ / 6 + 3 g q / 4`, with equality only when `d = q = 0`. -/
theorem balance_ineq {p q d : ℝ} (hqp : q ≤ p) (hs : p + q = M - d) (hd1 : -1 ≤ d)
    (hd2 : d ≤ 1) :
    1 - g p ≤ max d 0 / 12 + max (-d) 0 / 6 + 3 / 4 * g q ∧
      ((d ≠ 0 ∨ q ≠ 0) → 1 - g p < max d 0 / 12 + max (-d) 0 / 6 + 3 / 4 * g q) := by
  have hM4 := hg.M_gt
  have hgq := hg.nonneg q
  have hmd : 0 ≤ max d 0 := le_max_right _ _
  have hmnd : 0 ≤ max (-d) 0 := le_max_right _ _
  -- the strict version implies the weak one
  suffices H : 1 - g p < max d 0 / 12 + max (-d) 0 / 6 + 3 / 4 * g q ∨ (d = 0 ∧ q = 0 ∧
      1 - g p ≤ max d 0 / 12 + max (-d) 0 / 6 + 3 / 4 * g q) by
    rcases H with H | ⟨hd, hq, H⟩
    · exact ⟨H.le, fun _ => H⟩
    · exact ⟨H, fun h => by rcases h with h | h <;> contradiction⟩
  rcases lt_or_ge M p with hpM | hpM
  · -- Case `p > M`.
    left
    have hpos : 0 < -d - q := by linarith
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min (max (-d) 0) (p - M) := ⟨_, rfl⟩
    have hμ0 : 0 ≤ μ := hμ ▸ le_min hmnd (by linarith)
    have hμ1 : μ ≤ max (-d) 0 := hμ ▸ min_le_left _ _
    have hμ2 : μ ≤ p - M := hμ ▸ min_le_right _ _
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = p - M - μ := ⟨_, rfl⟩
    have hν0 : 0 ≤ ν := by linarith
    have hνq : ν ≤ max (-q) 0 := by
      rcases le_total (max (-d) 0) (p - M) with h | h
      · rw [min_eq_left h] at hμ
        have : -d ≤ max (-d) 0 := le_max_left _ _
        have : -q ≤ max (-q) 0 := le_max_left _ _
        linarith
      · rw [min_eq_right h] at hμ
        have : 0 ≤ max (-q) 0 := le_max_right _ _
        linarith
    have ht := hg.tail_strict μ ν hμ0 hν0 (by linarith)
    have hpt : M + μ + ν = p := by rw [hν]; ring
    rw [hpt] at ht
    have hgν : g (-ν) ≤ g q := by
      rcases le_or_gt 0 q with hq0 | hq0
      · have : ν = 0 := le_antisymm (by simpa [max_eq_right (by linarith : -q ≤ 0)] using hνq) hν0
        rw [this, neg_zero, hg.zero]; exact hgq
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -q)] at hνq
        exact hg.antitoneNeg (show q ∈ Set.Iic (0 : ℝ) from hq0.le)
          (show -ν ∈ Set.Iic (0 : ℝ) by simp; linarith) (by linarith)
    nlinarith
  · rcases lt_or_ge q 0 with hq0 | hq0
    · -- Case `p ≤ M`, `q < 0`.
      left
      have hdpos : 0 < d := by linarith
      have hp1 : M - 1 ≤ p := by linarith
      have h1 := hg.one_sub_le_of_near_M hp1 hpM
      have h2 := hg.g_M_sub_one
      rw [max_eq_left hdpos.le, max_eq_right (by linarith : -d ≤ 0)]
      have hgq' : 0 < g q ∨ g q = 0 := (lt_or_eq_of_le hgq).imp_right Eq.symm
      have : (M - p) * (1 - g (M - 1)) < d / 12 := by
        rcases eq_or_lt_of_le (by linarith : 0 ≤ M - p) with h | h
        · rw [← h]; linarith
        · nlinarith
      linarith
    · -- Case `0 ≤ q ≤ p ≤ M`.
      rcases le_or_gt 0 d with hd0 | hd0
      · -- `d ≥ 0`: `σ = M - d`, `t = q`
        have hσ := hg.sigma_bound (σ := M - d) (t := q) (by linarith) (by linarith) hq0
          (by linarith)
        rw [max_eq_left hd0, max_eq_right (by linarith : -d ≤ 0)]
        have hpq : M - d - q = p := by linarith
        rw [hpq] at hσ
        by_cases hdq : d = 0 ∧ q = 0
        · right
          refine ⟨hdq.1, hdq.2, ?_⟩
          have := hσ.1
          linarith
        · left
          have hne : q ≠ 0 ∨ M - d ≠ M := by
            by_contra hcon
            push Not at hcon
            exact hdq ⟨by linarith [hcon.2], hcon.1⟩
          have := hσ.2 hne
          linarith
      · -- `d < 0`: shrink proportionally
        left
        have hsum : M < p + q := by linarith
        have hpq0 : 0 < p + q := by linarith
        set k := M / (p + q) with hk
        have hk0 : 0 ≤ k := div_nonneg (by linarith) hpq0.le
        have hk1 : k ≤ 1 := (div_le_one hpq0).2 hsum.le
        have hσ := hg.sigma_bound (σ := M) (t := k * q) (by linarith) le_rfl
          (mul_nonneg hk0 hq0) (by
            have : k * q ≤ k * p := mul_le_mul_of_nonneg_left hqp hk0
            have hkpq : k * p + k * q = M := by rw [hk]; field_simp
            linarith)
        have hkpq : M - k * q = k * p := by
          have : k * p + k * q = M := by rw [hk]; field_simp
          linarith
        rw [hkpq] at hσ
        have hmp := hg.mono (memI (mul_nonneg hk0 (le_trans hq0 hqp))
          (by have := mul_le_mul_of_nonneg_left hqp hk0
              have : k * p + k * q = M := by rw [hk]; field_simp
              nlinarith [mul_nonneg hk0 hq0]))
          (memI (le_trans hq0 hqp) hpM)
          (by nlinarith [le_trans hq0 hqp] : k * p ≤ p)
        have hmq := hg.mono (memI (mul_nonneg hk0 hq0) (by nlinarith))
          (memI hq0 (by linarith)) (by nlinarith : k * q ≤ q)
        rw [max_eq_right hd0.le, max_eq_left (by linarith : (0 : ℝ) ≤ -d)]
        have := hσ.1
        nlinarith

end GProps

/-! ### Index arithmetic in `Fin 3` -/

theorem fin3_sum (h : Fin 3 → ℝ) (i : Fin 3) : h i + h (i - 1) + h (i + 1) = h 0 + h 1 + h 2 := by
  fin_cases i
  · show h 0 + h 2 + h 1 = _; ring
  · show h 1 + h 0 + h 2 = _; ring
  · show h 2 + h 1 + h 0 = _; ring

theorem fin3_neg_sub (i : Fin 3) : -(i - 1) = -i + 1 := by fin_cases i <;> rfl
theorem fin3_neg_add (i : Fin 3) : -(i + 1) = -i - 1 := by fin_cases i <;> rfl
theorem fin3_sub_sub (i : Fin 3) : i - 1 - 1 = i + 1 := by fin_cases i <;> rfl
theorem fin3_add_add (i : Fin 3) : i + 1 + 1 = i - 1 := by fin_cases i <;> rfl
theorem fin3_sub_add (i : Fin 3) : i - 1 + 1 = i := by fin_cases i <;> rfl
theorem fin3_add_sub (i : Fin 3) : i + 1 - 1 = i := by fin_cases i <;> rfl
theorem fin3_neg_neg (i : Fin 3) : - -i = i := by fin_cases i <;> rfl

/-- Hypotheses of Lemma 3.2 on the arc data: excesses `h i ≥ 0` summing to `3`, the chord
relations `eq:sum`, and the bounds `eq:single`, `eq:double` of Lemma 3.1. -/
structure ArcData (g : ℝ → ℝ) (M : ℝ) (h A B : Fin 3 → ℝ) : Prop where
  h_nonneg : ∀ i, 0 ≤ h i
  h_sum : h 0 + h 1 + h 2 = 3
  chord : ∀ i, A i + B i = M + 1 - h i
  single : ∀ i, g (B (i - 1)) + g (A (i + 1)) ≤ h i
  double : ∀ i, 1 ≤ B (i - 1) → 1 ≤ A (i + 1) →
    (min (B (i - 1)) (10 / 3) + min (A (i + 1)) (10 / 3)) / 3 ≤ h i

namespace ArcData

variable {g : ℝ → ℝ} {M : ℝ} {h A B : Fin 3 → ℝ}

theorem h_le_three (hd : ArcData g M h A B) (i : Fin 3) : h i ≤ 3 := by
  have := hd.h_sum; have := hd.h_nonneg 0; have := hd.h_nonneg 1; have := hd.h_nonneg 2
  fin_cases i <;> simp <;> linarith

/-- The data seen from the reflected indexing `i ↦ -i`, which exchanges `A` and `B`. -/
theorem reflect (hd : ArcData g M h A B) :
    ArcData g M (fun i => h (-i)) (fun i => B (-i)) (fun i => A (-i)) where
  h_nonneg i := hd.h_nonneg _
  h_sum := by
    have := hd.h_sum
    show h 0 + h 2 + h 1 = 3
    linarith
  chord i := by have := hd.chord (-i); linarith
  single i := by
    have := hd.single (-i)
    simp only [fin3_neg_sub, fin3_neg_add]; linarith
  double i h1 h2 := by
    simp only [fin3_neg_sub, fin3_neg_add] at h1 h2 ⊢
    have := hd.double (-i) h2 h1
    linarith [min_comm (B (-i - 1)) (10 / 3)]

end ArcData

/-- No arc contains the larger-deficit sides of both of the other chords
(first part of the proof of Lemma 3.2). Arc `i` contains the `B`-side of chord `i - 1` and the
`A`-side of chord `i + 1`. -/
theorem no_two_p_sides {g : ℝ → ℝ} {M : ℝ} {h A B : Fin 3 → ℝ} (hg : GProps g M)
    (hd : ArcData g M h A B) (i : Fin 3) (hj : A (i - 1) ≤ B (i - 1))
    (hk : B (i + 1) ≤ A (i + 1)) : False := by
  have hM4 := hg.M_gt
  have hM41 := hg.M_lt
  have hji := fin3_sub_sub i
  have hki := fin3_add_add i
  have hj1 := fin3_sub_add i
  have hk1 := fin3_add_sub i
  have hsum3 : h i + h (i - 1) + h (i + 1) = 3 := by
    rw [fin3_sum]; exact hd.h_sum
  have hhj := hd.h_nonneg (i - 1)
  have hhk := hd.h_nonneg (i + 1)
  have hhi := hd.h_nonneg i
  -- (a), (b)
  have hpj : (M + 1 - h (i - 1)) / 2 ≤ B (i - 1) := by have := hd.chord (i - 1); linarith
  have hpk : (M + 1 - h (i + 1)) / 2 ≤ A (i + 1) := by have := hd.chord (i + 1); linarith
  have hmj : (M + 1 - h (i - 1)) / 2 ≤ min (B (i - 1)) (10 / 3) := le_min hpj (by linarith)
  have hmk : (M + 1 - h (i + 1)) / 2 ≤ min (A (i + 1)) (10 / 3) := le_min hpk (by linarith)
  -- (c)
  have hdb := hd.double i (by have := hd.h_le_three (i - 1); linarith)
    (by have := hd.h_le_three (i + 1); linarith)
  have hh75 : 7 / 5 < h i := by linarith
  -- (d), (e)
  have hqj : 10 / 3 - min (B (i - 1)) (10 / 3) ≤ max (A (i - 1)) 0 := by
    have := hd.chord (i - 1)
    rcases le_total (B (i - 1)) (10 / 3) with hb | hb
    · rw [min_eq_left hb]; have := le_max_left (A (i - 1)) 0; linarith
    · rw [min_eq_right hb]; simp
  have hqk : 10 / 3 - min (A (i + 1)) (10 / 3) ≤ max (B (i + 1)) 0 := by
    have := hd.chord (i + 1)
    rcases le_total (A (i + 1)) (10 / 3) with ha | ha
    · rw [min_eq_left ha]; have := le_max_left (B (i + 1)) 0; linarith
    · rw [min_eq_right ha]; simp
  -- (f)
  have hgqj := hg.ge_three_tenths_pos (t := A (i - 1)) (by have := hd.chord (i - 1); linarith)
  have hgqk := hg.ge_three_tenths_pos (t := B (i + 1)) (by have := hd.chord (i + 1); linarith)
  -- (g)
  have hsj := hd.single (i - 1)
  have hsk := hd.single (i + 1)
  rw [hji] at hsj
  rw [hk1, hki] at hsk
  rw [hj1] at hsj
  have hown : 1 - (h i - 1) / 6 ≤ g (A i) + g (B i) := by
    have hc := hd.chord i
    rcases le_total (B i) (A i) with hab | hab
    · exact hg.own (d := h i - 1) hab (by linarith) (by linarith)
        (by have := hd.h_le_three i; linarith)
    · have := hg.own (d := h i - 1) hab (by linarith) (by linarith)
        (by have := hd.h_le_three i; linarith)
      linarith
  -- (h), (i)
  have hpos : 0 ≤ max (A (i - 1)) 0 + max (B (i + 1)) 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  rcases le_or_gt (h i) (20 / 9) with hle | hgt
  · nlinarith
  · nlinarith

/-- Second part of the proof of Lemma 3.2 in the case where every chord has its larger deficit
on its `A`-side. -/
theorem balance_caseA {g : ℝ → ℝ} {M : ℝ} {h A B : Fin 3 → ℝ} (hg : GProps g M)
    (hd : ArcData g M h A B) (hBA : ∀ i, B i ≤ A i) :
    ∀ i, h i = 1 ∧ A i = M ∧ B i = 0 := by
  have hM4 := hg.M_gt
  have hM41 := hg.M_lt
  have hsum := hd.h_sum
  have hnn := hd.h_nonneg
  have hle3 := hd.h_le_three
  -- (a)
  have harc : ∀ i, g (A (i + 1)) ≤ h i := fun i => by
    have := hd.single i; have := hg.nonneg (B (i - 1)); linarith
  -- (b)
  have hpA : ∀ j, (M + 1 - h j) / 2 ≤ A j := fun j => by
    have := hd.chord j; have := hBA j; linarith
  -- (c)
  have hh1 : ∀ i, 11 / 30 < h i := fun i => by
    have := hg.gt_of_one_lt (t := A (i + 1)) (by have := hpA (i + 1); have := hle3 (i + 1); linarith)
    have := harc i; linarith
  have hsum' : ∀ i, h i + h (i + 1) + h (i - 1) = 3 := fun i => by
    have := fin3_sum h i; linarith
  -- (d)
  have hh2 : ∀ i, 1 / 2 < h i := fun i => by
    have hA : 41 / 30 < A (i + 1) := by
      have := hpA (i + 1)
      have := hh1 (i + 1 + 1); have := hh1 (i + 1 - 1)
      have := hsum' (i + 1)
      linarith
    have := hg.gt_half hA
    have := harc i; linarith
  have hd1 : ∀ i, -1 ≤ h i - 1 ∧ h i - 1 ≤ 1 := fun i => by
    have := hh2 (i + 1); have := hh2 (i - 1); have := hsum' i; have := hnn i
    constructor <;> linarith
  -- (e)
  have hbal : ∀ i, 1 - g (A i) ≤ max (h i - 1) 0 / 12 + max (-(h i - 1)) 0 / 6 + 3 / 4 * g (B i) ∧
      ((h i - 1 ≠ 0 ∨ B i ≠ 0) →
        1 - g (A i) < max (h i - 1) 0 / 12 + max (-(h i - 1)) 0 / 6 + 3 / 4 * g (B i)) :=
    fun i => hg.balance_ineq (hBA i) (by have := hd.chord i; linarith) (hd1 i).1 (hd1 i).2
  -- (f)
  have e : ∀ x : ℝ, max x 0 = x + max (-x) 0 := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have hD : max (h 0 - 1) 0 + max (h 1 - 1) 0 + max (h 2 - 1) 0 =
      max (-(h 0 - 1)) 0 + max (-(h 1 - 1)) 0 + max (-(h 2 - 1)) 0 := by
    rw [e (h 0 - 1), e (h 1 - 1), e (h 2 - 1)]
    linarith
  have hneg : ∀ i, max (-(h i - 1)) 0 ≤ 1 - g (A (i + 1)) := fun i =>
    max_le (by have := harc i; linarith) (by have := hg.le_one (A (i + 1)); linarith)
  have n0 : max (-(h 0 - 1)) 0 ≤ 1 - g (A 1) := hneg 0
  have n1 : max (-(h 1 - 1)) 0 ≤ 1 - g (A 2) := hneg 1
  have n2 : max (-(h 2 - 1)) 0 ≤ 1 - g (A 0) := hneg 2
  have s0 : g (B 2) + g (A 1) ≤ h 0 := hd.single 0
  have s1 : g (B 0) + g (A 2) ≤ h 1 := hd.single 1
  have s2 : g (B 1) + g (A 0) ≤ h 2 := hd.single 2
  -- equality in every `eq:balance`
  have hall : ∀ i, h i - 1 = 0 ∧ B i = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, hi₀⟩ := hcon
    have hstrict := (hbal i₀).2 (by
      by_cases h' : h i₀ - 1 = 0
      · exact Or.inr (hi₀ h')
      · exact Or.inl h')
    have hlt : ∑ i, (1 - g (A i)) <
        ∑ i, (max (h i - 1) 0 / 12 + max (-(h i - 1)) 0 / 6 + 3 / 4 * g (B i)) :=
      Finset.sum_lt_sum (fun i _ => (hbal i).1) ⟨i₀, Finset.mem_univ _, hstrict⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hlt
    linarith
  intro i
  obtain ⟨h1, h2⟩ := hall i
  refine ⟨by linarith, ?_, h2⟩
  have := hd.chord i
  linarith

/-- **Lemma 3.2 (balance).** Under the properties of `g` from Lemma 3.1, the three excesses
are `1`, and either every `A`-side has deficit `M` and every `B`-side deficit `0`, or the
other way round.  (In the paper: each arc contains exactly one of the `p_i`-sides, and
`h_i = 1`, `p_i = M`, `q_i = 0`.) -/
theorem balance {g : ℝ → ℝ} {M : ℝ} {h A B : Fin 3 → ℝ} (hg : GProps g M)
    (hd : ArcData g M h A B) :
    (∀ i, h i = 1) ∧ ((∀ i, A i = M ∧ B i = 0) ∨ (∀ i, A i = 0 ∧ B i = M)) := by
  -- the orientation of each chord's larger side
  have key : ∀ i : Fin 3, B (i + 1) ≤ A (i + 1) → B (i - 1) ≤ A (i - 1) := by
    intro i hk
    by_contra hj
    exact no_two_p_sides hg hd i (le_of_lt (lt_of_not_ge hj)) hk
  have k0 : B 1 ≤ A 1 → B 2 ≤ A 2 := key 0
  have k1 : B 2 ≤ A 2 → B 0 ≤ A 0 := key 1
  have k2 : B 0 ≤ A 0 → B 1 ≤ A 1 := key 2
  by_cases hA : B 0 ≤ A 0
  · have hall : ∀ i, B i ≤ A i := by
      intro i; fin_cases i
      · exact hA
      · exact k2 hA
      · exact k0 (k2 hA)
    have := balance_caseA hg hd hall
    exact ⟨fun i => (this i).1, Or.inl fun i => ⟨(this i).2.1, (this i).2.2⟩⟩
  · have hall : ∀ i, A i < B i := by
      intro i; fin_cases i
      · exact lt_of_not_ge hA
      · exact lt_of_not_ge fun h1 => hA (k1 (k0 h1))
      · exact lt_of_not_ge fun h2 => hA (k1 h2)
    have hr := balance_caseA hg hd.reflect (fun i => (hall (-i)).le)
    refine ⟨fun i => by simpa [fin3_neg_neg] using (hr (-i)).1, Or.inr fun i => ?_⟩
    have := hr (-i)
    simp only [fin3_neg_neg] at this
    exact ⟨this.2.2, this.2.1⟩

end GraphPuzzles.ComplexFlow
