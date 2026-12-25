module

public import GraphPuzzles.SixFlow.Hoffman

@[expose] public section

/-!
# Tutte's lifting theorem

Tutte (*A contribution to the theory of chromatic polynomials*, Canad. J. Math. 6 (1954),
80–91; proof of the Theorem on pp. 83–84): a nowhere-zero `ℤ_n`-flow is the reduction modulo
`n` of an integer flow whose values have absolute value less than `n`. We prove the slightly more
general integer form: if an integer edge function has divergence divisible by `n` at every
vertex, then it is congruent modulo `n` to an integer flow with values in `(-n, n)`. Such a flow
vanishes exactly where the function is divisible by `n`, so nowhere-zero is preserved.

The proof is the standard one: write each value as its residue `r ∈ [0, n)` plus a multiple of
`n`, and choose, on the edges with `r ≠ 0`, between `r` and `r - n` so that the divergence
vanishes; the existence of the choice is Hoffman's theorem, whose cut condition follows from
`0 ≤ r < n`.

With `n = 2` this shows that every even edge set carries a circulation, i.e. a flow with values
`±1` on the set and `0` elsewhere.
-/

namespace GraphPuzzles.SixFlow

open scoped BigOperators
open GraphPuzzles.LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq E] in
theorem div_eq_sum (f : E → ℤ) (v : V) :
    div G f v = ∑ e, ((if G.endAt e 0 = v then f e else 0) - if G.endAt e 1 = v then f e else 0) := by
  rw [div, Finset.sum_sub_distrib]

/-- **Tutte's lifting theorem**, integer form. -/
theorem tutte_lift (n : ℕ) (hn : 0 < n) (ψ : E → ℤ) (hψ : ∀ v, (n : ℤ) ∣ div G ψ v) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, φ e ≡ ψ e [ZMOD n] ∧ |φ e| < n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  set r : E → ℤ := fun e ↦ ψ e % n with hr
  set q : E → ℤ := fun e ↦ ψ e / n with hq
  have hψrq : ψ = r + (n : ℤ) • q := by
    funext e
    simp only [hr, hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (ψ e) n).symm
  have hr0 : ∀ e, 0 ≤ r e := fun e ↦ Int.emod_nonneg _ (by omega)
  have hrn : ∀ e, r e < n := fun e ↦ Int.emod_lt_of_pos _ hn'
  have hdivr : ∀ v, (n : ℤ) ∣ div G r v := by
    intro v
    have h := hψ v
    rw [hψrq, div_add, div_zsmul, smul_eq_mul] at h
    exact (Int.dvd_add_left (Dvd.intro _ rfl)).mp h
  -- The demand of the correction `k` with `φ = r + n k`.
  set dem : V → ℤ := fun v ↦ -(div G r v / n) with hdem
  have hdem_mul : ∀ v, dem v * n = -div G r v := by
    intro v
    simp only [hdem, neg_mul]
    rw [Int.ediv_mul_cancel (hdivr v)]
  set l : E → ℤ := fun e ↦ if r e = 0 then 0 else -1 with hl
  set u : E → ℤ := fun _ ↦ 0 with hu
  have hlu : ∀ e, l e ≤ u e := fun e ↦ by simp only [hl, hu]; split_ifs <;> omega
  have hsum : ∑ v, dem v = 0 := by
    have h : (∑ v, dem v) * n = 0 := by
      rw [Finset.sum_mul]
      simp_rw [hdem_mul]
      rw [Finset.sum_neg_distrib, sum_univ_div, neg_zero]
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h (by omega)
  have hcut : CutCondition G l u dem := by
    intro Y
    have key : (∑ v ∈ Y, dem v) * n ≤ cap G l u Y * n := by
      rw [Finset.sum_mul]
      simp_rw [hdem_mul]
      rw [Finset.sum_neg_distrib, sum_div_eq_cross, cap, Finset.sum_mul, neg_sub,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro f _
      have h0 := hr0 f
      have h1 := hrn f
      unfold capTerm
      simp only [hl, hu]
      by_cases a : G.endAt f 0 ∈ Y <;> by_cases b : G.endAt f 1 ∈ Y <;>
        by_cases c : r f = 0 <;> simp [a, b, c] <;> nlinarith
    exact le_of_mul_le_mul_right key hn'
  obtain ⟨k, hk, hdivk⟩ := hoffman (G := G) l u hlu dem hsum hcut
  refine ⟨r + (n : ℤ) • k, ?_, ?_⟩
  · intro v
    rw [div_add, div_zsmul, smul_eq_mul, hdivk v, mul_comm, hdem_mul]
    ring
  · intro e
    have hke := hk e
    simp only [hl, hu] at hke
    refine ⟨?_, ?_⟩
    · have : ψ e = r e + n * q e := by
        have := congrFun hψrq e
        simpa using this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]
      exact Int.ModEq.add_left _ ((Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
        (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 := hr0 e
      have h1 := hrn e
      by_cases c : r e = 0
      · rw [ite_eq_left c] at hke
        have : k e = 0 := by omega
        rw [this, c]
        simp
        omega
      · rw [ite_eq_right c] at hke
        have hpos : 0 < r e := lt_of_le_of_ne h0 (Ne.symm c)
        rw [abs_lt]
        rcases (show k e = 0 ∨ k e = -1 by omega) with h | h <;> rw [h] <;> constructor <;>
          omega

/-- An integer that is divisible by `n` and smaller than `n` in absolute value vanishes. -/
theorem eq_zero_of_modEq_zero_of_abs_lt {n : ℕ} {x : ℤ} (h : x ≡ 0 [ZMOD n]) (hx : |x| < n) :
    x = 0 :=
  Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp h) hx

/-- **Tutte's lifting theorem**, `ZMod n` form. -/
theorem tutte_lift_zmod (n : ℕ) [NeZero n] (f : E → ZMod n) (hf : IsFlow G f) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ (∀ e, ((φ e : ℤ) : ZMod n) = f e) ∧ ∀ e, |φ e| < n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let ψ : E → ℤ := fun e ↦ ((f e).val : ℤ)
  have hψ : ∀ v, (n : ℤ) ∣ div G ψ v := by
    intro v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← div_intCast]
    have : (fun e ↦ ((ψ e : ℤ) : ZMod n)) = f := by
      funext e
      simp [ψ]
    rw [this]
    exact hf v
  obtain ⟨φ, hφ, hmod⟩ := tutte_lift n hn ψ hψ
  refine ⟨φ, hφ, fun e ↦ ?_, fun e ↦ (hmod e).2⟩
  have := (ZMod.intCast_eq_intCast_iff (φ e) (ψ e) n).mpr (hmod e).1
  rw [this]
  simp [ψ]

/-- Every even edge set carries a circulation: a flow with values `±1` on the set and `0` off
it. This is Tutte's lifting theorem with `n = 2`. -/
theorem exists_circulation {D : Finset E} (hD : G.IsEvenEdgeSet D) :
    ∃ d : E → ℤ, IsFlow G d ∧ (∀ e ∈ D, d e = 1 ∨ d e = -1) ∧ ∀ e ∉ D, d e = 0 := by
  obtain ⟨φ, hφ, hmod⟩ := tutte_lift (G := G) 2 (by norm_num)
    (fun e ↦ if e ∈ D then 1 else 0) (fun v ↦ by exact_mod_cast two_dvd_div_indicator hD v)
  refine ⟨φ, hφ, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · have h1 := (hmod e).1
    have h2 := (hmod e).2
    simp only [he, ite_true] at h1
    have : φ e % 2 = 1 := by
      have := h1
      unfold Int.ModEq at this
      simpa using this
    rw [abs_lt] at h2
    push_cast at h2
    omega
  · have h1 := (hmod e).1
    simp only [he, ite_false] at h1
    exact eq_zero_of_modEq_zero_of_abs_lt h1 (hmod e).2

/-- Integer form used throughout: a `{0, ±1}`-valued lift of an integer function with even
divergence, congruent to it modulo two. -/
theorem exists_parity_flow (ψ : E → ℤ) (hψ : ∀ v, 2 ∣ div G ψ v) :
    ∃ d : E → ℤ, IsFlow G d ∧ ∀ e, d e ≡ ψ e [ZMOD 2] ∧ |d e| < 2 := by
  obtain ⟨φ, hφ, hmod⟩ := tutte_lift (G := G) 2 (by norm_num) ψ (fun v ↦ by exact_mod_cast hψ v)
  exact ⟨φ, hφ, fun e ↦ ⟨(hmod e).1, by exact_mod_cast (hmod e).2⟩⟩

end GraphPuzzles.SixFlow
