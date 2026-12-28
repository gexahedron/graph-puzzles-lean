module

public import GraphPuzzles.FrankPermutation.FStepBStep

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Lane `fstepb`: the local test and the two spokes at `z` and `w`

The aligned edges of `P` other than `zw` and the spokes other than those at `r, d, k` pass the
local test in `g'`. The spokes at `d` and `k` are deletable in `f`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FStepB

open LoopMultigraph Frank RemovableCircuits BergeFulkersonPermutation SixFlow
open BergeFulkersonPermutation.Cover

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n} {U : PEdge n → ℤ} {E κ : ℕ}

theorem sh_ne_self {i : Fin n} {j : ℕ} (h0 : 0 < j) (hj : j < n) : sh i j ≠ i := fun h ↦ by
  have := (sh_inj i hj (b := 0) (by omega)).1 (h.trans (sh_zero i).symm)
  omega

theorem symm_ne {i r : Fin n} (π : Equiv.Perm (Fin n)) (h : i ≠ π r) : π.symm i ≠ r := fun h' ↦
  h (by rw [← h', Equiv.apply_symm_apply])

theorem crosses_of_exit {o : Orientation (PEdge n)} {X : Finset (Bool × Fin n)} {e : PEdge n}
    (h : IsExit (permGraph π) o X e) : Crosses (permGraph π) X e := by
  unfold IsExit tail head at h
  unfold Crosses
  rcases Fin.exists_fin_two.mp ⟨o e, rfl⟩ with h0 | h0
  · rw [h0] at h; exact Or.inl h
  · rw [h0] at h; exact Or.inr ⟨h.2, h.1⟩

namespace Data

variable (D : Data π r U E κ)
include D

/-! ### The local test in `g'` -/

theorem local_rim {v : Bool × Fin n} (hv : rank π r v % 2 = 1) (hU : U (.inl v) = 1)
    (hne : (.inl v : PEdge n) ≠ zw π r) :
    PassesLocal (permGraph π) (orientationOf (stepR π r U)) (.inl v) := by
  have ho := D.odd
  have hpos := D.R_rim_pos hne
  obtain ⟨b, q⟩ := v
  rw [PassesLocal, tail_pos hpos, head_pos hpos, end_rim_zero, end_rim_one]
  cases b
  · obtain ⟨j, rfl, hj⟩ : ∃ j, sh r j = q ∧ j < n := ⟨_, sh_off r q, off_lt _ _⟩
    rw [rank_A hj] at hv
    have h1 := A_odd D.signs D.div hj hv
    have h2 := A_even D.signs D.div (j := j) (by omega) hv
    rw [hU] at h1 h2
    refine ⟨⟨.inr (sh r j), by simp, ?_⟩, ⟨.inr (sh r (j + 1)), by simp, ?_⟩⟩
    · rw [tail_pos (by rw [R_spoke (sh_ne_self (by omega) hj), h1]; omega), end_spoke_zero]
    · rw [head_neg (by rw [R_spoke (sh_ne_self (by omega) (by omega)), h2]; omega),
        end_spoke_zero, sh_sh]
  · obtain ⟨j, rfl, hj⟩ : ∃ j, sh (π r) j = q ∧ j < n := ⟨_, sh_off (π r) q, off_lt _ _⟩
    rw [rank_B hj] at hv
    have h1 := B_odd D.signs D.div hj hv
    have h2 := B_even D.signs D.div (j := j) (by omega) hv
    rw [hU] at h1 h2
    refine ⟨⟨.inr (π.symm (sh (π r) j)), by simp, ?_⟩,
      ⟨.inr (π.symm (sh (π r) (j + 1))), by simp, ?_⟩⟩
    · rw [tail_neg (by rw [R_spoke (symm_ne π (sh_ne_self (by omega) hj)), h1]; omega),
        end_spoke_one, Equiv.apply_symm_apply]
    · rw [head_pos (by rw [R_spoke (symm_ne π (sh_ne_self (by omega) (by omega))), h2]; omega),
        end_spoke_one, Equiv.apply_symm_apply, sh_sh]

theorem local_spoke {i : Fin n} (hr : i ≠ r) (hd : i ≠ up π r) (hk : i ≠ up π (up π r)) :
    PassesLocal (permGraph π) (orientationOf (stepR π r U)) (.inr i) := by
  have hA : ∀ q : Fin n, (.inl (false, q) : PEdge n) ≠ zw π r := by simp [zw]
  rcases U_spoke D.signs hr with h | h
  · have hneg : stepR π r U (.inr i) < 0 := by rw [R_spoke hr, h]; omega
    rw [PassesLocal, tail_neg hneg, head_neg hneg, end_spoke_zero, end_spoke_one]
    refine ⟨⟨.inl (true, π i), by simp, ?_⟩, ⟨.inl (false, sh i (n - 1)), by simp, ?_⟩⟩
    · refine tail_pos (D.R_rim_pos fun h' ↦ hd ?_)
      simp only [zw, Sum.inl.injEq, Prod.mk.injEq, true_and] at h'
      rw [← pi_d] at h'
      exact π.injective h'
    · rw [head_pos (D.R_rim_pos (hA _)), end_rim_one, prev_next]
  · have hpos : 0 < stepR π r U (.inr i) := by rw [R_spoke hr, h]; omega
    rw [PassesLocal, tail_pos hpos, head_pos hpos, end_spoke_zero, end_spoke_one]
    refine ⟨⟨.inl (false, i), by simp, tail_pos (D.R_rim_pos (hA _))⟩,
      ⟨.inl (true, sh (π i) (n - 1)), by simp, ?_⟩⟩
    rw [head_pos (D.R_rim_pos fun h' ↦ hk ?_), end_rim_one, prev_next]
    simp only [zw, Sum.inl.injEq, Prod.mk.injEq, true_and] at h'
    have h2 := congrArg (sh · 1) h'
    simp only [prev_next] at h2
    rw [sh_sh] at h2
    exact π.injective (h2.trans (pi_k π r).symm)

/-! ### Divergences -/

theorem sum_F (X : Finset (Bool × Fin n)) :
    ∑ v ∈ X, divergence (permGraph π) (stepF r U) v =
      (if (false, r) ∈ X then 1 else 0) - if (true, π r) ∈ X then 1 else 0 := by
  have h : stepF r U = fun e ↦ 1 * rimF e + 2 * U e + 1 * one (.inr r) e + 0 * one (.inr r) e := by
    funext e
    simp [stepF, rootF, one]
  rw [h]
  simp only [div_comb, div_rimF, D.div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_div_one,
    end_spoke_zero, end_spoke_one]
  by_cases h1 : (false, r) ∈ X <;> by_cases h2 : (true, π r) ∈ X <;> simp [h1, h2]

theorem sum_R (X : Finset (Bool × Fin n)) :
    ∑ v ∈ X, divergence (permGraph π) (stepR π r U) v =
      (if (true, π r) ∈ X then 1 else 0) - (if (false, r) ∈ X then 1 else 0) -
        2 * ((if (true, sh (π r) 1) ∈ X then 1 else 0) -
          if (true, sh (π r) 2) ∈ X then 1 else 0) := by
  have h : stepR π r U = fun e ↦ 2 * rimF e + (-1) * U e + (-1) * one (.inr r) e +
      (-2) * one (zw π r) e := by
    funext e
    simp only [stepR, stepG, rootF, one]
    ring
  rw [h]
  simp only [div_comb, div_rimF, D.div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_div_one,
    end_spoke_zero, end_spoke_one]
  rw [zw, end_rim_zero, end_rim_one, sh_sh]
  simp only [Finset.sum_const_zero]
  by_cases h1 : (false, r) ∈ X <;> by_cases h2 : (true, π r) ∈ X <;>
    by_cases h3 : (true, sh (π r) 1) ∈ X <;> by_cases h4 : (true, sh (π r) 2) ∈ X <;>
    simp [h1, h2, h3, h4]

/-- A cyclic cut crossed by a spoke has at least five edges. -/
theorem five_le (hM : ModelCutsStatement) {X : Finset (Bool × Fin n)}
    (hc : FiveFlowOddness.IsCyclicCut (permGraph π) X) {i : Fin n}
    (hi : Crosses (permGraph π) X (.inr i)) : 5 ≤ cutCard (permGraph π) X := by
  obtain ⟨h4, h4'⟩ := (hM n π (by have := D.five; omega)).2.2 D.five X hc
  by_contra hlt
  have h0 := (h4' (by omega)).2.2.1
  rw [spokeCross, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mem_univ i) hi

/-! ### The spokes at `d` and `k` in `f` -/

theorem spoke_F (hE : StrongExitStatement.{0, 0}) (hC : CyclicExitStatement.{0, 0})
    (hM : ModelCutsStatement) (hO : OutWeightStatement.{0, 0})
    (hs : IsStrong (permGraph π) (orientationOf (stepF r U))) {i : Fin n} (hi : i ≠ r)
    (hl : PassesLocal (permGraph π) (orientationOf (stepF r U)) (.inr i)) :
    IsDeletable (permGraph π) (orientationOf (stepF r U)) (.inr i) := by
  by_contra hcon
  obtain ⟨X, ho⟩ := exists_onlyExit hE _ _ hs _ hcon
  have h5 := D.five_le hM (hC _ _ _ _ hs _ X hl ho) (crosses_of_exit ho.1)
  have hw := ((hO _ _ (permGraph π) (stepF r U) X).2.2.2 D.F_ne _ ho).2
  have hle := cutCard_le D.F_ne ho
  have habs : |stepF r U (.inr i)| = 2 := by
    rw [F_spoke hi]
    rcases U_spoke D.signs hi with h | h <;> rw [h] <;> rfl
  rw [hw, habs, D.sum_F] at hle
  split_ifs at hle <;> omega

theorem spoke_d (hE : StrongExitStatement.{0, 0}) (hC : CyclicExitStatement.{0, 0})
    (hM : ModelCutsStatement) (hO : OutWeightStatement.{0, 0})
    (hs : IsStrong (permGraph π) (orientationOf (stepF r U))) :
    IsDeletable (permGraph π) (orientationOf (stepF r U)) (.inr (up π r)) := by
  have h5 := D.five
  refine D.spoke_F hE hC hM hO hs D.d_ne ?_
  have hpos : 0 < stepF r U (.inr (up π r)) := by rw [F_spoke D.d_ne, D.U_d]; omega
  rw [PassesLocal, tail_pos hpos, head_pos hpos, end_spoke_zero, end_spoke_one, pi_d]
  refine ⟨⟨.inl (false, up π r), by simp, tail_pos ?_⟩, ⟨.inl (true, π r), by simp, ?_⟩⟩
  · rw [F_rim, U_rim_even D.signs]
    · omega
    · rw [D.d_eq, rank_A D.E_lt]; exact D.E_even
  · rw [head_pos, end_rim_one]
    rw [F_rim, U_rim_even D.signs]
    · omega
    · have h0 := rank_B (π := π) (r := r) (j := 0) (by omega)
      rw [sh_zero] at h0
      rw [h0]

theorem spoke_k (hE : StrongExitStatement.{0, 0}) (hC : CyclicExitStatement.{0, 0})
    (hM : ModelCutsStatement) (hO : OutWeightStatement.{0, 0})
    (hs : IsStrong (permGraph π) (orientationOf (stepF r U))) :
    IsDeletable (permGraph π) (orientationOf (stepF r U)) (.inr (up π (up π r))) := by
  have h5 := D.five
  have hκ := D.κ_odd
  have hκE := D.κ_lt.trans D.E_lt
  refine D.spoke_F hE hC hM hO hs D.k_ne ?_
  have hneg : stepF r U (.inr (up π (up π r))) < 0 := by rw [F_spoke D.k_ne, D.U_k]; omega
  rw [PassesLocal, tail_neg hneg, head_neg hneg, end_spoke_zero, end_spoke_one, pi_k, D.k_eq]
  refine ⟨⟨.inl (true, sh (π r) 2), by simp, tail_pos ?_⟩,
    ⟨.inl (false, sh r (κ - 1)), by simp, ?_⟩⟩
  · rw [F_rim, U_rim_even D.signs]
    · omega
    · rw [rank_B (by omega)]
  · rw [head_pos, end_rim_one, sh_sh, Nat.sub_add_cancel (by omega)]
    rw [F_rim, U_rim_even D.signs]
    · omega
    · rw [rank_A (by omega)]; omega

end Data

end FStepB
end FrankPermutation
end GraphPuzzles
