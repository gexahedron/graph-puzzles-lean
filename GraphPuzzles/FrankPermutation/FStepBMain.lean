module

public import GraphPuzzles.FrankPermutation.FStepBCase

@[expose] public section

/-!
# Lane `fstepb`: two successive steps

Lemma 4.3 (`fr:twostep`) of *Graph Puzzles IV.9*. The Frank pair consists of the orientations of
`f = F + 2U + (a → b)` and of `g'`, obtained from `g = 2F - U - (a → b)` by the reversal of `zw`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FStepB

open LoopMultigraph Frank RemovableCircuits BergeFulkersonPermutation SixFlow FiveFlowOddness
open BergeFulkersonPermutation.Cover

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n} {U : PEdge n → ℤ}

/-- The edge of `P` at the neighbour `z` of `b` leaves `z`. -/
theorem out_z (hn : 5 ≤ n) (hU : IsRootDirection π r U) : U (zw π r) = 1 := by
  obtain ⟨hs, -, hv⟩ := hU
  obtain ⟨e, he, hl⟩ := hv (true, sh (π r) 1) (by simp [rootNbrs])
  rcases e with ⟨b, i⟩ | i
  · rw [mem_P] at he
    rw [Leaves, end_rim_zero, end_rim_one] at hl
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h2 he
      have := U_rim_odd hs he
      rw [zw]
      omega
    · obtain ⟨rfl, h3⟩ := Prod.mk.inj h1
      obtain rfl := sh_one_inj h3
      have h0 := rank_B (π := π) (r := r) (j := 0) (by omega)
      rw [sh_zero] at h0
      omega
  · exact absurd he (inr_not_mem_P i)

/-- The edge of `P` at the neighbour `y` of `a` leaves `y`. -/
theorem out_y (hn : 5 ≤ n) (ho : n % 2 = 1) (hU : IsRootDirection π r U) :
    U (.inl (false, sh r (n - 2))) = -1 := by
  obtain ⟨hs, -, hv⟩ := hU
  obtain ⟨e, he, hl⟩ := hv (false, sh r (n - 1)) (by simp [rootNbrs])
  rcases e with ⟨b, i⟩ | i
  · rw [mem_P] at he
    rw [Leaves, end_rim_zero, end_rim_one] at hl
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, rank_A (by omega)] at he
      omega
    · obtain ⟨rfl, h3⟩ := Prod.mk.inj h1
      rw [show n - 1 = n - 2 + 1 by omega, ← sh_sh] at h3
      obtain rfl := sh_one_inj h3
      have := U_rim_odd hs he
      omega
  · exact absurd he (inr_not_mem_P i)

/-- The data of the proof. -/
theorem data (hS : Standing π) (hP : EvenPair π) (h : n - 1 < eD π r + eD π (up π r))
    (hU : IsRootDirection π r U) :
    Data π r U (eD π r) (eD π r + eD π (up π r) - n) := by
  obtain ⟨ho, h7, hN⟩ := hS
  have h1 : eD π r < n := off_lt _ _
  have h2 : eD π (up π r) < n := off_lt _ _
  have h3 := (hP r).1
  have h4 := (hP (up π r)).1
  have hd : up π r = sh r (eD π r) := (sh_off _ _).symm
  refine ⟨by omega, ho, hU.1, hU.2.1, hd, h3, by omega, h1, ?_, by omega, by omega,
    out_z (by omega) hU, out_y (by omega) ho hU, fun hv ↦ ?_⟩
  · have hk : up π (up π r) = sh (up π r) (eD π (up π r)) := (sh_off _ _).symm
    have hsum : sh (up π r) (eD π (up π r)) = sh r (eD π r + eD π (up π r)) := by
      rw [← sh_sh, ← hd]
    rw [hk, hsum, ← sh_add_n r (_ - n)]
    exact congrArg (sh r) (by omega)
  · refine (hN (up π r)).2 ?_
    rw [finRotate_eq_sh, finRotate_eq_sh, pi_d]
    have : sh (up π r) 1 = r := by rw [← hv, prev_next]
    rw [this]

/-- **Lemma 4.3** (`fr:twostep`). -/
theorem twoStepStatement (hSt : StepUnitStatement) (hE : StrongExitStatement.{0, 0})
    (hC : CyclicExitStatement.{0, 0}) (hM : ModelCutsStatement)
    (hO : OutWeightStatement.{0, 0}) : TwoStepStatement := by
  intro n π hS hP r hsum hbr hbd
  obtain ⟨-, U, hU⟩ := hbr
  have D := data hS hP hsum hU
  have h5 := D.five
  obtain ⟨hf, -, hQ, hPu, hroot, hPa, hsp⟩ := hSt n π r U D.odd D.five D.signs D.div
  have hzP : zw π r ∈ PSet π r := by
    rw [zw, mem_P, rank_B (by omega)]
  obtain ⟨hs, hzw⟩ := D.strong_zw hE (hPa _ hzP D.z_out)
  have hbl : FConn (permGraph π) (PSet π (up π r) ∪ SSet (up π r)) (true, π r)
      (true, sh (π r) 2) := by
    refine hbd.1 _ ?_ _ ?_
    · have : sh (π (up π r)) (n - 1) = π r := by
        rw [pi_d, sh_sh, show 1 + (n - 1) = n + 0 by omega, sh_add_n, sh_zero]
      simp [rootNbrs, this]
    · simp [rootNbrs, pi_d, sh_sh]
  refine ⟨orientationOf (stepF r U), orientationOf (stepR π r U), hf, hs, fun e ↦ ?_⟩
  by_cases hez : e = zw π r
  · exact Or.inr (hez ▸ hzw)
  rcases e with v | i
  · rcases Nat.mod_two_eq_zero_or_one (rank π r v) with hv | hv
    · by_cases hy : (.inl v : PEdge n) = .inl (false, sh r (n - 1))
      · exact Or.inr (hy ▸ D.ya hE hs)
      by_cases hb : (.inl v : PEdge n) = .inl (true, π r)
      · exact Or.inr (hb ▸ D.bz hE hs)
      exact Or.inl (hQ _ ((mem_Q v).2 hv) hy hb)
    · rcases U_rim_odd D.signs hv with h | h
      · refine Or.inr (D.other hE hC hM hO hbl hs hez ?_ (D.local_rim hv h hez)
          (hPa _ ((mem_P v).2 hv) h))
        rw [R_rim hez, h]
        rfl
      · exact Or.inl (hPu _ ((mem_P v).2 hv) h)
  · by_cases hr : i = r
    · exact Or.inl (hr ▸ hroot)
    by_cases hd : i = up π r
    · exact Or.inl (hd ▸ D.spoke_d hE hC hM hO hf)
    by_cases hk : i = up π (up π r)
    · exact Or.inl (hk ▸ D.spoke_k hE hC hM hO hf)
    refine Or.inr (D.other hE hC hM hO hbl hs hez ?_ (D.local_spoke hr hd hk) (hsp i))
    rw [R_spoke hr]
    rcases U_spoke D.signs hr with h | h <;> rw [h] <;> rfl

end FStepB
end FrankPermutation
end GraphPuzzles
