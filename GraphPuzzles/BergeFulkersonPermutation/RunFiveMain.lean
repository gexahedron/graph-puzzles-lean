module

public import GraphPuzzles.BergeFulkersonPermutation.RunFiveTrial

@[expose] public section

/-!
# There is no run of five steps

`RunFiveStatement` (Lemma 6.3). In the trial on the labels `0, 7` the second marks of `X, Y` are
fixed. If the second marks of `A, B` lead directly to the exterior, the word test applies. The
only other possibility, up to reversal, is the contact `0⁺ = 5`; then the path from `A` is
followed through the block (`contact_false`).
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace RunFive

variable {n : ℕ}

/-- **Lemma 6.3 (no run of five).** -/
theorem runFiveStatement (hF : FrameStatement) (hD : DAdjStatement) (g4 : GenFourStatement)
    (hA : AdjStatement) (hDi : DirectStatement) (hTa : TableStatement) (hT : ThreeStatement)
    (hSs : SsStatement) (hS : SmallStatement) (hC : FourContactStatement)
    (hP : FivePlusStatement) : RunFiveStatement := by
  intro n F h hs
  change Signs F at hs
  have A := hF n F h.1 h.2.1
  have hR : Hyp (F.rev 7) := h
  have sR := rev_signs A hs
  have B := bounds hF hA hS hP h hs
  have BR := bounds hF hA hS hP hR sR
  have h0 := flank hF hA hTa hS hP h hs
  have h0R := flank hF hA hTa hS hP hR sR
  have r (k : ℕ) (hk : k < 7) := rev_steps A k hk
  have r0 := r 0 (by omega)
  have r1 := r 1 (by omega)
  have r2 := r 2 (by omega)
  have r3 := r 3 (by omega)
  have r4 := r 4 (by omega)
  have r5 := r 5 (by omega)
  have r6 := r 6 (by omega)
  simp only [Nat.reduceSub, Nat.sub_self, Nat.sub_zero] at r0 r1 r2 r3 r4 r5 r6
  have h6 : -F.x 6 < F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - n := by omega
  have hn := B.hn
  have hm0 := m_zero hF hA hT h hs B
  have hp7 := m_zero hF hA hT hR sR BR
  have hp0 := p_zero hF hDi hT hC h hs B h0
  have hm7 := p_zero hF hDi hT hC hR sR BR h0R
  rw [A.rev_m 7 0 (by omega) (by omega)] at hp7
  rw [A.rev_p 7 0 (by omega) (by omega)] at hm7
  simp only [Nat.sub_zero] at hp7 hm7
  have hl1 := A.m_lt 7
  have hl2 := A.p_lt 7
  have hp7' : 7 < F.p 7 := by unfold revnum at hp7; split_ifs at hp7 <;> omega
  have hm7' : F.m 7 = 2 ∨ 7 < F.m 7 := by unfold revnum at hm7; split_ifs at hm7 <;> omega
  -- the second marks of `X` and `Y` are fixed
  obtain ⟨-, d07⟩ := disp_far A hs B h0
  have hs' := hs
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs'
  have c1 := B.sum
  have hX : ¬ F.Xext 7 := by unfold Frame.Xext; omega
  have hY : ¬ F.Yext 7 := by
    unfold Frame.Yext
    simp only [Nat.reduceSub]
    omega
  have hN : ¬ F.NoDbl 7 := fun hN ↦ (hTa n F 7 h (by omega) (by omega) hN).1.elim hX hY
  by_cases hτ : 0 < F.D 0 7
  · rcases hp0 with hp | hp
    · have hm2 := contact_five hF hA hT h hs hn hp
      rcases hm7' with hm | hm
      · -- the contacts `24` and `35` do not coexist
        have hR5 : (F.rev 7).p 0 = 5 := by
          rw [A.rev_p 7 0 (by omega) (by omega), Nat.sub_zero, hm]
          simp [revnum]
        have k := contact_five hF hA hT hR sR hn hR5
        rw [A.rev_m 7 2 (by omega) (by omega)] at k
        simp only [Nat.reduceSub] at k
        have hl5 := A.p_lt 5
        have hp5 : F.p 5 = 3 := by unfold revnum at k; split_ifs at k <;> omega
        have md (j : ℕ) (hj : j ≤ 7) : j % n = j := Nat.mod_eq_of_lt (by omega)
        have hm3 : F.m 3 = 5 := by
          have := (A.p_m 5 3).1 (by rw [md 3 (by omega), hp5])
          rwa [md 5 (by omega)] at this
        have ss := (hSs n (F.shift 2) h (by rw [A.shift_x]; exact s2)
          (by rw [A.shift_x]; exact s3) (by rw [A.shift_x]; exact s4)).1
        simp only [A.shift_x, A.shift_m, Nat.reduceAdd, Nat.add_zero, md 2 (by omega), hm2,
          hm3] at ss
        exact (ss B.p2 B.p3).1 ⟨by simp [rel], by simp [rel]⟩
      · exact contact_false hF hD g4 hA hT h hs B h0 h6 hτ hp hm2 hm
    · rcases hm7' with hm | hm
      · -- reversal
        have hR5 : (F.rev 7).p 0 = 5 := by
          rw [A.rev_p 7 0 (by omega) (by omega), Nat.sub_zero, hm]
          simp [revnum]
        have hR7 : 7 < (F.rev 7).m 7 := by
          rw [A.rev_m 7 7 (by omega) (by omega), Nat.sub_self]
          have := A.p_lt 0
          unfold revnum
          split_ifs <;> omega
        exact contact_false hF hD g4 hA hT hR sR BR h0R (by omega)
          (by rw [A.rev_D 7 0 7 (by omega) (by omega)]; exact hτ) hR5
          (contact_five hF hA hT hR sR hn hR5) hR7
      · refine hN ⟨?_, ?_, fun e ↦ (hX e).elim, fun e ↦ (hY e).elim⟩
        · simp only [Frame.mA, hτ, ↓reduceIte]; exact hp
        · simp only [Frame.mB, hτ, ↓reduceIte]; exact hm
  · refine hN ⟨?_, ?_, fun e ↦ (hX e).elim, fun e ↦ (hY e).elim⟩
    · simp only [Frame.mA, hτ, ↓reduceIte]; exact hm0
    · simp only [Frame.mB, hτ, ↓reduceIte]; exact hp7'

end RunFive
end BergeFulkersonPermutation
end GraphPuzzles
