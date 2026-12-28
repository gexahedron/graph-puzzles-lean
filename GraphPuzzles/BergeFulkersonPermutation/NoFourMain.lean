module

public import GraphPuzzles.BergeFulkersonPermutation.NoFourRun
public import GraphPuzzles.BergeFulkersonPermutation.NoFourDoublet

@[expose] public section

/-!
# There is no run of four steps

`NoFourStatement` (Lemma 8.5). Three positive steps contain a large pair, which lies in the
middle of a run of four. The steps before the run are `w, z, -p` with (18), and the step
before `w` is positive (`two_runs`) or negative (`doublet_false`).
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoFour

variable {n : ℕ}

theorem shift_shift {F : Frame n} (A : FrameApi F) (s t : ℕ) :
    (F.shift s).shift t = F.shift (s + t) := by
  change ({ F.shift s with i := (F.shift s).lab t } : Frame n) = _
  rw [A.shift_lab]
  rfl

/-- A large pair of positive steps does not occur; the pair is at the places `8, 9`. -/
theorem no_large (hTa : TableStatement) (hFo : ForcedStatement) (hRu : RulesStatement)
    (H : ∀ F : Frame n, Hyp F → Facts F) (F : Frame n) (h : Hyp F) (h8 : 0 < F.x 8)
    (h9 : 0 < F.x 9) (h89 : n < F.x 8 + F.x 9) : False := by
  have S := H F h
  have A := S.api
  have hn := S.nine
  obtain ⟨s6, s7, s10, s11⟩ := S.large 5 h8 h9 h89
  have hp := (S.flank 6 s6 s7 h8 h9 s10 s11).1
  have ab := S.mpp 6 s6 s7 h8
  simp only [Nat.reduceAdd] at s6 s7 s10 s11 hp ab
  have s5 : 0 < F.x 5 := by
    by_contra k
    have := S.step 5
    exact S.single 5 ⟨by omega, s6, s7, h8, h9, s10, s11⟩
  have high : F.x 5 + F.x 7 < -F.x 6 := by
    rcases S.pmp 5 s5 s6 s7 with k | k
    · exact k
    · exact (S.nolow 5 ⟨s5, s6, s7, h8, h9, s10, k⟩).elim
  have S4 := H (F.shift 4) h
  have s4 : 0 < F.x 4 := by
    by_contra k
    have := S.step 4
    have q := no_single S4
    simp only [A.shift_x, Nat.reduceAdd, Nat.add_zero] at q
    exact q (by omega) s5 s6 s7 h8 h9 high ab h89
  have j := joint S4
  simp only [A.shift_x, A.shift_D, Nat.reduceAdd, Nat.add_zero] at j
  obtain ⟨d, sum⟩ := j s4 s5 s7 h8 high (by omega)
  have wz := S.ppm 4 s4 s5 s6
  simp only [Nat.reduceAdd] at wz
  have B : Blk (F.shift 3) := by
    constructor <;> simp only [A.shift_x, A.shift_D, Nat.reduceAdd] <;> first | assumption | omega
  have b3 := S.step 3
  by_cases s3 : 0 < F.x 3
  · have k := S.ppp 3 s3 s4 s5
    simp only [Nat.reduceAdd] at k
    have k34 : n < F.x 3 + F.x 4 := by omega
    obtain ⟨s1, s2, -, -⟩ := S.large 0 s3 s4 k34
    have q := (S.flank 1 s1 s2 s3 s4 s5 s6).2
    simp only [Nat.reduceAdd] at q
    exact two_runs hTa hFo (H (F.shift 3) h) B (by rw [A.shift_x]; exact s3)
      (by rw [A.shift_x, A.shift_x]; exact k34)
      (by rw [A.shift_x, A.shift_x]; simp only [Nat.reduceAdd, Nat.add_zero]; omega)
  · have e : (F.shift 2).shift 1 = F.shift 3 := shift_shift A 2 1
    exact doublet_false hRu (H (F.shift 2) h) (by rw [e]; exact H (F.shift 3) h)
      (by rw [e]; exact B) (by rw [A.shift_x]; simp only [Nat.reduceAdd]; omega)

/-- **Lemma 8.5.** There is no run of four; no three consecutive steps have the same sign. -/
theorem noFourStatement (hF : FrameStatement) (hA : AdjStatement) (hTa : TableStatement)
    (hFo : ForcedStatement) (hRu : RulesStatement) (hT : ThreeStatement) (hN : SmallStatement)
    (hC : FourContactStatement) (hR : RunsStatement) (hW : RunFiveStatement)
    (hV : FiveStatement) (hK : FlankStatement) (hO : OuterStatement)
    (hL : NoLowFourStatement) : NoFourStatement := by
  intro n F h ⟨h0, h1, h2⟩
  have H : ∀ F : Frame n, Hyp F → Facts F := facts hF hA hT hN hC hR hW hV hK hO hL
  have S := H F h
  have A := S.api
  have hn := S.nine
  have per : ∀ i k, i + k = n → ∀ s, F.x (s + i + k) = F.x s := fun i k e s ↦ by
    have e1 : s + i + k = s + n := by omega
    apply A.D_mod
    · rw [e1, Nat.add_mod_right]
    · rw [e1, show s + n + 1 = s + 1 + n by omega, Nat.add_mod_right]
  rcases S.ppp 0 h0 h1 h2 with k | k
  · refine no_large hTa hFo hRu H (F.shift (0 + (n - 8))) h ?_ ?_ ?_
    · rw [A.shift_x, per _ _ (by omega)]; exact h0
    · rw [A.shift_x, show 0 + (n - 8) + 9 = 1 + (n - 8) + 8 by omega, per _ _ (by omega)]
      exact h1
    · rw [A.shift_x, A.shift_x, show 0 + (n - 8) + 9 = 1 + (n - 8) + 8 by omega,
        per _ _ (by omega), per _ _ (by omega)]
      exact k
  · refine no_large hTa hFo hRu H (F.shift (1 + (n - 8))) h ?_ ?_ ?_
    · rw [A.shift_x, per _ _ (by omega)]; exact h1
    · rw [A.shift_x, show 1 + (n - 8) + 9 = 2 + (n - 8) + 8 by omega, per _ _ (by omega)]
      exact h2
    · rw [A.shift_x, A.shift_x, show 1 + (n - 8) + 9 = 2 + (n - 8) + 8 by omega,
        per _ _ (by omega), per _ _ (by omega)]
      exact k

end NoFour
end BergeFulkersonPermutation
end GraphPuzzles
