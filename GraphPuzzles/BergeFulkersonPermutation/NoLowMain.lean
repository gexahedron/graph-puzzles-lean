module

public import GraphPuzzles.BergeFulkersonPermutation.NoLowTrials

@[expose] public section

/-!
# There is no low singleton

`NoLowStatement` (Lemma 10.1). The low is written as the step `w` of the steps
`·, ·, -x, a, b, -h, w, -k, c`; the two steps before `-x` decide between the cases.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoLow

variable {n : ℕ}

/-- No low at the step `6` of a frame with the standing facts. -/
theorem no_low_six (hF : FrameStatement) (hA : AdjStatement) (hRu : RulesStatement)
    (hFi : FirstStatement) (hD : DoubletsStatement) (h5 : NoFiveStatement)
    (hM : SmallerDoubletStatement) (hPe : PeakStatement)
    (hstd : ∀ F : Frame n, Hyp F → Std F) {F : Frame n} (S : Std F)
    (s5 : F.x 5 < 0) (s6 : 0 < F.x 6) (s7 : F.x 7 < 0)
    (hw : -F.x 5 - F.x 7 - F.x 6 = n + 1) : False := by
  have A := S.api
  have t0 := S.step 0
  have t1 := S.step 1
  have t2 := S.step 2
  have t3 := S.step 3
  have t4 := S.step 4
  have t5 := S.step 5
  have t6 := S.step 6
  have t7 := S.step 7
  have t8 := S.step 8
  -- the neighbours of the low are singletons, bordered by doublets
  have l1 := (S.neg 3).low'
  have l2 := (S.neg 5).low
  have l3 := (S.neg 3).lhl
  simp only [A.flip_x, Nat.reduceAdd] at l1 l2 l3
  have s4 : 0 < F.x 4 := by have := l1 (by omega) (by omega) (by omega) (by omega); omega
  have s8 : 0 < F.x 8 := by have := l2 (by omega) (by omega) (by omega) (by omega); omega
  have s3 : 0 < F.x 3 := by
    by_contra c
    have u := (S.pos 4).pmp s4 s5 s6
    have v := (S.neg 3).pmp
    simp only [A.flip_x, Nat.reduceAdd] at u v
    have v' := v (by omega) (by omega) (by omega)
    exact l3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 : F.x 2 < 0 := by
    by_contra c
    have := (S.pos 2).ppp (by omega) s3
    simp only [Nat.reduceAdd] at this
    omega
  have x1 := A.shift_x 1
  have x2 := A.shift_x 2
  by_cases s1 : F.x 1 < 0
  · -- a preceding doublet
    have s0 : 0 < F.x 0 := by
      by_contra c
      have := (S.neg 0).ppp
      simp only [A.flip_x, Nat.zero_add] at this
      have := this (by omega) (by omega)
      omega
    obtain ⟨g1, g2⟩ := doublet_bounds hF hD hM h5 S s0 s1 s2 s3 s4 s5 s6
    refine doublet_case hRu (hstd (F.shift 1) S.hyp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [x1, Nat.reduceAdd, Nat.add_zero] <;> omega
  · -- the bound `x < a + b`
    have b := bound_case hA hRu h5 (hstd (F.shift 2) S.hyp)
    simp only [x2, Nat.reduceAdd, Nat.add_zero] at b
    have hx := b s2 s3 s4 s5 s6 s7 s8 hw
    -- `-x` is not a high between two doublets, so `u` is a singleton, and it is low
    have s0 : F.x 0 < 0 := by
      by_contra c
      have := (hPe n F S.hyp (by omega) (by omega) s2 s3 s4).2
      omega
    have u := (S.pos 1).pmp (by omega) s2 s3
    have u' := (S.pos 1).low (by omega) s2 s3
    have v := (S.neg 0).pmp
    simp only [A.flip_x, Nat.reduceAdd, Nat.zero_add] at u u' v
    have v' := v (by omega) (by omega) (by omega)
    exact triple_case hA hFi S s0 (by omega) s3 s4 s6 s7 (by omega) hw hx

/-- **Lemma 10.1.** No low singleton. -/
theorem noLowStatement (hF : FrameStatement) (hA : AdjStatement) (hRu : RulesStatement)
    (hFi : FirstStatement) (hT : ThreeStatement) (hN : SmallStatement)
    (hC : FourContactStatement) (hL : LowStatement) (hK : FlankStatement)
    (h4 : NoFourStatement) (hD : DoubletsStatement) (h5 : NoFiveStatement)
    (hM : SmallerDoubletStatement) (hPe : PeakStatement) : NoLowStatement := by
  rintro n F h ⟨s0, s1, s2, hw⟩
  have hstd : ∀ F : Frame n, Hyp F → Std F := std hF hA hT hN hC hL hK h4 h5
  have hn := hN n F h
  have A := hF n F h.1 h.2.1
  have G := hF n (F.shift (n - 5)) h.1 h.2.1
  have per (k : ℕ) : F.x (n - 5 + (5 + k)) = F.x k := by
    apply A.D_mod
    · rw [show n - 5 + (5 + k) = k + n by omega, Nat.add_mod_right]
    · rw [show n - 5 + (5 + k) + 1 = k + 1 + n by omega, Nat.add_mod_right]
  have e5 := per 0
  have e6 := per 1
  have e7 := per 2
  simp only [Nat.reduceAdd] at e5 e6 e7
  refine no_low_six hF hA hRu hFi hD h5 hM hPe hstd (hstd (F.shift (n - 5)).flip h)
    ?_ ?_ ?_ ?_ <;> simp only [G.flip_x, A.shift_x, e5, e6, e7] <;> omega

end NoLow
end BergeFulkersonPermutation
end GraphPuzzles
