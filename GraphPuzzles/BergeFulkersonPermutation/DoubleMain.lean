module

public import GraphPuzzles.BergeFulkersonPermutation.DoubleContact

@[expose] public section

/-!
# Doublets and singletons

The five statements of Section 9: the comparison for three steps, two adjacent doublets, the
absence of contacts at distance five, and the two parts of Lemma 9.4.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Double

/-- The comparison for three steps `s, -u, -v` with `s > u + v`. -/
theorem shortFirstStatement (hF : FrameStatement) (hA : AdjStatement) (hFi : FirstStatement)
    (hN : SmallStatement) : ShortFirstStatement := by
  intro n F h s0 s1 s2 hs
  have A := hF n F h.1 h.2.1
  have hn := hN n F h
  refine short_first hA hFi A (by omega) (fun s ↦ ?_) h s0 s1 s2 hs
  obtain ⟨h1, h2, -⟩ := hA n (F.shift s) h
  rw [A.shift_x, Nat.add_zero] at h1 h2
  have h3 := abs_le.1 h2
  have e : F.x s % 2 = 0 := A.D_even s (s + 1)
  exact ⟨(le_abs.1 h1).imp id fun h ↦ by omega, h3.2, by omega, e⟩

/-- **Lemma 9.2 (two adjacent doublets).** -/
theorem doubletsStatement (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hN : SmallStatement) (hC : FourContactStatement) (hV : FiveStatement) (hL : LowStatement)
    (hK : FlankStatement) (h4 : NoFourStatement) : DoubletsStatement :=
  fun _ F h ↦ doublets (std hF hA hT hN hC hV hL hK h4 F h)

/-- **Lemma 9.3 (no contact at distance five).** -/
theorem noFiveStatement (hF : FrameStatement) (hA : AdjStatement) (hR : RulesStatement)
    (hFi : FirstStatement) (hT : ThreeStatement) (hN : SmallStatement)
    (hC : FourContactStatement) (hV : FiveStatement) (hL : LowStatement)
    (hK : FlankStatement) (h4 : NoFourStatement) : NoFiveStatement := by
  intro n F h
  have hStd : ∀ F : Frame n, Hyp F → Std F := std hF hA hT hN hC hV hL hK h4
  have S := hStd F h
  have A := S.api
  have hn := S.nine
  have e1 := contact hA hR hFi hStd h
  have e2 := contact hA hR hFi hStd (F := F.flip) h
  rw [A.flip_D] at e2
  have m0 : F.m 0 ≠ 5 := fun e ↦ e1 ((m_eq A (by omega)).1 e)
  have p0 : F.p 0 ≠ 5 := fun e ↦ by
    have := (p_eq A (by omega)).1 e
    omega
  exact ⟨m0, p0, (hV n F h).1 p0 m0⟩

/-- **Lemma 9.4(ii).** The smaller of two adjacent doublets has doublets on both sides. -/
theorem smallerDoubletStatement (hF : FrameStatement) (hA : AdjStatement)
    (hR : RulesStatement) (hFi : FirstStatement) (hT : ThreeStatement) (hN : SmallStatement)
    (hC : FourContactStatement) (hV : FiveStatement) (hL : LowStatement)
    (hK : FlankStatement) (h4 : NoFourStatement) : SmallerDoubletStatement := by
  intro n F h s0 s1 s2 s3 s4 s5 hPQ
  have S := std hF hA hT hN hC hV hL hK h4 F h
  have A := S.api
  have hn := S.nine
  have nf := noFiveStatement hF hA hR hFi hT hN hC hV hL hK h4
  have b2 := S.step 2
  have b3 := S.step 3
  have b4 := S.step 4
  have b5 := S.step 5
  have b6 := S.step 6
  have hQ := (S.neg 3).dbl
  simp only [A.flip_x, Nat.reduceAdd] at hQ
  have hQ := hQ (by omega) (by omega)
  have big : -F.x 3 - F.x 4 < F.x 2 ∧ n - F.x 3 - F.x 4 < F.x 2 + F.x 5 := by
    refine ((doublets S s0 s1 s2 s3 s4 s5).2 hPQ).2.resolve_right fun e ↦ ?_
    have := (nf n (F.shift 1) h).1
    rw [A.shift_m, e.2.2, Nat.mod_eq_of_lt (by omega)] at this
    exact this (by simp [rel])
  by_contra hc
  have x3 : F.x 3 = F.D 3 4 := rfl
  have d5 : F.D 3 5 = F.x 3 + F.x 4 := step_red A 3 4 (by omega) (by omega)
  have d6 : F.D 3 6 = F.x 3 + F.x 4 + F.x 5 := by
    rw [← d5]; exact step_red A 3 5 (by omega) (by omega)
  have r := (nf n (F.shift 2) h).2.2.2.1
  simp only [A.shift_x, A.shift_D, Nat.add_zero, Nat.reduceAdd] at r
  have := r s2 (by omega) (by omega)
  omega

/-- **Lemma 9.4(i).** A singleton between two doublets. -/
theorem peakStatement (hF : FrameStatement) (hA : AdjStatement) (hR : RulesStatement)
    (hFi : FirstStatement) (hT : ThreeStatement) (hN : SmallStatement)
    (hC : FourContactStatement) (hV : FiveStatement) (hL : LowStatement)
    (hK : FlankStatement) (h4 : NoFourStatement) : PeakStatement := by
  intro n F h s0 s1 s2 s3 s4
  have S := std hF hA hT hN hC hV hL hK h4 F h
  have A := S.api
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  have hi := (S.pos 0).highr s0 s1 s2 s3
  simp only [Nat.zero_add] at hi
  have x1 : F.x 1 = F.D 1 2 := rfl
  have d3 : F.D 1 3 = F.x 1 + F.x 2 := step_red A 1 2 (by omega) (by omega)
  have d4 : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by
    rw [← d3]; exact step_red A 1 3 (by omega) (by omega)
  have r := (noFiveStatement hF hA hR hFi hT hN hC hV hL hK h4 n F h).2.2.2.2.2.2.2.2.2
    s0 (by omega) s4
  omega

end Double
end BergeFulkersonPermutation
end GraphPuzzles
