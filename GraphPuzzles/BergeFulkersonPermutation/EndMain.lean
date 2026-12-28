module

public import GraphPuzzles.BergeFulkersonPermutation.EndSeven

@[expose] public section

/-!
# The final contradiction

`EndStatement`: the standing hypothesis `Hyp F` never holds. Doublets alternate with highs
(`EndRuns`), seven steps starting at a high give a contact `0⁻ = 7` (`EndSeven`). In ten steps
there are the contacts `0⁻ = 7` and `3⁻ = 10`, and the comparison `ShortFirstStatement` for the
first three steps puts `1⁻` or `2⁻` among `4, …, 9`, where no contact is possible.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace End

variable {n : ℕ}

/-- Ten steps `h, -a, -b, k, -c, -d, l, -e, -f, m` starting at a high are impossible. -/
theorem ten_false (hFr : FrameStatement) (hAdj : AdjStatement) (hRu : RulesStatement)
    (hTh : ThreeStatement) (h4 : FourContactStatement) (hFl : FlankStatement)
    (hSF : ShortFirstStatement) (hN5 : NoFiveStatement) (hNL : NoLowStatement) {F : Frame n}
    (h : Hyp F) (s : Seven F) (t : Seven (F.shift 3)) : False := by
  have A := api hFr h
  have b1 := (x_bounds hFr hAdj h 1).1
  have b2 := (x_bounds hFr hAdj h 2).1
  have b3 := (x_bounds hFr hAdj h 3).2
  have b4 := (x_bounds hFr hAdj h 4).1
  have b9 := (x_bounds hFr hAdj h 9).2
  have b7 := (x_bounds hFr hAdj h 7).1
  have b8 := (x_bounds hFr hAdj h 8).1
  have ev : F.x 3 % 2 = 0 := A.D_even 3 4
  rw [abs_of_neg s.s1] at b1
  rw [abs_of_neg s.s2] at b2
  rw [abs_of_neg s.s4] at b4
  rw [abs_of_pos s.s3] at b3
  have hs := s.h3
  have hn : 10 < n := by
    have := h.1
    omega
  have E1 := (seven hFr hAdj hRu hTh h4 hFl hN5 hNL h (by omega) s).2
  have E2 := seven hFr hAdj hRu hTh h4 hFl hN5 hNL (hyp_shift h 3) (by omega) t
  have L1 := s.last hFr hAdj hN5 h
  have L2 := t.last hFr hAdj hN5 (hyp_shift h 3)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, h0, h3, h3', h6⟩ := s
  obtain ⟨_, _, _, _, t4, t5, t6, u0, u3, u3', u6⟩ := t
  simp only [shift_x hFr h, A.shift_D, Nat.reduceAdd] at E2 L2 t4 t5 t6 u0 u3 u3' u6
  rw [abs_of_neg t4] at b7
  rw [abs_of_neg t5] at b8
  rw [abs_of_pos t6] at b9
  have m3 : F.m 3 = 10 := by
    have := (A.m_iff 3 10).2 E2.1
    rwa [Nat.mod_eq_of_lt hn] at this
  have near : ∀ i d, 1 ≤ i → i ≤ 2 → 1 ≤ d → d ≤ 5 → Free F i (i + d) := by
    intro i d h1 h2 h3 h5
    refine no_contact hFr hAdj hTh h4 hFl hN5 hNL h (by omega) i d h3 h5 fun e ↦ ?_
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    all_goals simp only [Nat.reduceAdd]; omega
  have f17 : Free F 1 7 := free_of_sum A 1 6 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  have f28 : Free F 2 8 := free_of_sum A 2 6 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  have f18 : Free F 1 8 := free_of_sum A 1 7 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  have f29 : Free F 2 9 := free_of_sum A 2 7 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  have f19 : Free F 1 9 := free_of_sum A 1 8 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  have hF : ∀ i j, 1 ≤ i → i ≤ 2 → 3 < j → j < 10 → F.m i ≠ j := by
    intro i j h1 h2 h3 h10
    suffices hf : Free F i j from (hf.ne A (by omega) (by omega)).1
    by_cases h5 : j ≤ i + 5
    · have := near i (j - i) h1 h2 (by omega) (by omega)
      rwa [show i + (j - i) = j by omega] at this
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (i = 1 ∧ j = 7) ∨ (i = 1 ∧ j = 8) ∨ (i = 1 ∧ j = 9) ∨ (i = 2 ∧ j = 8) ∨
          (i = 2 ∧ j = 9) := by omega
      exacts [f17, f18, f19, f28, f29]
  have c := (hSF n F h s0 s1 s2 h0).2
  rw [m3] at c
  rcases c with c | c
  · exact hF 1 _ (by omega) (by omega) c.1 c.2 rfl
  · exact hF 2 _ (by omega) (by omega) c.1 c.2 rfl

/-- The pattern and its two repetitions give seven steps starting at a high. -/
theorem Pat.seven (hFr : FrameStatement) (hAdj : AdjStatement) (hTh : ThreeStatement)
    (hNF : NoFourStatement) (hDb : DoubletsStatement) (hSm : SmallerDoubletStatement)
    (hPk : PeakStatement) (hNL : NoLowStatement) {F : Frame n} (h : Hyp F) (hp : Pat F) :
    Seven (F.shift 2) := by
  have hq := hp.next hFr hAdj hTh hNF hDb hSm hPk hNL h
  have hr := hq.next hFr hAdj hTh hNF hDb hSm hPk hNL (hyp_shift h 3)
  have k0 := hp.peak hFr hAdj hTh hNL hPk h
  have k1 := hq.peak hFr hAdj hTh hNL hPk (hyp_shift h 3)
  have k2 := hr.peak hFr hAdj hTh hNL hPk (hyp_shift (hyp_shift h 3) 3)
  have r4 := hr.four hFr hAdj hTh hNL (hyp_shift (hyp_shift h 3) 3)
  simp only [Pat, shift_x hFr (hyp_shift h 3), shift_x hFr h, Nat.reduceAdd] at hp hq hr k0 k1 k2 r4
  constructor <;> simp only [shift_x hFr h, Nat.reduceAdd] <;> omega

/-- **The contradiction.** The standing hypothesis never holds. -/
theorem endStatement (hFr : FrameStatement) (hAdj : AdjStatement) (hRu : RulesStatement)
    (hTh : ThreeStatement) (h4 : FourContactStatement) (hFl : FlankStatement)
    (hNF : NoFourStatement) (hSF : ShortFirstStatement) (hDb : DoubletsStatement)
    (hN5 : NoFiveStatement) (hSm : SmallerDoubletStatement) (hPk : PeakStatement)
    (hNL : NoLowStatement) : EndStatement := by
  intro n F h
  obtain ⟨G, hG, hp⟩ := exists_pat hFr hAdj hNF h
  have s := hp.seven hFr hAdj hTh hNF hDb hSm hPk hNL hG
  have hq := hp.next hFr hAdj hTh hNF hDb hSm hPk hNL hG
  have t := hq.seven hFr hAdj hTh hNF hDb hSm hPk hNL (hyp_shift hG 3)
  refine ten_false hFr hAdj hRu hTh h4 hFl hSF hN5 hNL (hyp_shift hG 2) s ?_
  have e : ∀ k, ((G.shift 3).shift 2).x k = ((G.shift 2).shift 3).x k := fun k ↦ by
    rw [shift_x hFr (hyp_shift hG 3), shift_x hFr hG, shift_x hFr (hyp_shift hG 2),
      shift_x hFr hG]
    congr 1; omega
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := t
  simp only [e] at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩

end End
end BergeFulkersonPermutation
end GraphPuzzles
