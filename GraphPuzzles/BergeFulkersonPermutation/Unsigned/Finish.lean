module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Sound
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.CyclicSum
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Layers
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Display

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

/-! The four-label projection and the global contradiction. -/

variable {n : ℕ}

private def reverseFirst : Branch :=
  (.win 0 1 (.two 1 2 0 3 8 14 [1,9,8] [3,15,14] [0,2] [1,2,5,6]))

private def reverseMiddle : Branch :=
  (.split 0 1 2 1 3 0 [3,15,14] [1,9,8]
    (.split 2 3 2 1 7 4 [7,23,22] [5,17,16]
    (.split 0 3 1 3 0 4 [1,9,8] [6,4,5,17,16]
    (.split 0 3 0 2 3 7 [0,2,3,15,14] [7,23,22]
    (.win 0 3 (.four [14,8,22,16] [[0,2,3,15,14],[1,9,8],[7,23,22],[6,4,5,17,16]] [0,1,2,3,4,6,5,7]))
    (.win 0 3 (.four [14,8,22,16] [[0,2,3,15,14],[1,9,8],[7,23,22],[6,4,5,17,16]] [0,1,2,3,6,4,5,7])))
    (.split 0 3 0 3 3 4 [0,2,3,15,14] [6,4,5,17,16]
    (.split 0 3 0 2 3 7 [0,2,3,15,14] [7,23,22]
    (.win 0 3 (.four [14,8,22,16] [[0,2,3,15,14],[1,9,8],[7,23,22],[6,4,5,17,16]] [0,1,2,3,4,6,7,5]))
    (.win 0 3 (.four [14,8,22,16] [[0,2,3,15,14],[1,9,8],[7,23,22],[6,4,5,17,16]] [0,1,2,3,6,4,7,5])))
    (.win 0 3 (.four [14,8,22,16] [[0,2,3,15,14],[1,9,8],[7,23,22],[6,4,5,17,16]] [0,1,2,3,6,7,4,5]))))
    (.win 2 3 (.two 1 2 0 3 16 22 [5,17,16] [7,23,22] [4,6] [1,2,5,6])))
    (.win 0 1 (.two 1 2 0 3 8 14 [1,9,8] [3,15,14] [0,2] [1,2,5,6])))

set_option maxHeartbeats 1500000 in
/-- Slots 3, 0 and 7 denote the predecessor of 1, the successor of 0 and the
predecessor of 3 on the other rim. The three inequalities use the same path
and word tests as the finite elimination. -/
theorem exterior_order (F : Frame n) (hf : TwoHyp F) (hk : 4 ≤ n)
    (he : record F 4 = 1105) : 3 < F.m 1 ∧ F.m 1 < F.p 0 ∧ F.p 0 < F.m 3 := by
  have hm := models_record F 4 hf.1 hk
  rw [he] at hm
  have T := data_of_trial (i := 0) (j := 3) hf hk hm (by decide)
  have h3 := (Terminal.rank_bounds (e := 3) T (by decide)).1
  have h30 := ne_sound (a := 0) (b := 1) (e := 3) (f := 0)
    (ps := [0,2,3,15,14]) (qs := [1,9,8]) T (by decide)
  have h07 := ne_sound (a := 1) (b := 2) (e := 0) (f := 7)
    (ps := [1,9,8]) (qs := [7,23,22]) T (by decide)
  change 4 ≤ rank F 3 ∧ rank F 3 < rank F 0 ∧ rank F 0 < rank F 7
  refine ⟨h3, ?_, ?_⟩
  · exact (lt_or_gt_of_ne h30).resolve_right fun h =>
      branch_sound hf hk hm (R := [(0,3)]) (by simpa [Ordered] using h)
        reverseFirst (by decide +kernel)
  · exact (lt_or_gt_of_ne h07).resolve_right fun h =>
      branch_sound hf hk hm (R := [(7,0)]) (by simpa [Ordered] using h)
        reverseMiddle (by decide +kernel)

/-- It suffices to cover all windows at width eleven and verify the first
two overlapping four-label projections. -/
theorem selection_of_windows {S : List ℕ} (g : Good 11 S)
    (hp : ∀ r ∈ S, (first4 r = 1105 ∨ first4 r = 260) ∧ second4 r = first4 r) :
    Selection := by
  intro n π ho hn
  by_contra fail
  let F : Frame n := ⟨π, ⟨0, by omega⟩, true, true⟩
  have hf : TwoHyp F := ⟨ho, hn, fun i l hl lt hs => fail ⟨i,l,hl,lt,hs⟩⟩
  have h4 : 4 ≤ n := le_trans (by decide) (g n F hf).1
  obtain ⟨G,hG,hs⟩ := g.uniform hp F hf
  exact cyclicSum G ho h4 fun i =>
    exterior_order (G.shift i.val) (hG.shift i.val) h4 (hs i.val)

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
