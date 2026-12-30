module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Block
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Success
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Distinct

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n k r : ℕ} {F : Frame n}

/-- Each comparison is decided by two distinct marks of one trial. A leaf
gives a successful trial using only comparisons on its branch. -/
theorem branch_sound (hf : TwoHyp F) (hk : k ≤ n) (hm : Models F k r)
    {R : OrderList} (hr : Ordered F R) (c : Branch) (hc : branchB k r R c = true) : False := by
  induction c generalizing R with
  | win i j w =>
    rw [branchB, Bool.and_eq_true] at hc
    exact win_sound (data_of_trial hf hk hm hc.1) hr hc.2
  | split i j a b e f ps qs l u ihl ihu =>
    simp only [branchB, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨ht,hd⟩,hl⟩,hu⟩ := hc
    have ne := ne_sound (data_of_trial hf hk hm ht) hd
    rcases lt_or_gt_of_ne ne with he | he
    · exact ihl (hr.insert he) hl
    · exact ihu (hr.insert he) hu

theorem Certified.rejected {rs : List ℕ} (h : Certified k rs) : ∀ t ∈ rs, Rejected k t := by
  intro t ht n F hf hk he
  obtain ⟨c,hc⟩ := h t ht
  subst t
  exact branch_sound hf hk (models_record F k hf.1 hk) (by simp [Ordered]) c hc

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
