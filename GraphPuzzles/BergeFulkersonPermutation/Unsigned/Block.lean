module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Branch
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.PackModels
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.LayerDefs

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n k r i j : ℕ} {F : Frame n}

/-- Every stored comparison agrees with the order on the first rim. -/
def Ordered (F : Frame n) (R : OrderList) : Prop :=
  ∀ e ∈ R, rank F e.1 < rank F e.2

/-- On inserting a comparison, its consequences remain valid. -/
theorem Ordered.insert {R : OrderList} (h : Ordered F R) {e f : ℕ}
    (hef : rank F e < rank F f) : Ordered F (insertOrder R e f) := by
  intro p hp
  unfold insertOrder at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    have hl : rank F x ≤ rank F e := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hu, he⟩ := List.mem_filter.mp hu
      rw [← beq_iff_eq.mp he]
      exact (h u hu).le
    have hr : rank F f ≤ rank F y := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hv, hf⟩ := List.mem_filter.mp hv
      rw [← beq_iff_eq.mp hf]
      exact (h v hv).le
    exact lt_of_le_of_lt hl (lt_of_lt_of_le hef hr)
  · exact h p hp

theorem data_of_trial (hf : TwoHyp F) (hk : k ≤ n) (hm : Models F k r)
    (ht : trialB k i j = true) : TrialData F k r i j := by
  obtain ⟨hij, hjk, hlen⟩ := of_decide_eq_true (show
    decide (i < j ∧ j < k ∧ (j-i = 1 ∨ j-i = 3 ∨ j-i = 5 ∨ j-i = 7)) = true from ht)
  exact ⟨hf, hk, hm, hij, hjk, hlen⟩

/-- Each packed record in the list has an accepted branch. -/
def Certified (k : ℕ) (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, ∃ c, branchB k r [] c = true

theorem block_certified {k : ℕ} {rs : List ℕ} (cs : List Branch)
    (h : blockB k rs cs = true) : Certified k rs := by
  induction rs generalizing cs with
  | nil => simp [Certified]
  | cons r rs ih =>
    cases cs with
    | nil => simp [blockB] at h
    | cons c cs =>
      rw [blockB, Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨c, h.1⟩
      · exact ih cs h.2 t ht

theorem Certified.append {xs ys : List ℕ} (hx : Certified k xs) (hy : Certified k ys) :
    Certified k (xs ++ ys) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hx r hr
  · exact hy r hr

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
