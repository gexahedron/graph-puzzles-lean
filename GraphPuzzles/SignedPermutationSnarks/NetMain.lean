module

public import GraphPuzzles.SignedPermutationSnarks.NetFlow
public import GraphPuzzles.SignedPermutationSnarks.NetRow

@[expose] public section

/-!
# Lemma 5.3: the integral test for segment problems
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Net

variable {ι : Type} [DecidableEq ι]

/-- A flow on the arcs of a row and the label arcs gives a solution in this row. -/
theorem RowOK.solve {R : List (Seg ι)} {I : Finset ι} (h : RowOK R I) (g : ι → ι → ℕ)
    (e : ι → ℕ) (hg : ∀ i k, g i k ≤ rowc R i k)
    (heq : ∀ i ∈ I, (∑ k ∈ I, (g k i : ℤ)) - (∑ k ∈ I, (g i k : ℤ)) + e i = rowd R i) :
    ∀ s ∈ R, s.Solved fun i ↦ 2 * (e i : ℤ) - 1 := by
  intro s hs
  have hv := h.valid s hs
  have hl := h.seg_nodup hs
  have hin : ∀ i ∈ s.l, ∀ k, g k i ≤ segc s k i := fun i hi k ↦ by
    refine (hg k i).trans_eq (pick h.nodup hs hi _ fun r hr ↦ ?_)
    simp [segc, hr]
  have hout : ∀ i ∈ s.l, ∀ k, g i k ≤ segc s i k := fun i hi k ↦ by
    refine (hg i k).trans_eq (pick h.nodup hs hi _ fun r hr ↦ ?_)
    simp [segc, hr]
  let G : ℕ → ℕ := fun j ↦ if hj : 0 < j ∧ j < s.l.length then
    g (s.l[j - 1]'(by omega)) (s.l[j]'hj.2) else 0
  have hG1 : ∀ j, G j ≤ 1 := fun j ↦ by
    dsimp only [G]
    split_ifs with hj
    · exact (hin _ (List.getElem_mem _) _).trans (segc_le _ _ _)
    · omega
  have hGin : ∀ j (hj : j < s.l.length), ∑ k ∈ I, (g k (s.l[j]) : ℤ) = G j := by
    intro j hj
    rcases j with _ | j
    · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp [G])
      have := hin _ (List.getElem_mem hj) k
      rw [segc_first hl hj] at this
      exact_mod_cast Nat.le_zero.1 this
    · rw [Finset.sum_eq_single (s.l[j])]
      · simp [G, hj]
      · intro k _ hk
        have := hin _ (List.getElem_mem hj) k
        rw [segc_in hl hj] at this
        simp only [hk, ↓reduceIte] at this
        exact_mod_cast Nat.le_zero.1 this
      · intro hn
        exact absurd (h.mem hs _ (List.getElem_mem _)) hn
  have hGout : ∀ j (hj : j < s.l.length), ∑ k ∈ I, (g (s.l[j]) k : ℤ) = G (j + 1) := by
    intro j hj
    by_cases hj' : j + 1 < s.l.length
    · rw [Finset.sum_eq_single (s.l[j + 1])]
      · simp [G, hj']
      · intro k _ hk
        have := hout _ (List.getElem_mem hj) k
        rw [segc_out hl hj'] at this
        simp only [hk, ↓reduceIte] at this
        exact_mod_cast Nat.le_zero.1 this
      · intro hn
        exact absurd (h.mem hs _ (List.getElem_mem _)) hn
    · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp [G, hj'])
      have := hout _ (List.getElem_mem hj) k
      rw [segc_last hl hj hj'] at this
      exact_mod_cast Nat.le_zero.1 this
  have hd : ∀ j (hj : j < s.l.length),
      2 * rowd R (s.l[j]) = s.cmin (j + 1) - s.cmin j + 1 := by
    intro j hj
    have : rowd R (s.l[j]) = segd s (s.l[j]) :=
      pick h.nodup hs (List.getElem_mem hj) (fun r ↦ segd r (s.l[j])) fun r hr ↦ by
        simp [segd, hr]
    rw [this, segd]
    simp only [List.getElem_mem, ↓reduceIte, hl.idxOf_getElem j hj]
    exact two_mul_half hv hj
  have key : ∀ j, j ≤ s.l.length →
      s.u + ((s.l.take j).map fun i ↦ 2 * (e i : ℤ) - 1).sum = s.cmin j + 2 * G j := by
    intro j
    induction j with
    | zero => intro _; simp [Seg.cmin, G]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := heq _ (h.mem hs _ (List.getElem_mem (show j < s.l.length by omega)))
      rw [hGin, hGout] at h2
      have h3 := hd j (by omega)
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith
  intro j hj
  rw [key j hj]
  obtain ⟨v1, v2, v3, v4, -, v6⟩ := hv
  have hg1 := hG1 j
  by_cases h0 : j = 0
  · subst h0
    have : G 0 = 0 := by simp [G]
    rw [this]
    refine ⟨by simpa [Seg.cmin] using v1, by simpa [Seg.cmin] using v2, fun hj0 ↦ ?_⟩
    have := v6 (List.length_eq_zero_iff.1 hj0.symm)
    simp [Seg.cmin, this]
  by_cases h1 : j = s.l.length
  · have h2 : G j = 0 := by simp [G, h1]
    have h3 : s.cmin j = s.u' := by simp [Seg.cmin, ← h1, h0]
    rw [h2, h3]
    exact ⟨by simpa using v3, by simpa using v4, by simp⟩
  · have h3 : 1 ≤ s.cmin j ∧ s.cmin j ≤ 2 := by
      simp only [Seg.cmin, h0, h1, ↓reduceIte]
      split_ifs <;> norm_num
    exact ⟨by omega, by omega, fun h ↦ absurd h h1⟩

/-- The capacities of the network `N`: `inl i` is `a_i` and `inr i` is `b_i`. -/
def capN (P : SegProblem ι) (I : Finset ι) : I ⊕ I → I ⊕ I → ℕ
  | .inl i, .inl k => rowc P.row1 i k
  | .inr i, .inr k => rowc P.row2 k i
  | .inr i, .inl k => if i = k then 1 else 0
  | .inl _, .inr _ => 0

/-- The demands. -/
def demN (P : SegProblem ι) (I : Finset ι) : I ⊕ I → ℤ
  | .inl i => rowd P.row1 i
  | .inr i => -rowd P.row2 i

theorem sum_part {I X : Finset ι} (p : I → Prop) [DecidablePred p]
    (hX : ∀ i, i ∈ X ↔ ∃ h : i ∈ I, p ⟨i, h⟩) (F : ι → ℤ) :
    ∑ i ∈ X, F i = ∑ i : I, if p i then F i else 0 := by
  have h1 : X = I.filter (· ∈ X) := by
    ext i; simp only [Finset.mem_filter, hX]; tauto
  rw [h1, Finset.sum_filter, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hX]

theorem sum_part_compl {I X : Finset ι} (p : I → Prop) [DecidablePred p]
    (hX : ∀ i, i ∈ X ↔ ∃ h : i ∈ I, p ⟨i, h⟩) (F : ι → ℤ) :
    ∑ i ∈ I \ X, F i = ∑ i : I, if p i then 0 else F i := by
  rw [sum_part (fun i ↦ ¬ p i) (fun i ↦ ?_)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : p i <;> simp [h]
  · by_cases hi : i ∈ I <;> simp [hX, hi]

/-- **Lemma 5.3**, given the integral max-flow min-cut theorem. -/
theorem netStatement (hM : MaxFlowMinCutStatement) : NetStatement := by
  classical
  intro ι _ P I ⟨hv1, hv2, hn1, he1, hn2, he2, hsum⟩ hno
  have h1 : RowOK P.row1 I := ⟨hv1, hn1, he1⟩
  have h2 : RowOK P.row2 I := ⟨hv2, hn2, he2⟩
  have hd : ∑ v, demN P I v = 0 := by
    simp only [Fintype.sum_sum_type, demN, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort I (rowd P.row1), Finset.sum_coe_sort I (rowd P.row2)]
    have := h1.total
    have := h2.total
    linarith
  rcases demand hM (capN P I) (demN P I) hd with ⟨f, hf, hfd⟩ | ⟨W, hW⟩
  · refine absurd ?_ hno
    let gA : ι → ι → ℕ := fun i k ↦
      if h : i ∈ I ∧ k ∈ I then f (.inl ⟨i, h.1⟩) (.inl ⟨k, h.2⟩) else 0
    let gB : ι → ι → ℕ := fun i k ↦
      if h : i ∈ I ∧ k ∈ I then f (.inr ⟨k, h.2⟩) (.inr ⟨i, h.1⟩) else 0
    let e : ι → ℕ := fun i ↦ if h : i ∈ I then f (.inr ⟨i, h⟩) (.inl ⟨i, h⟩) else 0
    have hab : ∀ i k : I, f (.inl i) (.inr k) = 0 := fun i k ↦ Nat.le_zero.1 (hf _ _)
    have hba : ∀ i k : I, i ≠ k → f (.inr i) (.inl k) = 0 := fun i k hik ↦ by
      have := hf (.inr i) (.inl k)
      simpa [capN, hik] using this
    have he : ∀ i, e i ≤ 1 := fun i ↦ by
      dsimp only [e]
      split_ifs with hi
      · have := hf (.inr ⟨i, hi⟩) (.inl ⟨i, hi⟩)
        simpa [capN] using this
      · omega
    refine ⟨fun i ↦ 2 * (e i : ℤ) - 1, fun i ↦ ?_, h1.solve gA e ?_ ?_, h2.solve gB e ?_ ?_⟩
    · have := he i
      dsimp only
      omega
    · intro i k
      dsimp only [gA]
      split_ifs with h
      · exact hf (.inl ⟨i, h.1⟩) (.inl ⟨k, h.2⟩)
      · omega
    · intro i hi
      have h := hfd (.inl ⟨i, hi⟩)
      simp only [Fintype.sum_sum_type, demN, hab, Nat.cast_zero, Finset.sum_const_zero,
        add_zero] at h
      have hs : ∑ k : I, (f (.inr k) (.inl ⟨i, hi⟩) : ℤ) = f (.inr ⟨i, hi⟩) (.inl ⟨i, hi⟩) :=
        Finset.sum_eq_single _ (fun k _ hk ↦ by rw [hba _ _ hk]; rfl)
          (fun hn ↦ absurd (Finset.mem_univ _) hn)
      rw [hs] at h
      rw [← Finset.sum_coe_sort I, ← Finset.sum_coe_sort I, ← h]
      simp only [gA, e, hi, Finset.coe_mem, and_self, ↓reduceDIte]
      ring
    · intro i k
      dsimp only [gB]
      split_ifs with h
      · exact hf (.inr ⟨k, h.2⟩) (.inr ⟨i, h.1⟩)
      · omega
    · intro i hi
      have h := hfd (.inr ⟨i, hi⟩)
      simp only [Fintype.sum_sum_type, demN, hab, Nat.cast_zero, Finset.sum_const_zero,
        zero_add] at h
      have hs : ∑ k : I, (f (.inr ⟨i, hi⟩) (.inl k) : ℤ) = f (.inr ⟨i, hi⟩) (.inl ⟨i, hi⟩) :=
        Finset.sum_eq_single _ (fun k _ hk ↦ by rw [hba _ _ hk.symm]; rfl)
          (fun hn ↦ absurd (Finset.mem_univ _) hn)
      rw [hs] at h
      rw [← Finset.sum_coe_sort I, ← Finset.sum_coe_sort I, ← neg_inj, ← h]
      simp only [gB, e, hi, Finset.coe_mem, and_self, ↓reduceDIte]
      ring
  · let pX : I → Prop := fun i ↦ Sum.inl i ∈ W
    let pY : I → Prop := fun i ↦ Sum.inr i ∈ W
    let X := I.filter fun i ↦ ∃ h : i ∈ I, pX ⟨i, h⟩
    let Y := I.filter fun i ↦ ∃ h : i ∈ I, pY ⟨i, h⟩
    have hX : X ⊆ I := Finset.filter_subset _ _
    have hY : Y ⊆ I := Finset.filter_subset _ _
    have mX : ∀ i, i ∈ X ↔ ∃ h : i ∈ I, pX ⟨i, h⟩ := fun i ↦ by
      simp only [X, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩
    have mY : ∀ i, i ∈ Y ↔ ∃ h : i ∈ I, pY ⟨i, h⟩ := fun i ↦ by
      simp only [Y, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩
    refine ⟨X, Y, hX, hY, ?_⟩
    have k1 := h1.first hX
    have k2 := h2.second hY
    have hcard : (((X \ Y) ∪ (Y \ X)).card : ℤ) = X.card - Y.card + 2 * (Y \ X).card := by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_left.2 fun a ha hb ↦ by simp_all)]
      have a1 := Finset.card_sdiff_add_card_inter X Y
      have a2 := Finset.card_sdiff_add_card_inter Y X
      rw [Finset.inter_comm] at a2
      omega
    have e1 : ∑ i ∈ X, ∑ k ∈ I \ X, (rowc P.row1 i k : ℤ) =
        ∑ i : I, ∑ k : I, if pX i ∧ ¬ pX k then (rowc P.row1 i k : ℤ) else 0 := by
      rw [sum_part pX mX]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_part_compl pX mX]
      by_cases h : pX i <;> simp [h]
    have e2 : ∑ i ∈ Y, ∑ k ∈ I \ Y, (rowc P.row2 k i : ℤ) =
        ∑ i : I, ∑ k : I, if pY i ∧ ¬ pY k then (rowc P.row2 k i : ℤ) else 0 := by
      rw [sum_part pY mY]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_part_compl pY mY]
      by_cases h : pY i <;> simp [h]
    have e3 : ((Y \ X).card : ℤ) =
        ∑ i : I, ∑ k : I, if pY i ∧ ¬ pX k then ((if i = k then 1 else 0 : ℕ) : ℤ) else 0 := by
      have mYX : ∀ i, i ∈ Y \ X ↔ ∃ h : i ∈ I, pY ⟨i, h⟩ ∧ ¬ pX ⟨i, h⟩ := fun i ↦ by
        by_cases hi : i ∈ I <;> simp [mX, mY, hi]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum,
        sum_part (fun i ↦ pY i ∧ ¬ pX i) mYX fun _ ↦ ((1 : ℕ) : ℤ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
      simp
    have e4 : ∑ i ∈ X, rowd P.row1 i = ∑ i : I, if pX i then rowd P.row1 i else 0 :=
      sum_part pX mX _
    have e5 : ∑ i ∈ Y, rowd P.row2 i = ∑ i : I, if pY i then rowd P.row2 i else 0 :=
      sum_part pY mY _
    have e6 : (∑ i : I, if pY i then -rowd P.row2 i else 0) =
        -∑ i : I, if pY i then rowd P.row2 i else 0 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, capN, demN, Nat.cast_zero, ite_self,
      Finset.sum_const_zero, zero_add] at hW
    simp only [pX, pY] at e1 e2 e3 e4 e5 e6
    rw [← e1, ← e2, ← e3, ← e4, e6, ← e5] at hW
    rw [hcard, SegProblem.M, SegProblem.m]
    linarith

end Net
end SignedPermutationSnarks
end GraphPuzzles
