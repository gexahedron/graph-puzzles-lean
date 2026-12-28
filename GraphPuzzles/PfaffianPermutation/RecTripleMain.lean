module

public import GraphPuzzles.PfaffianPermutation.RecTripleList
public import GraphPuzzles.PfaffianPermutation.WinReadMain
public import GraphPuzzles.PfaffianPermutation.WinExtMain

@[expose] public section

/-!
# Records of triples

Section 9 of *Graph Puzzles IV.8*: the record at an inner label of a window, its uniqueness, and
the relation given by (P1) and (P2) for two records that occur.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecTriple

open RemovableCircuits BergeFulkersonPermutation Missing WinSpec Rec
open Win (Anchored rowB Occurs WinOccurs MatesOn RowOccurs)

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin 9 → Fin n}

/-! ### Mates -/

theorem uniqueA (hA : Anchored π f rowB9b) {x y z : Fin n} (h1 : MatesA f x y)
    (h2 : MatesA f x z) : y = z := Circuit.mates_unique hA.two_le hA.reads.1 h1 h2

theorem uniqueB (hA : Anchored π f rowB9b) {x y z : Fin n} (h1 : MatesB π f rowB9b x y)
    (h2 : MatesB π f rowB9b x z) : y = z :=
  π.injective (Circuit.mates_unique (h := rowB π f rowB9b) hA.two_le hA.reads.2 h1 h2)

/-! ### The record of an inner label of a window -/

/-- The record centred at an inner label of a window that occurs is read from the triple of this
label. -/
theorem recordAtStatement : RecordAtStatement := by
  intro n π f y w c hw h1 h2
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have hl : d + 1 + 1 < w.conf.types.length := h2
  have m1 := hw.mates d (by omega)
  have m2 := hw.mates (d + 1) h2
  simp only [recordAt, Nat.add_sub_cancel, beq_iff_eq]
  by_cases hr : (w.row + d) % 2 = 0
  · have hr' : (w.row + (d + 1)) % 2 = 1 := by omega
    rw [hr] at m1
    rw [hr'] at m2
    simp only [hr, ↓reduceIte]
    exact ⟨_, rfl, WinRead.pickStatement _ _ _ _ _ y _ [d, d + 1, d + 1 + 1] hw.conf (by simp; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
      WinRead.pick_length _ _, m1, m2⟩
  · have hr0 : (w.row + d) % 2 = 1 := by omega
    have hr' : (w.row + (d + 1)) % 2 = 0 := by omega
    rw [hr0] at m1
    rw [hr'] at m2
    simp only [hr, ↓reduceIte]
    exact ⟨_, rfl, WinRead.pickStatement _ _ _ _ _ y _ [d + 1 + 1, d + 1, d] hw.conf (by simp; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
      WinRead.pick_length _ _, Or.symm m2, Or.symm m1⟩

/-- The record centred at a label is unique. -/
theorem recordUniqueStatement : RecordUniqueStatement := by
  intro n π f hA y y' c c' h h' he
  have h0 : y 0 = y' 0 := uniqueA hA h.mateA.symm (he ▸ h'.mateA.symm)
  have h2 : y 2 = y' 2 := uniqueB hA h.mateB (he ▸ h'.mateB)
  refine WinRead.occurs_unique hA h'.conf (WinRead.occurs_congr h.conf fun i hi ↦ ?_)
    (h.len.trans h'.len.symm)
  rw [h.len] at hi
  interval_cases i <;> assumption

/-! ### Two triples with a common label -/

/-- If two triples share a label, their centres are at most two steps apart. -/
theorem shareStatement : ShareStatement := by
  intro n π f hA y y' c c' h h' i hi j hj he
  have a := h.mateA
  have b := h.mateB
  have a' := h'.mateA
  have b' := h'.mateB
  have tA : ∀ z : ℕ → Fin n, IsTraversal π f rowB9b false z → z 0 = y 1 →
      z 1 = y 0 ∧ MatesB π f rowB9b (y 0) (z 2) := by
    intro z hz h0
    have z0 : MatesA f (z 0) (z 1) := hz 0
    have z1 : MatesB π f rowB9b (z 1) (z 2) := hz 1
    rw [h0] at z0
    have e := uniqueA hA z0 a.symm
    exact ⟨e, e ▸ z1⟩
  have tB : ∀ z : ℕ → Fin n, IsTraversal π f rowB9b true z → z 0 = y 1 →
      z 1 = y 2 ∧ MatesA f (y 2) (z 2) := by
    intro z hz h0
    have z0 : MatesB π f rowB9b (z 0) (z 1) := hz 0
    have z1 : MatesA f (z 1) (z 2) := hz 1
    rw [h0] at z0
    have e := uniqueB hA z0 b
    exact ⟨e, e ▸ z1⟩
  interval_cases i <;> interval_cases j
  · exact .inl (uniqueA hA a (he ▸ a'))
  · exact .inr ⟨false, fun z hz h0 ↦ .inl ((tA z hz h0).1.trans he)⟩
  · exact .inr ⟨false, fun z hz h0 ↦ .inr (uniqueB hA (tA z hz h0).2 (he ▸ b'.symm))⟩
  · exact .inr ⟨false, fun z hz h0 ↦ .inl ((tA z hz h0).1.trans (uniqueA hA a.symm (he ▸ a')))⟩
  · exact .inl he
  · exact .inr ⟨true, fun z hz h0 ↦
      .inl ((tB z hz h0).1.trans (uniqueB hA b (he ▸ b'.symm)))⟩
  · exact .inr ⟨true, fun z hz h0 ↦ .inr (uniqueA hA (tB z hz h0).2 (he ▸ a'))⟩
  · exact .inr ⟨true, fun z hz h0 ↦ .inl ((tB z hz h0).1.trans he)⟩
  · exact .inl (uniqueB hA b.symm (he ▸ b'.symm))

/-! ### Two disjoint triples -/

/-- The order of the six labels on one row is one of the orders that the specification lists. -/
theorem mem_pairOrders {h : Fin 9 → Fin n} {s : ℕ → Fin n} (H : StrictMono fun j ↦ off (h 0) (h j))
    {c a b : Conf} {r : ℕ} (hl : c.types.length = 6) (R : RowOccurs h s (c.codes r) (c.ord r))
    (ht : pairTypes a b = c.types) (ha : a.ord r = (c.ord r).filter (· < 3))
    (hb : (b.ord r).map (· + 3) = (c.ord r).filter fun x ↦ !decide (x < 3))
    (hm : if r = 0 then MatesA h (s 0) (s 1) ∧ MatesA h (s 3) (s 4)
      else MatesA h (s 1) (s 2) ∧ MatesA h (s 4) (s 5)) : c.ord r ∈ pairOrders a b r := by
  have h2 : 2 ≤ 8 := by decide
  have hc : (c.codes r).length = 6 := by rw [WinRead.codes_length, hl]
  rw [pairOrders, List.mem_filter, ha, hb, ht, Bool.and_eq_true]
  refine ⟨mergesStatement _ _, WinExt.gapSorted_row h2 H R, ?_⟩
  have adj : ∀ i < 6, ∀ j < 6, MatesA h (s i) (s j) → adjacent (c.ord r) i j = true :=
    fun i hi j hj hij ↦ WinExt.mates_adjacent h2 H R (by omega) (by omega) hij
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true] at hm adj ⊢
    exact ⟨adj 0 (by decide) 1 (by decide) hm.1, adj 3 (by decide) 4 (by decide) hm.2⟩
  · simp only [hr, ↓reduceIte, beq_iff_eq, Bool.and_eq_true] at hm ⊢
    exact ⟨adj 1 (by decide) 2 (by decide) hm.1, adj 4 (by decide) 5 (by decide) hm.2⟩

/-- Six distinct labels that form two triples are read as one of the configurations of (P2). -/
theorem pairStatement : PairStatement := by
  intro n π f hA y y' a b h h' hne
  have ho : ∀ i < 6, join y y' i ∉ Set.range f := by
    intro i hi
    unfold join
    split_ifs with h3
    · exact h.conf.out i (by rw [h.len]; exact h3)
    · exact h'.conf.out _ (by rw [h'.len]; omega)
  have hi : ∀ i < 6, ∀ j < 6, join y y' i = join y y' j → i = j := by
    intro i hi j hj he
    unfold join at he
    split_ifs at he with h1 h2 h2
    · exact h.conf.inj i (by rw [h.len]; exact h1) j (by rw [h.len]; exact h2) he
    · exact absurd he (hne i h1 _ (by omega))
    · exact absurd he.symm (hne j h2 _ (by omega))
    · have := h'.conf.inj _ (by rw [h'.len]; omega) _ (by rw [h'.len]; omega) he
      omega
  obtain ⟨c, hc, hl, -⟩ := WinRead.readStatement n 8 π f rowB9b hA 6 (join y y') ho hi
  have ea : c.pick [0, 1, 2] = a := by
    refine WinRead.occurs_unique hA h.conf (WinRead.occurs_congr
      (WinRead.pickStatement _ _ _ _ _ _ c [0, 1, 2] hc (by decide)
        (by simp [hl])) fun i hi ↦ ?_) ((WinRead.pick_length _ _).trans h.len.symm)
    replace hi : i < 3 := hi.trans_eq (WinRead.pick_length _ _)
    interval_cases i <;> rfl
  have eb : c.pick [3, 4, 5] = b := by
    refine WinRead.occurs_unique hA h'.conf (WinRead.occurs_congr
      (WinRead.pickStatement _ _ _ _ _ _ c [3, 4, 5] hc (by decide)
        (by simp [hl])) fun i hi ↦ ?_) ((WinRead.pick_length _ _).trans h'.len.symm)
    replace hi : i < 3 := hi.trans_eq (WinRead.pick_length _ _)
    interval_cases i <;> rfl
  have ht : pairTypes a b = c.types := by
    rw [← ea, ← eb]
    exact halves (0, 0) hl
  have hA6 : ∀ x ∈ c.ordA, x < 6 := fun x hx ↦ by
    have := (WinExt.mem_ord hc.onA).mp hx
    rwa [WinRead.codes_length, hl] at this
  have hB6 : ∀ x ∈ c.ordB, x < 6 := fun x hx ↦ by
    have := (WinExt.mem_ord hc.onB).mp hx
    rwa [WinRead.codes_length, hl] at this
  refine ⟨c.ordA, ?_, c.ordB, ?_, ?_⟩
  · exact mem_pairOrders (r := 0) hA.reads.1 hl hc.onA ht (by rw [← ea]; exact pick_left _)
      (by rw [← eb]; exact pick_right hA6) ⟨h.mateA, h'.mateA⟩
  · exact mem_pairOrders (r := 1) (h := rowB π f rowB9b) hA.reads.2 hl hc.onB ht
      (by rw [← ea]; exact pick_left _) (by rw [← eb]; exact pick_right hB6) ⟨h.mateB, h'.mateB⟩
  · rw [ht]
    exact hc

/-! ### Occupied gaps -/

/-- An occupied gap of one row contains the slot after its first anchor. -/
theorem occupied_row {h : Fin 9 → Fin n} (H : StrictMono fun j ↦ off (h 0) (h j)) {j : Fin 9}
    (hj : off (h j) (h (j + 1)) ≠ 1) : ∃ x, x ∉ Set.range h ∧ InGapA h j x := by
  have h1 := lt_stop H j
  have h2 := off_next (by decide) H j
  have h3 := Cuts.off_lt (h j) (h (j + 1))
  have h4 := Cuts.off_rotate (h j) (h j)
  rw [Cuts.off_self] at h4
  have h5 : off (h j) (finRotate n (h j)) = 1 := by
    split_ifs at h4 <;> omega
  have h6 : InGapA h j (finRotate n (h j)) := ⟨by omega, by omega⟩
  exact ⟨_, Circuit.not_range (by decide) H h6, h6⟩

theorem rowB9b_surj : ∀ k : Fin 9, ∃ j, rowB9b j = k := by decide

/-- An occupied gap contains the slot of an outside label. -/
theorem occupiedStatement : OccupiedStatement := by
  intro n π f hA j
  refine ⟨fun h ↦ occupied_row hA.reads.1 h, fun h ↦ ?_⟩
  obtain ⟨x, h1, h2⟩ := occupied_row (h := rowB π f rowB9b) hA.reads.2 h
  refine ⟨π.symm x, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    obtain ⟨i, rfl⟩ := rowB9b_surj k
    exact h1 ⟨i, by rw [rowB, hk, Equiv.apply_symm_apply]⟩
  · have h3 : InGapA (rowB π f rowB9b) j (π (π.symm x)) := by rwa [Equiv.apply_symm_apply]
    exact h3

end RecTriple
end PfaffianPermutation
end GraphPuzzles
