module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Lemma 10.5 for displays without nontrivial common intervals

Boundaries of sets of labels, tight sets, uniqueness of bits.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Set

variable {ι : Type} [DecidableEq ι]

/-! ## The next and the previous label -/

theorem idxOf_next {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.idxOf (cycNext l i) = (l.idxOf i + 1) % l.length := by
  have h0 : 0 < l.length := List.length_pos_of_mem hi
  have h : (l.idxOf i + 1) % l.length < l.length := Nat.mod_lt _ h0
  rw [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some,
    hl.idxOf_getElem _ h]

theorem idxOf_prev {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.idxOf (cycPrev l i) = (l.idxOf i + l.length - 1) % l.length := by
  have h0 : 0 < l.length := List.length_pos_of_mem hi
  have h : (l.idxOf i + l.length - 1) % l.length < l.length := Nat.mod_lt _ h0
  rw [cycPrev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some,
    hl.idxOf_getElem _ h]

theorem next_ne {l : List ι} (hl : l.Nodup) (h3 : 3 ≤ l.length) {i : ι} (hi : i ∈ l) :
    cycNext l i ≠ i ∧ cycPrev l i ≠ i ∧ cycNext l i ≠ cycPrev l i := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  have hn := idxOf_next hl hi
  have hp := idxOf_prev hl hi
  have en : (l.idxOf i + 1) % l.length = if l.idxOf i + 1 = l.length then 0 else l.idxOf i + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have ep : (l.idxOf i + l.length - 1) % l.length =
      if l.idxOf i = 0 then l.length - 1 else l.idxOf i - 1 := by
    split_ifs with h
    · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show l.idxOf i + l.length - 1 = l.idxOf i - 1 + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [en] at hn
  rw [ep] at hp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hn; split_ifs at hn <;> omega
  · rw [h] at hp; split_ifs at hp <;> omega
  · rw [h] at hn; split_ifs at hn hp <;> omega

/-! ## The boundary along one rim -/

/-- The number of edges of the circuit `l` with exactly one end in `X`. -/
def rimBd (l : List ι) (X : Finset ι) : ℕ :=
  (l.toFinset.filter fun i ↦ ¬ (i ∈ X ↔ cycNext l i ∈ X)).card

theorem rimBd_union {l : List ι} {X Y : Finset ι} (hd : Disjoint X Y)
    (h : ∀ i ∈ l, ¬ (i ∈ X ∧ cycNext l i ∈ Y) ∧ ¬ (i ∈ Y ∧ cycNext l i ∈ X)) :
    rimBd l (X ∪ Y) = rimBd l X + rimBd l Y := by
  unfold rimBd
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    have h1 := h i
    have h2 : i ∈ X → i ∉ Y := fun a b ↦ Finset.disjoint_left.mp hd a b
    have h3 : cycNext l i ∈ X → cycNext l i ∉ Y := fun a b ↦ Finset.disjoint_left.mp hd a b
    simp only [Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
    tauto
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, List.mem_toFinset] at hi hi'
    have h1 := h i hi.1
    have h2 : i ∈ X → i ∉ Y := fun a b ↦ Finset.disjoint_left.mp hd a b
    have h3 : cycNext l i ∈ X → cycNext l i ∉ Y := fun a b ↦ Finset.disjoint_left.mp hd a b
    tauto

/-- The number of neighbours of `i` in `X` along the circuit `l`. -/
def rimDeg (l : List ι) (X : Finset ι) (i : ι) : ℕ :=
  (({cycNext l i, cycPrev l i} : Finset ι).filter (· ∈ X)).card

theorem rimBd_erase (hRev : S10RevStatement) {l : List ι} (hl : l.Nodup) (h3 : 3 ≤ l.length)
    {X : Finset ι} {i : ι} (hi : i ∈ l) (hX : i ∈ X) :
    rimBd l (X.erase i) + 2 = rimBd l X + 2 * rimDeg l X i := by
  obtain ⟨hr, -⟩ := hRev ι l hl
  obtain ⟨-, -, hnl, hpl, hpn, hnp⟩ := hr i hi
  obtain ⟨n1, n2, n3⟩ := next_ne hl h3 hi
  have key : ∀ Y : Finset ι, rimBd l Y =
      ((l.toFinset \ {i, cycPrev l i}).filter fun j ↦ ¬ (j ∈ Y ↔ cycNext l j ∈ Y)).card +
        ((if (i ∈ Y ↔ cycNext l i ∈ Y) then 0 else 1) +
          if (cycPrev l i ∈ Y ↔ i ∈ Y) then 0 else 1) := by
    intro Y
    have hs : l.toFinset = (l.toFinset \ {i, cycPrev l i}) ∪ {i, cycPrev l i} := by
      rw [Finset.sdiff_union_of_subset]
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simpa
    unfold rimBd
    conv_lhs => rw [hs]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
    congr 1
    rw [Finset.card_filter, Finset.sum_pair n2.symm, hnp]
    simp only [ite_not]
  have hrest : ((l.toFinset \ {i, cycPrev l i}).filter fun j ↦
        ¬ (j ∈ X.erase i ↔ cycNext l j ∈ X.erase i)) =
      (l.toFinset \ {i, cycPrev l i}).filter fun j ↦ ¬ (j ∈ X ↔ cycNext l j ∈ X) := by
    refine Finset.filter_congr fun j hj ↦ ?_
    simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hj
    have hj' : cycNext l j ≠ i := by
      intro h
      apply hj.2.2
      rw [← h]
      exact (hr j hj.1).2.2.2.2.1.symm
    simp only [Finset.mem_erase, ne_eq, hj.2.1, hj', not_false_eq_true, true_and]
  have hdeg : rimDeg l X i = (if cycNext l i ∈ X then 1 else 0) +
      if cycPrev l i ∈ X then 1 else 0 := by
    rw [rimDeg, Finset.card_filter, Finset.sum_pair n3]
  rw [key X, key (X.erase i), hrest, hdeg]
  simp only [Finset.mem_erase, ne_eq, n1, n2, not_false_eq_true, true_and, not_true_eq_false,
    false_and, hX, true_iff, iff_true, false_iff, iff_false]
  split_ifs <;> omega

/-! ## Strips -/

variable {T : Strip ι}

theorem toFinset_β : T.β.toFinset = T.labels :=
  (List.toFinset_eq_of_perm _ _ T.perm).symm

theorem nodup_β : T.β.Nodup := T.perm.nodup_iff.mp T.nodup

theorem length_β : T.β.length = T.len := T.perm.length_eq.symm

theorem card_labels : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup

theorem bd_eq (X : Finset ι) : T.S10bd X = rimBd T.α X + rimBd T.β X := by
  unfold Strip.S10bd rimBd
  rw [toFinset_β]
  rfl

/-- Two disjoint sets without an edge of `H` between them. -/
theorem bd_union (hRev : S10RevStatement) (h3 : 3 ≤ T.len) {X Y : Finset ι} (hd : Disjoint X Y)
    (h : ∀ i ∈ X, ∀ j ∈ Y, ¬ (T.AAdj i j ∨ T.BAdj i j)) :
    T.S10bd (X ∪ Y) = T.S10bd X + T.S10bd Y := by
  have aux : ∀ l : List ι, l.Nodup → 3 ≤ l.length →
      (∀ i ∈ X, ∀ j ∈ Y, ¬ Strip.CycAdj l i j) →
      rimBd l (X ∪ Y) = rimBd l X + rimBd l Y := by
    intro l hl h3 h
    refine rimBd_union hd fun i hi ↦ ?_
    have hadj : Strip.CycAdj l i (cycNext l i) :=
      ((hRev ι l hl).2.2.2 _ _).mpr ⟨hi, (next_ne hl h3 hi).1.symm, Or.inl rfl⟩
    exact ⟨fun a ↦ h _ a.1 _ a.2 hadj, fun a ↦ h _ a.2 _ a.1 hadj.symm⟩
  have hA := aux T.α T.nodup h3 fun i hi j hj a ↦ h i hi j hj (Or.inl a)
  have hB := aux T.β nodup_β (by rw [length_β]; exact h3) fun i hi j hj a ↦ h i hi j hj (Or.inr a)
  rw [bd_eq, bd_eq, bd_eq, hA, hB]
  omega

theorem rimDeg_add_le (hRev : S10RevStatement) (h3 : 3 ≤ T.len) (hc : T.NoCommonAdj)
    (X : Finset ι) {i : ι} (hi : i ∈ T.α) :
    rimDeg T.α X i + rimDeg T.β X i ≤ T.S10deg X i := by
  classical
  have aux : ∀ l : List ι, l.Nodup → 3 ≤ l.length → i ∈ l →
      ∀ j ∈ ({cycNext l i, cycPrev l i} : Finset ι), Strip.CycAdj l i j := by
    intro l hl h3 hi j hj
    obtain ⟨n1, n2, -⟩ := next_ne hl h3 hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    refine ((hRev ι l hl).2.2.2 _ _).mpr ⟨hi, ?_, hj⟩
    rcases hj with rfl | rfl
    · exact n1.symm
    · exact n2.symm
  have hA := aux T.α T.nodup h3 hi
  have hB := aux T.β nodup_β (by rw [length_β]; exact h3) (T.perm.mem_iff.mp hi)
  unfold rimDeg Strip.S10deg
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun j hj ↦ ?_
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
    rw [Finset.mem_filter]
    rcases hj with hj | hj
    · exact ⟨hj.2, Or.inl (hA j hj.1)⟩
    · exact ⟨hj.2, Or.inr (hB j hj.1)⟩
  · rw [Finset.disjoint_left]
    intro j hj hj'
    exact hc i j ⟨hA j (Finset.mem_filter.mp hj).1, hB j (Finset.mem_filter.mp hj').1⟩

/-- Lemma 10.5 (a), with the numbers of runs. -/
theorem bd_ge (hBd : S10BdStatement) (hCross : S10CrossStatement) (hT : T.S10Simple)
    {X : Finset ι} (hX : X ⊆ T.labels) (hne : X.Nonempty) (hpr : X ≠ T.labels) :
    1 ≤ S10runs T.α X ∧ 1 ≤ S10runs T.β X ∧ 4 ≤ T.S10bd X ∧
      (2 ≤ X.card → X.card + 2 ≤ T.len → 6 ≤ T.S10bd X) := by
  obtain ⟨a1, a2, -⟩ := (hCross ι T.α X T.nodup hX).2.2 hne hpr
  obtain ⟨b1, b2, -⟩ := (hCross ι T.β X nodup_β (by rw [toFinset_β]; exact hX)).2.2 hne
    (by rw [toFinset_β]; exact hpr)
  have hb := (hBd ι T X hX).1
  refine ⟨a1, b1, by omega, fun h2 h2' ↦ ?_⟩
  by_contra hlt
  exact hT.noCI ⟨X, ⟨a2.mp (by omega), b2.mp (by omega)⟩, h2, h2'⟩

/-- Lemma 10.5 (c). -/
theorem bits_unique {X : Finset ι} {κ κ' : ι → Bool} (hc : T.S10Conn X) (h : T.S10IsBits X κ)
    (h' : T.S10IsBits X κ') : (∀ i ∈ X, κ' i = κ i) ∨ ∀ i ∈ X, κ' i = !κ i := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hL := hc (X.filter fun i ↦ (κ i != κ' i) = (κ a != κ' a)) (Finset.filter_subset _ _)
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩ (by
      intro i hi j hj hij
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hj, hi.2 ▸ ?_⟩
      have e := h i hi.1 j hj
      have e' := h' i hi.1 j hj
      rcases hij with hij | hij
      · rw [e.1 hij, e'.1 hij]
      · have := (e.2 hij).symm.trans (e'.2 hij)
        revert this
        cases κ i <;> cases κ j <;> cases κ' i <;> cases κ' j <;> simp)
  have hall : ∀ i ∈ X, (κ i != κ' i) = (κ a != κ' a) := fun i hi ↦ by
    rw [← hL] at hi
    exact (Finset.mem_filter.mp hi).2
  cases hv : (κ a != κ' a)
  · left
    intro i hi
    have := hall i hi
    rw [hv] at this
    revert this
    cases κ i <;> cases κ' i <;> simp
  · right
    intro i hi
    have := hall i hi
    rw [hv] at this
    revert this
    cases κ i <;> cases κ' i <;> simp

/-- **Lemma 10.5** for a display without nontrivial common intervals. -/
theorem s10TightStatement (hBd : S10BdStatement) (hCross : S10CrossStatement)
    (hRev : S10RevStatement) : S10TightStatement := by
  intro ι _ T hT
  have h5 := hT.five
  have hproper : ∀ X : Finset ι, X.card + 2 ≤ T.len → X ≠ T.labels := by
    rintro X h rfl
    rw [card_labels] at h
    omega
  refine ⟨fun X hX hne hpr ↦ (bd_ge hBd hCross hT hX hne hpr).2.2, fun X hX ↦ ?_,
    fun X κ κ' hc h h' ↦ bits_unique hc h h'⟩
  obtain ⟨hsub, h2, hco, hbd⟩ := hX
  have hne : X.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨?_, ?_, fun hc3 i hi ↦ ?_⟩
  · obtain ⟨a, b, -⟩ := bd_ge hBd hCross hT hsub hne (hproper X hco)
    have := (hBd ι T X hsub).1
    omega
  · intro L hL hLne hcl
    by_contra hLX
    have hne' : (X \ L).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact fun h ↦ hLX (Finset.Subset.antisymm hL h)
    have hu := bd_union (T := T) hRev (by omega) (X := L) (Y := X \ L) Finset.disjoint_sdiff
      (fun i hi j hj hij ↦ (Finset.mem_sdiff.mp hj).2 (hcl i hi j (Finset.mem_sdiff.mp hj).1 hij))
    rw [Finset.union_sdiff_of_subset hL, hbd] at hu
    have c1 := Finset.card_le_card hL
    have c2 := Finset.card_le_card (Finset.sdiff_subset : X \ L ⊆ X)
    have b1 := (bd_ge hBd hCross hT (hL.trans hsub) hLne (hproper _ (by omega))).2.2.1
    have b2 := (bd_ge hBd hCross hT (Finset.sdiff_subset.trans hsub) hne'
      (hproper _ (by omega))).2.2.1
    omega
  · have hiα : i ∈ T.α := List.mem_toFinset.mp (hsub hi)
    have hc := Finset.card_erase_of_mem hi
    have hb := (bd_ge hBd hCross hT ((Finset.erase_subset i X).trans hsub)
      (Finset.card_pos.mp (by omega)) (hproper _ (by omega))).2.2.2 (by omega) (by omega)
    have eA := rimBd_erase hRev T.nodup (show 3 ≤ T.α.length from le_trans (by omega) h5) hiα hi
    have eB := rimBd_erase hRev (nodup_β (T := T)) (by rw [length_β]; omega)
      (T.perm.mem_iff.mp hiα) hi
    have hle := rimDeg_add_le hRev (by omega) hT.noAdj X hiα
    rw [bd_eq] at hb hbd
    omega

end S10Set
end SignedPermutationSnarks
end GraphPuzzles
