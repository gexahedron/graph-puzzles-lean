module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# Lemma 11.4, Case 2, Steps 1, 2 and 3

* `s11StepOneStatement`: two different maximal sets have at most one label in common.
* `s11StepTwoStatement`: every `A`-edge lies in exactly one maximal set.
* `s11StepThreeStatement`: a maximal set that contains `r` with `R_r = 1` contains the shores of
  the tests at `r` and all neighbours of `r`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Stp

open Strip

variable {ι : Type} [DecidableEq ι]

/-! ## Bits -/

/-- Bits for a set are bits for every subset. -/
theorem bitsFor_mono {T : Strip ι} {X Y : Finset ι} {κ : ι → Bool} (h : T.S11BitsFor Y κ)
    (hXY : X ⊆ Y) : T.S11BitsFor X κ :=
  fun e he hin ↦ h e he ⟨hXY hin.1, hXY hin.2⟩

/-- The complementary bits are bits as well. -/
theorem bitsFor_not {T : Strip ι} {X : Finset ι} {κ : ι → Bool} (h : T.S11BitsFor X κ) :
    T.S11BitsFor X fun i ↦ !κ i := by
  intro e he hin
  rw [h e he hin]
  simp

/-- Bits depend only on the values on the set. -/
theorem bitsFor_congr {T : Strip ι} {X : Finset ι} {κ κ' : ι → Bool} (h : T.S11BitsFor X κ)
    (heq : ∀ i ∈ X, κ' i = κ i) : T.S11BitsFor X κ' := by
  intro e he hin
  rw [h e he hin, heq _ hin.1, heq _ hin.2]

/-- Two sets without edges between their differences, with bits that agree on the intersection:
the union has bits. -/
theorem balanced_union {T : Strip ι} {M N : Finset ι} {κ κ' : ι → Bool}
    (hM : T.S11BitsFor M κ) (hN : T.S11BitsFor N κ') (heq : ∀ i ∈ M ∩ N, κ i = κ' i)
    (h0 : T.S11between (M \ N) (N \ M) = 0) : T.S11Balanced (M ∪ N) := by
  refine ⟨fun i ↦ if i ∈ M then κ i else κ' i, ?_⟩
  have hM' : T.S11BitsFor M fun i ↦ if i ∈ M then κ i else κ' i :=
    bitsFor_congr hM fun i hi ↦ by simp only [hi, ↓reduceIte]
  have hN' : T.S11BitsFor N fun i ↦ if i ∈ M then κ i else κ' i := by
    refine bitsFor_congr hN fun i hi ↦ ?_
    by_cases hiM : i ∈ M
    · simp only [hiM, ↓reduceIte]
      exact heq i (Finset.mem_inter.2 ⟨hiM, hi⟩)
    · simp only [hiM, ↓reduceIte]
  intro e he hin
  have hno : ¬ ((e.2 ∈ M \ N ∧ T.S11nxt e.1 e.2 ∈ N \ M) ∨
      (e.2 ∈ N \ M ∧ T.S11nxt e.1 e.2 ∈ M \ N)) := by
    have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0)
    exact this he
  have h1 := Finset.mem_union.1 hin.1
  have h2 := Finset.mem_union.1 hin.2
  have hor : T.S11In M e ∨ T.S11In N e := by
    simp only [Finset.mem_sdiff] at hno
    unfold Strip.S11In
    tauto
  rcases hor with h | h
  · exact hM' e he h
  · exact hN' e he h

/-! ## Step 1 -/

/-- **Lemma 11.4, Step 1.** -/
theorem s11StepOneStatement (hU : S11UncrossStatement) : S11StepOneStatement := by
  intro ι _ T M N hG hC hM hN hne
  by_contra hlt
  have h2 : 2 ≤ (M ∩ N).card := by omega
  obtain ⟨⟨hMl, hM2, hMn, hM6⟩, ⟨κ, hκ⟩, hMmax⟩ := hM
  obtain ⟨⟨hNl, hN2, hNn, hN6⟩, ⟨κ', hκ'⟩, hNmax⟩ := hN
  have hc := hC M N ⟨⟨hMl, hM2, hMn, hM6⟩, ⟨κ, hκ⟩, hMmax⟩
    ⟨⟨hNl, hN2, hNn, hN6⟩, ⟨κ', hκ'⟩, hNmax⟩ hne
  have hlab : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
  have hUl : M ∪ N ⊆ T.labels := Finset.union_subset hMl hNl
  have hUc := Finset.card_sdiff_add_card_eq_card hUl
  have hIM := Finset.card_le_card (Finset.inter_subset_left (s₁ := M) (s₂ := N))
  have hMU := Finset.card_le_card (Finset.subset_union_left (s₁ := M) (s₂ := N))
  have hbI := hG.S1b (M ∩ N) (Finset.inter_subset_left.trans hMl) h2 (by omega)
  have hbU := hG.S1b (M ∪ N) hUl (by omega) (by omega)
  have hu := hU ι T M N
  have hI : T.S11Tight (M ∩ N) :=
    ⟨Finset.inter_subset_left.trans hMl, h2, by omega, by omega⟩
  have hUt : T.S11Tight (M ∪ N) := ⟨hUl, by omega, by omega, by omega⟩
  have h0 : T.S11between (M \ N) (N \ M) = 0 := by omega
  have hbal : T.S11Balanced (M ∪ N) := by
    rcases hG.S3 (M ∩ N) hI.1 (hG.S2conn _ hI) κ κ' (bitsFor_mono hκ Finset.inter_subset_left)
      (bitsFor_mono hκ' Finset.inter_subset_right) with h | h
    · exact balanced_union hκ hκ' h h0
    · refine balanced_union hκ (bitsFor_not hκ') (fun i hi ↦ ?_) h0
      have := h i hi
      revert this
      cases κ i <;> cases κ' i <;> simp
  have e1 := hMmax _ hUt hbal Finset.subset_union_left
  have e2 := hNmax _ hUt hbal Finset.subset_union_right
  exact hne (e1.symm.trans e2)

/-- Two maximal sets with two common labels are equal (Step 1 in the form that is used). -/
theorem eq_of_two (hU : S11UncrossStatement) {T : Strip ι} {M N : Finset ι} (hG : T.S11Geo)
    (hC : T.S11Case2) (hM : T.S11Max M) (hN : T.S11Max N) {x y : ι} (hxy : x ≠ y) (hxM : x ∈ M)
    (hyM : y ∈ M) (hxN : x ∈ N) (hyN : y ∈ N) : M = N := by
  by_contra hne
  have h := s11StepOneStatement hU ι T M N hG hC hM hN hne
  exact hxy (Finset.card_le_one.1 h x (Finset.mem_inter.2 ⟨hxM, hxN⟩) y
    (Finset.mem_inter.2 ⟨hyM, hyN⟩))

/-! ## Step 2 -/

/-- **Lemma 11.4, Step 2.** -/
theorem s11StepTwoStatement (hU : S11UncrossStatement) (hX : S11MaxStatement)
    (hNb : S11NeighbourStatement) : S11StepTwoStatement := by
  intro ι _ T x hB hC hx
  obtain ⟨X, hS⟩ := hB.shoreE x hx
  obtain ⟨M, hM, hXM⟩ := hX ι T X hS.tight hS.balanced
  have hne : T.S11nxt false x ≠ x :=
    ((hNb ι T hB.five hB.simple x hx).1 false).2.2.2.2.1
  exact ⟨M, hM, hXM hS.mem, hXM hS.mem_nxt, hS.three.trans (Finset.card_le_card hXM),
    fun N hN hxN hyN ↦ eq_of_two hU hB.toS11Geo hC hN hM hne.symm hxN hyN (hXM hS.mem)
      (hXM hS.mem_nxt)⟩

/-! ## Step 3 -/

/-- The next label in the reversed row is the previous label. -/
theorem cycNext_reverse {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycNext l.reverse i = cycPrev l i := by
  have hk := List.idxOf_lt_length_iff.2 hi
  have hidx : l.reverse.idxOf i = l.length - 1 - l.idxOf i := by
    have hlt : l.length - 1 - l.idxOf i < l.reverse.length := by simp; omega
    have hget : l.reverse[l.length - 1 - l.idxOf i] = i := by
      rw [List.getElem_reverse]
      have : l.length - 1 - (l.length - 1 - l.idxOf i) = l.idxOf i := by omega
      simp only [this, List.getElem_idxOf]
    have := (List.nodup_reverse.2 hl).idxOf_getElem _ hlt
    rwa [hget] at this
  unfold cycNext cycPrev
  rw [hidx, List.length_reverse, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  congr 1
  rw [List.getElem?_reverse (Nat.mod_lt _ (by omega))]
  congr 1
  rcases Nat.eq_zero_or_pos (l.idxOf i) with h | h
  · rw [h, show l.length - 1 - 0 + 1 = l.length by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega : 0 + l.length - 1 < l.length)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : l.length - 1 - l.idxOf i + 1 < l.length),
      show l.idxOf i + l.length - 1 = l.idxOf i - 1 + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : l.idxOf i - 1 < l.length)]
    omega

/-- Every neighbour of `r` lies in every shore of one of the two tests at `r`. -/
theorem exists_dir (hNb : S11NeighbourStatement) {T : Strip ι} (h5 : 5 ≤ T.len)
    (hs : T.NoCommonAdj) {r u : ι} (hr : r ∈ T.α) (hu : T.S11HAdj r u) :
    ∃ d, ∀ X, T.S11ShoreR d r X → u ∈ X := by
  have hn := (hNb ι T h5 hs r hr).1
  rcases hu with hu | hu
  · rcases ((hn false).2.2.2.2.2.2.2 u).1 hu with rfl | rfl
    · exact ⟨true, fun X hX ↦ hX.mem_dir⟩
    · refine ⟨false, fun X hX ↦ ?_⟩
      have := hX.mem_dir
      rwa [show dirRow false T.α = T.α.reverse from rfl, cycNext_reverse T.nodup hr] at this
  · rcases ((hn true).2.2.2.2.2.2.2 u).1 hu with rfl | rfl
    · exact ⟨true, fun X hX ↦ hX.mem_nxt⟩
    · exact ⟨true, fun X hX ↦ hX.mem_prv⟩

/-- **Lemma 11.4, Step 3.** -/
theorem s11StepThreeStatement (hU : S11UncrossStatement) (hX : S11MaxStatement)
    (hNb : S11NeighbourStatement) : S11StepThreeStatement := by
  intro ι _ T r M hB hC hM hrM hbit
  have hr : r ∈ T.α := List.mem_toFinset.1 (hM.1.1 hrM)
  have hn := (hNb ι T hB.five hB.simple r hr).1
  -- a shore that has a second label in common with `M` is contained in `M`
  have key : ∀ d X u, T.S11ShoreR d r X → u ≠ r → u ∈ X → u ∈ M → X ⊆ M := by
    intro d X u hS hur huX huM
    obtain ⟨N, hN, hXN⟩ := hX ι T X hS.tight hS.balanced
    rw [eq_of_two hU hB.toS11Geo hC hM hN hur.symm hrM huM (hXN hS.mem) (hXN huX)]
    exact hXN
  -- `M` contains a neighbour of `r`
  obtain ⟨u, huM, hu⟩ : ∃ u ∈ M, T.S11HAdj r u := by
    by_contra hno
    have h1 := hB.S2conn M hM.1 {r} (Finset.singleton_subset_iff.2 hrM)
      (Finset.singleton_nonempty r) fun i hi j hj hij ↦
        absurd ⟨j, hj, Finset.mem_singleton.1 hi ▸ hij⟩ hno
    have h2 := hM.1.2.1
    rw [← h1, Finset.card_singleton] at h2
    omega
  have hur : u ≠ r := by
    rintro rfl
    rcases hu with h | h
    · exact h.2.2.1 rfl
    · exact h.2.2.1 rfl
  obtain ⟨d₀, hd₀⟩ := exists_dir hNb hB.five hB.simple hr hu
  obtain ⟨X₀, hX₀⟩ := hB.shoreR d₀ r hr hbit
  have hsub₀ := key d₀ X₀ u hX₀ hur (hd₀ X₀ hX₀) huM
  have hall : ∀ d X, T.S11ShoreR d r X → X ⊆ M := fun d X hS ↦
    key d X (T.S11nxt true r) hS (hn true).2.2.2.2.1 hS.mem_nxt (hsub₀ hX₀.mem_nxt)
  refine ⟨hall, fun j hj ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_dir hNb hB.five hB.simple hr hj
  obtain ⟨X, hS⟩ := hB.shoreR d r hr hbit
  exact hall d X hS (hd X hS)

end S11Stp
end SignedPermutationSnarks
end GraphPuzzles
