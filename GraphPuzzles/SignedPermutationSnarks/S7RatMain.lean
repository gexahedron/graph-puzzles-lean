module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S7Statements

@[expose] public section

/-!
# The strip of a common interval is determined by the display

A cut form `U` of the display of `T` has the first row `B' ++ B` or its reverse, where
`T.α = B ++ B'`, and likewise in the second row, where the ratios of the labels of `B` change
their sign relative to those of `B'` (`Rel`). If `J` is a block of `T` and of `U` and does not
contain all labels, then `J` lies in `B` or in `B'` (`split_of_window`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Rat

open Strip

variable {ι : Type} [DecidableEq ι]

/-! ### Rows of cut forms -/

/-- `l'` arises from `l = B ++ B'` by moving `B` to the end, possibly followed by a reversal. -/
def Cut (l l' B B' : List ι) : Prop :=
  l = B ++ B' ∧ (l' = B' ++ B ∨ l' = (B' ++ B).reverse)

omit [DecidableEq ι] in
theorem Cut.mem {l l' B B' : List ι} (h : Cut l l' B B') {i : ι} :
    i ∈ l' ↔ i ∈ B ∨ i ∈ B' := by
  rcases h.2 with h | h <;> simp [h, or_comm]

omit [DecidableEq ι] in
theorem Cut.reverse {l l' B B' : List ι} (h : Cut l l' B B') : Cut l l'.reverse B B' := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, List.reverse_reverse])

/-- The relation of the second rows and the ratios of two cut forms. -/
def RelB (T U : Strip ι) : Prop :=
  ∃ (s : ℤˣ) (B B' : List ι), Cut T.β U.β B B' ∧ (∀ i ∈ B, U.ρ i = -(s * T.ρ i)) ∧
    ∀ i ∈ B', U.ρ i = s * T.ρ i

/-- The relation of two cut forms of one display. -/
def Rel (T U : Strip ι) : Prop := (∃ B B', Cut T.α U.α B B') ∧ RelB T U

omit [DecidableEq ι] in
theorem cut_refl (l : List ι) : Cut l l [] l := ⟨rfl, Or.inl (by simp)⟩

omit [DecidableEq ι] in
theorem cut_rotate {l l' B B' : List ι} (h : Cut l l' B B') :
    ∃ C C', Cut l (l'.rotate 1) C C' := by
  obtain ⟨h1, h2 | h2⟩ := h
  · rcases B' with _ | ⟨b, B'⟩
    · rcases B with _ | ⟨b, B⟩
      · exact ⟨[], [], by simpa [Cut] using h1, by simp [h2]⟩
      · exact ⟨[b], B, by simpa using h1, Or.inl (by simp [h2])⟩
    · exact ⟨B ++ [b], B', by simpa using h1, Or.inl (by simp [h2])⟩
  · rcases List.eq_nil_or_concat' B with rfl | ⟨B, b, rfl⟩
    · rcases List.eq_nil_or_concat' B' with rfl | ⟨B', b, rfl⟩
      · exact ⟨[], [], by simpa [Cut] using h1, by simp [h2]⟩
      · exact ⟨B', [b], by simpa using h1, Or.inr (by simp [h2])⟩
    · exact ⟨B, b :: B', by simpa using h1, Or.inr (by simp [h2])⟩

/-- One label moves from the front of `U.β` to its end and changes its ratio. -/
theorem relB_step {T U V : Strip ι} (hV : V.β = U.β.rotate 1)
    (h0 : ∀ i, U.β.head? = some i → V.ρ i = -U.ρ i)
    (h1 : ∀ i, U.β.head? ≠ some i → V.ρ i = U.ρ i) (h : RelB T U) : RelB T V := by
  obtain ⟨s, B, B', hc, hB, hB'⟩ := h
  have hnd := T.nodup_β
  -- we may assume that the part from which the label is taken is not empty
  obtain ⟨h1', h2 | h2⟩ := hc
  · obtain ⟨s, B, B', h1', h2, hB, hB', hne⟩ : ∃ (s : ℤˣ) (B B' : List ι), T.β = B ++ B' ∧
        U.β = B' ++ B ∧ (∀ i ∈ B, U.ρ i = -(s * T.ρ i)) ∧ (∀ i ∈ B', U.ρ i = s * T.ρ i) ∧
        (B' = [] → B = []) := by
      rcases B' with _ | ⟨b, B'⟩
      · exact ⟨-s, [], B, by simpa using h1', by simpa using h2, by simp,
          fun i hi ↦ by rw [hB i hi, neg_mul], fun h ↦ h ▸ rfl⟩
      · exact ⟨s, B, b :: B', h1', h2, hB, hB', by simp⟩
    rcases B' with _ | ⟨b, B'⟩
    · obtain rfl := hne rfl
      exact ⟨s, [], [], ⟨h1', Or.inl (by simp [hV, h2])⟩, by simp, by simp⟩
    · have hd : U.β.head? = some b := by simp [h2]
      rw [h1'] at hnd
      have hb : b ∉ B ∧ b ∉ B' := by
        simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
        exact ⟨fun hh ↦ hnd.2.2 b hh b (Or.inl rfl) rfl, hnd.2.1.1⟩
      refine ⟨s, B ++ [b], B', ⟨by simpa using h1', Or.inl (by simp [hV, h2])⟩, ?_, ?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · rw [h1 i (by rw [hd]; rintro ⟨⟩; exact hb.1 hi), hB i hi]
        · obtain rfl := List.mem_singleton.mp hi
          rw [h0 i hd, hB' i (by simp)]
      · intro i hi
        rw [h1 i (by rw [hd]; rintro ⟨⟩; exact hb.2 hi), hB' i (by simp [hi])]
  · obtain ⟨s, B, B', h1', h2, hB, hB', hne⟩ : ∃ (s : ℤˣ) (B B' : List ι), T.β = B ++ B' ∧
        U.β = (B' ++ B).reverse ∧ (∀ i ∈ B, U.ρ i = -(s * T.ρ i)) ∧
        (∀ i ∈ B', U.ρ i = s * T.ρ i) ∧ (B = [] → B' = []) := by
      rcases B with _ | ⟨b, B⟩
      · exact ⟨-s, B', [], by simpa using h1', by simpa using h2,
          fun i hi ↦ by rw [hB' i hi, neg_mul, neg_neg], by simp, fun h ↦ h ▸ rfl⟩
      · exact ⟨s, b :: B, B', h1', h2, hB, hB', by simp⟩
    rcases List.eq_nil_or_concat' B with rfl | ⟨B, b, rfl⟩
    · obtain rfl := hne rfl
      exact ⟨s, [], [], ⟨h1', Or.inl (by simp [hV, h2])⟩, by simp, by simp⟩
    · have hd : U.β.head? = some b := by simp [h2]
      rw [h1'] at hnd
      have hb : b ∉ B ∧ b ∉ B' := by
        rw [List.append_assoc, List.singleton_append] at hnd
        simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
        exact ⟨fun hh ↦ hnd.2.2 b hh b (Or.inl rfl) rfl, hnd.2.1.1⟩
      refine ⟨s, B, b :: B', ⟨by simpa using h1', Or.inr (by simp [hV, h2])⟩, ?_, ?_⟩
      · intro i hi
        rw [h1 i (by rw [hd]; rintro ⟨⟩; exact hb.1 hi), hB i (by simp [hi])]
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · rw [h0 i hd, hB i (by simp), neg_neg]
        · rw [h1 i (by rw [hd]; rintro ⟨⟩; exact hb.2 hi), hB' i hi]

/-- Two cut forms of one display are related as described in the header. -/
theorem rel_of_sameDisplay {T U : Strip ι} (h : T.SameDisplay U) : Rel T U := by
  induction h with
  | refl => exact ⟨⟨_, _, cut_refl _⟩, 1, [], T.β, cut_refl _, by simp, by simp⟩
  | rotA _ ih =>
    obtain ⟨⟨B, B', hc⟩, hb⟩ := ih
    refine ⟨cut_rotate hc, ?_⟩
    simpa only [RelB, rotA_β, rotA_one_ρ] using hb
  | @rotB U _ ih =>
    refine ⟨ih.1, relB_step (U := U) rfl (fun i hi ↦ ?_) (fun i hi ↦ ?_) ih.2⟩
    · simp [rotB_ρ, hi]
    · simp [rotB_ρ, hi]
  | revA _ ih =>
    obtain ⟨⟨B, B', hc⟩, hb⟩ := ih
    exact ⟨⟨B, B', hc.reverse⟩, hb⟩
  | revB _ ih =>
    obtain ⟨ha, s, B, B', hc, hb⟩ := ih
    exact ⟨ha, s, B, B', hc.reverse, hb⟩
  | negRho _ ih =>
    obtain ⟨ha, s, B, B', hc, hB, hB'⟩ := ih
    refine ⟨ha, -s, B, B', hc, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [negRho_ρ, hB i hi, neg_mul]
    · rw [negRho_ρ, hB' i hi, neg_mul]
  | @agree U U' _ hag ih =>
    obtain ⟨ha, s, B, B', hc, hB, hB'⟩ := ih
    obtain ⟨h1, h2, h3⟩ := hag
    refine ⟨by rwa [h1], s, B, B', by rwa [h2], fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [h3 i (U.mem_β_iff.mp (hc.mem.mpr (Or.inl hi))), hB i hi]
    · rw [h3 i (U.mem_β_iff.mp (hc.mem.mpr (Or.inr hi))), hB' i hi]

/-! ### Blocks lie on one side of the cut -/

/-- The elements of `J` are the entries of `l` at `|J|` consecutive places. -/
def Window (l : List ι) (J : Finset ι) : Prop :=
  ∃ q, ∀ i, i ∈ J ↔ i ∈ l ∧ q ≤ l.idxOf i ∧ l.idxOf i < q + J.card

theorem window_α {T : Strip ι} {J : Finset ι} (h : T.IsBlock J) : Window T.α J := by
  obtain ⟨p, q, h⟩ := h
  exact ⟨p, fun i ↦ h.mem_iff_A⟩

theorem window_β {T : Strip ι} {J : Finset ι} (h : T.IsBlock J) : Window T.β J := by
  obtain ⟨p, q, h⟩ := h
  exact ⟨q, fun i ↦ by rw [T.mem_β_iff]; exact h.mem_iff_B⟩

theorem split_of_window {B B' : List ι} {J : Finset ι} (hnd : (B ++ B').Nodup)
    (h : Window (B ++ B') J) (h' : Window (B' ++ B) J) (hlt : J.card < (B ++ B').length) :
    (∀ i ∈ J, i ∉ B) ∨ (∀ i ∈ J, i ∉ B') := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i, hiJ, hiB⟩, j, hjJ, hjB⟩ := hcon
  have hnd' : (B' ++ B).Nodup := List.nodup_append_comm.mp hnd
  have hi : (B ++ B').idxOf i < B.length := by
    rw [List.idxOf_append_of_mem hiB]; exact List.idxOf_lt_length_iff.mpr hiB
  have hjn : j ∉ B := fun hh ↦ (List.nodup_append.mp hnd).2.2 j hh j hjB rfl
  have hj : B.length ≤ (B ++ B').idxOf j := by
    rw [List.idxOf_append_of_notMem hjn]; omega
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  have hi1 := (hq i).mp hiJ
  have hj1 := (hq j).mp hjJ
  obtain ⟨B0, x, rfl⟩ : ∃ B0 x, B = B0 ++ [x] := by
    rcases List.eq_nil_or_concat' B with rfl | h
    · simp at hiB
    · exact h
  obtain ⟨y, B1, rfl⟩ : ∃ y B1, B' = y :: B1 := by
    rcases B' with _ | ⟨y, B1⟩
    · simp at hjB
    · exact ⟨y, B1, rfl⟩
  have x1 : (B0 ++ [x] ++ y :: B1).idxOf x = B0.length :=
    idxOf_eq_of_getElem? hnd (by simp)
  have y1 : (B0 ++ [x] ++ y :: B1).idxOf y = B0.length + 1 :=
    idxOf_eq_of_getElem? hnd (by simp)
  have x2 : (y :: B1 ++ (B0 ++ [x])).idxOf x = (y :: B1).length + B0.length :=
    idxOf_eq_of_getElem? hnd' (by
      rw [List.getElem?_append_right (by omega)]; simp)
  have y2 : (y :: B1 ++ (B0 ++ [x])).idxOf y = 0 :=
    idxOf_eq_of_getElem? hnd' (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil] at hi hj hlt x2
  have hxJ : x ∈ J := (hq x).mpr ⟨by simp, by omega, by omega⟩
  have hyJ : y ∈ J := (hq y).mpr ⟨by simp, by omega, by omega⟩
  have hx := (hq' x).mp hxJ
  have hy := (hq' y).mp hyJ
  omega

/-- If `J` misses one side of the cut, moving the cut does not change the induced order. -/
theorem filter_of_split {l l' B B' : List ι} {J : Finset ι} (hc : Cut l l' B B')
    (h : (∀ i ∈ J, i ∉ B) ∨ (∀ i ∈ J, i ∉ B')) :
    l'.filter (· ∈ J) = l.filter (· ∈ J) ∨ l'.filter (· ∈ J) = (l.filter (· ∈ J)).reverse := by
  have key : (B' ++ B).filter (· ∈ J) = l.filter (· ∈ J) := by
    rw [hc.1, List.filter_append, List.filter_append]
    rcases h with h | h
    · have : B.filter (· ∈ J) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun i hi hJ ↦ h i hJ hi
      simp [this]
    · have : B'.filter (· ∈ J) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun i hi hJ ↦ h i hJ hi
      simp [this]
  rcases hc.2 with h2 | h2
  · exact Or.inl (by rw [h2, key])
  · exact Or.inr (by rw [h2, List.filter_reverse, key])

theorem Cut.split_α {T U : Strip ι} {B B' : List ι} {J : Finset ι} (hc : Cut T.α U.α B B')
    (hT : T.IsBlock J) (hU : U.IsBlock J) (hlt : J.card < T.len) :
    (∀ i ∈ J, i ∉ B) ∨ (∀ i ∈ J, i ∉ B') := by
  have hnd := T.nodup_α
  have hw := window_α hT
  have hw' : Window (B' ++ B) J := by
    rcases hc.2 with h2 | h2
    · rw [← h2]; exact window_α hU
    · have := window_α ((isBlock_revA_iff _).mpr hU)
      rwa [revA_α, h2, List.reverse_reverse] at this
  rw [← T.length_α] at hlt
  rw [hc.1] at hnd hw hlt
  exact split_of_window hnd hw hw' hlt

theorem Cut.split_β {T U : Strip ι} {B B' : List ι} {J : Finset ι} (hc : Cut T.β U.β B B')
    (hT : T.IsBlock J) (hU : U.IsBlock J) (hlt : J.card < T.len) :
    (∀ i ∈ J, i ∉ B) ∨ (∀ i ∈ J, i ∉ B') :=
  Cut.split_α (T := T.swap) (U := U.swap) hc (isBlock_swap_iff.mpr hT) (isBlock_swap_iff.mpr hU)
    (by simpa using hlt)

/-! ### Primitive and constant strips -/

theorem isPrimitive_congr {V W : Strip ι} (hα : V.α = W.α) (hβ : V.β = W.β) :
    V.IsPrimitive ↔ W.IsPrimitive := by
  simp only [Strip.IsPrimitive, Strip.IsBlock, Strip.IsBlockAt, Strip.segA, Strip.segB,
    Strip.len, hα, hβ]

theorem isPrimitive_congr_reverse {V W : Strip ι} (hα : V.α = W.α ∨ V.α = W.α.reverse)
    (hβ : V.β = W.β ∨ V.β = W.β.reverse) : V.IsPrimitive ↔ W.IsPrimitive := by
  rcases hα with hα | hα <;> rcases hβ with hβ | hβ
  · exact isPrimitive_congr hα hβ
  · exact (isPrimitive_congr (W := W.revB) hα hβ).trans (isPrimitive_revB_iff _)
  · exact (isPrimitive_congr (W := W.revA) hα hβ).trans (isPrimitive_revA_iff _)
  · exact (isPrimitive_congr (W := W.revA.revB) hα hβ).trans
      ((isPrimitive_revB_iff _).trans (isPrimitive_revA_iff _))

theorem isConstant_of_ratio {T U : Strip ι} {J : Finset ι} (hs : T.labels = U.labels) {s : ℤˣ}
    (h : ∀ i ∈ J, U.ρ i = s * T.ρ i) (hc : (T.restrict J).IsConstant) :
    (U.restrict J).IsConstant := by
  obtain ⟨τ, hτ⟩ := hc
  refine ⟨s * τ, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (mem_restrict_α _).mp hi
  rw [← mem_labels, ← hs, mem_labels] at h1
  have := hτ i ((mem_restrict_α _).mpr ⟨h1, h2⟩)
  rw [restrict_ρ] at this ⊢
  rw [h i h2, this]

theorem Rel.labels_eq {T U : Strip ι} (h : Rel T U) : T.labels = U.labels := by
  obtain ⟨⟨B, B', hc⟩, -⟩ := h
  ext i
  rw [mem_labels, mem_labels, hc.mem, hc.1, List.mem_append]

/-! ### The statements -/

/-- The strip of a common interval is determined up to reversals and a common sign. -/
theorem s7RatioStatement : S7RatioStatement := by
  intro ι _ T U J hTU hT hU hlt
  have hrel := rel_of_sameDisplay hTU
  have hlab := hrel.labels_eq
  obtain ⟨⟨A, A', hcA⟩, s, B, B', hcB, hB, hB'⟩ := hrel
  have hsB := hcB.split_β hT hU hlt
  have hα := filter_of_split hcA (hcA.split_α hT hU hlt)
  have hβ := filter_of_split hcB hsB
  have hratio : ∃ s : ℤˣ, ∀ i ∈ J, U.ρ i = s * T.ρ i := by
    have hmem : ∀ i ∈ J, i ∈ B ∨ i ∈ B' := fun i hi ↦ by
      have := T.mem_β_iff.mpr (T.mem_labels.mp (hT.subset hi))
      rwa [hcB.1, List.mem_append] at this
    rcases hsB with h | h
    · exact ⟨s, fun i hi ↦ hB' i ((hmem i hi).resolve_left (h i hi))⟩
    · exact ⟨-s, fun i hi ↦ by rw [hB i ((hmem i hi).resolve_right (h i hi)), neg_mul]⟩
  refine ⟨hratio, hα, hβ, isPrimitive_congr_reverse hα hβ, ?_⟩
  obtain ⟨s, hs⟩ := hratio
  refine ⟨isConstant_of_ratio (s := s) hlab.symm fun i hi ↦ ?_, isConstant_of_ratio hlab hs⟩
  rw [hs i hi, ← mul_assoc, unit_mul_self, one_mul]

/-- `SameDisplay` is transitive. -/
theorem sameDisplay_trans {T U V : Strip ι}
    (h : T.SameDisplay U) (h' : U.SameDisplay V) : T.SameDisplay V := by
  induction h' with
  | refl => exact h
  | rotA _ ih => exact .rotA ih
  | rotB _ ih => exact .rotB ih
  | revA _ ih => exact .revA ih
  | revB _ ih => exact .revB ih
  | negRho _ ih => exact .negRho ih
  | agree _ hag ih => exact .agree ih hag

/-- The strips `T.shiftPN a b` are cut forms of the display of `T`. -/
theorem sameDisplay_shiftPN (T : Strip ι) (a b : ℕ) : T.SameDisplay (T.shiftPN a b) := by
  have hA : ∀ a, T.SameDisplay ((fun U : Strip ι ↦ U.rotA 1)^[a] T) := by
    intro a
    induction a with
    | zero => exact .refl
    | succ a ih => rw [Function.iterate_succ_apply']; exact .rotA ih
  unfold Strip.shiftPN
  induction b with
  | zero => exact hA a
  | succ b ih => rw [Function.iterate_succ_apply']; exact .rotB ih

/-- Both ratio classes of a block have odd size: this does not depend on the cut form. -/
theorem odd_classes_of_sameDisplay {T U : Strip ι} {J : Finset ι} (hTU : T.SameDisplay U)
    (hT : T.IsBlock J) (hU : U.IsBlock J) (hlt : J.card < T.len)
    (h : Odd ((T.restrict J).ratioClass 1).card ∧ Odd ((T.restrict J).ratioClass (-1)).card) :
    Odd ((U.restrict J).ratioClass 1).card ∧ Odd ((U.restrict J).ratioClass (-1)).card := by
  obtain ⟨s, hs⟩ := (s7RatioStatement ι T U J hTU hT hU hlt).1
  have hlab := (rel_of_sameDisplay hTU).labels_eq
  have key : ∀ τ : ℤˣ, (U.restrict J).ratioClass τ = (T.restrict J).ratioClass (s * τ) := by
    intro τ
    ext i
    simp only [Strip.ratioClass, Finset.mem_filter, labels_restrict, Finset.mem_inter,
      restrict_ρ, hlab]
    refine and_congr_right fun hi ↦ ?_
    rw [hs i hi.2]
    constructor
    · intro h; rw [← h, ← mul_assoc, unit_mul_self, one_mul]
    · intro h; rw [h, ← mul_assoc, unit_mul_self, one_mul]
  rw [key, key]
  rcases unit_cases s with rfl | rfl
  · simpa using h
  · simpa using h.symm

/-- Doubly odd intervals can be read from any cut form in which the interval is a block. -/
theorem s7DoublyOddStatement (hSame : S7SameStatement) (hBlock : S7BlockStatement) :
    S7DoublyOddStatement := by
  intro ι _ T U J hTU hU h2 hn
  have hsym := hSame ι T U hTU
  have hlt : J.card < T.len := by omega
  constructor
  · rintro ⟨-, V, ⟨a, b, rfl, hV⟩, hodd⟩
    have hTV := sameDisplay_shiftPN T a b
    have hsV := hSame ι T _ hTV
    exact odd_classes_of_sameDisplay (sameDisplay_trans hsV.1 hTU) hV.isBlock hU
      (by rw [hsV.2.2.1]; exact hlt) hodd
  · intro hodd
    have hci := (hBlock ι T J).1 U hTU hU hlt
    obtain ⟨-, p, q, -, -, hF⟩ := (hBlock ι T J).2.2 hci
    refine ⟨⟨hci, h2, hn⟩, _, hF, ?_⟩
    obtain ⟨a, b, hab, hV⟩ := hF
    have hTV : T.SameDisplay (T.cutAt p q) := hab ▸ sameDisplay_shiftPN T a b
    exact odd_classes_of_sameDisplay (sameDisplay_trans hsym.1 hTV) hU hV.isBlock
      (by rw [hsym.2.2.1]; exact hlt) hodd

end S7Rat
end SignedPermutationSnarks
end GraphPuzzles
