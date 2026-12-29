module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Entries of a compressed row

Counting along one row `l`: `ent 𝒥 l j` is the number of entries of the compressed row `l / 𝒥`
all of whose labels have rank less than `j`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Enc

variable {ι : Type} [DecidableEq ι]

theorem idx_eq {l : List ι} (hl : l.Nodup) {j : ℕ} {a : ι} (h : l[j]? = some a) :
    a ∈ l ∧ l.idxOf a = j := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨List.getElem_mem _, hl.idxOf_getElem _ _⟩

theorem get_idx {l : List ι} {a : ι} (h : a ∈ l) : l[l.idxOf a]? = some a := by
  rw [List.getElem?_eq_some_iff]
  exact ⟨List.idxOf_lt_length_iff.mpr h, List.getElem_idxOf _⟩

theorem mem_seg {l : List ι} (hl : l.Nodup) (p n : ℕ) (a : ι) :
    a ∈ (l.drop p).take n ↔ a ∈ l ∧ p ≤ l.idxOf a ∧ l.idxOf a < p + n := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    rw [List.getElem?_take] at hk
    split_ifs at hk with h
    · rw [List.getElem?_drop] at hk
      obtain ⟨h1, h2⟩ := idx_eq hl hk
      exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨l.idxOf a - p, ?_⟩
    have h4 : l.idxOf a - p < n := by omega
    have h5 : p + (l.idxOf a - p) = l.idxOf a := by omega
    simp only [List.getElem?_take, h4, ↓reduceIte, List.getElem?_drop, h5]
    exact get_idx h1

theorem mem_take' {l : List ι} (hl : l.Nodup) (n : ℕ) (a : ι) :
    a ∈ l.take n ↔ a ∈ l ∧ l.idxOf a < n := by
  have := mem_seg hl 0 n a
  simpa using this

/-- `J` occupies the ranks `p, …, p + |J| - 1` of the row `l`. -/
def RowAt (l : List ι) (J : Finset ι) (p : ℕ) : Prop :=
  J.Nonempty ∧ p + J.card ≤ l.length ∧
    ∀ a, a ∈ J ↔ a ∈ l ∧ p ≤ l.idxOf a ∧ l.idxOf a < p + J.card

theorem rowAt_of {l : List ι} (hl : l.Nodup) {J : Finset ι} {p : ℕ} (hne : J.Nonempty)
    (hp : p + J.card ≤ l.length) (h : ((l.drop p).take J.card).toFinset = J) : RowAt l J p := by
  refine ⟨hne, hp, fun a ↦ ?_⟩
  rw [← mem_seg hl, ← List.mem_toFinset, h]

theorem nodupB (T : Strip ι) : T.β.Nodup := T.perm.nodup_iff.mp T.nodup

theorem blockA (T : Strip ι) {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) :
    RowAt T.α J p := rowAt_of T.nodup h.1 h.2.1 h.2.2.2.1

theorem blockB (T : Strip ι) {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) :
    RowAt T.β J q :=
  rowAt_of (nodupB T) h.1 (by rw [← T.perm.length_eq]; exact h.2.2.1) h.2.2.2.2

/-- The number of entries of `l / 𝒥` all of whose labels have rank less than `j`. -/
def ent (𝒥 : Finset (Finset ι)) (l : List ι) (j : ℕ) : ℕ :=
  (l.toFinset.filter fun a ↦ l.idxOf a < j ∧ ∀ J ∈ 𝒥, a ∉ J).card +
    (𝒥.filter fun J ↦ ∀ a ∈ J, l.idxOf a < j).card

theorem entriesBefore_eq (𝒥 : Finset (Finset ι)) {l : List ι} (hl : l.Nodup) (i : ι) :
    Strip.entriesBefore 𝒥 l i = ent 𝒥 l (l.idxOf i) := by
  unfold Strip.entriesBefore ent
  congr 1
  rw [← List.toFinset_card_of_nodup ((hl.sublist (List.take_sublist _ _)).filter _)]
  congr 1
  ext a
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, mem_take' hl,
    decide_eq_true_eq]
  tauto

theorem numEntries_eq (𝒥 : Finset (Finset ι)) {l : List ι} (hl : l.Nodup)
    (hJ : ∀ J ∈ 𝒥, ∃ p, RowAt l J p) : Strip.numEntries 𝒥 l = ent 𝒥 l l.length := by
  unfold Strip.numEntries ent
  congr 1
  · rw [← List.toFinset_card_of_nodup (hl.filter _)]
    congr 1
    ext a
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h.1, List.idxOf_lt_length_iff.mpr h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  · congr 1
    ext J
    simp only [Finset.mem_filter]
    refine ⟨fun h ↦ ⟨h, fun a ha ↦ ?_⟩, fun h ↦ h.1⟩
    obtain ⟨p, hp⟩ := hJ J h
    exact List.idxOf_lt_length_iff.mpr ((hp.2.2 a).mp ha).1

/-- Two blocks with a common label are equal. -/
theorem block_unique {𝒥 : Finset (Finset ι)}
    (hd : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J') {J J' : Finset ι} (hJ : J ∈ 𝒥)
    (hJ' : J' ∈ 𝒥) {a : ι} (ha : a ∈ J) (ha' : a ∈ J') : J = J' := by
  by_contra h
  exact Finset.disjoint_left.mp (hd J hJ J' hJ' h) ha ha'

theorem alt_step (c x : Bool) (n : ℕ) (h : (c != decide (Odd n)) ≠ x) :
    x = (c != decide (Odd (n + 1))) := by
  have h1 : decide (Odd (n + 1)) = !decide (Odd n) := by
    rw [← decide_not]
    exact decide_eq_decide.mpr Nat.odd_add_one
  rw [h1]
  revert h
  generalize decide (Odd n) = b
  revert c x b
  decide

theorem alt_last (c : Bool) (n : ℕ) : Odd (n + 1) ↔ c = (c != decide (Odd n)) := by
  rw [Nat.odd_add_one]
  by_cases h : Odd n <;> simp only [h] <;> cases c <;> decide

section Row

variable {𝒥 : Finset (Finset ι)} {l : List ι} (hl : l.Nodup)
  (hJ : ∀ J ∈ 𝒥, ∃ p, RowAt l J p) (hd : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J')

include hl hJ in
theorem idx_inj_block {J : Finset ι} (h : J ∈ 𝒥) {x a : ι} (hx : x ∈ J) {j : ℕ}
    (ha : l[j]? = some a) (hxj : l.idxOf x = j) : x = a := by
  obtain ⟨p, hp⟩ := hJ J h
  exact (List.idxOf_inj ((hp.2.2 x).mp hx).1).mp (hxj.trans (idx_eq hl ha).2.symm)

include hJ in
theorem ent_zero : ent 𝒥 l 0 = 0 := by
  unfold ent
  simp only [Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty, zero_add,
    Finset.card_eq_zero]
  rw [Finset.filter_eq_empty_iff]
  intro J h h'
  obtain ⟨p, ⟨a, ha⟩, -⟩ := hJ J h
  exact h' a ha

include hl hJ hd in
/-- Inside a block the number of entries does not change. -/
theorem ent_same {j : ℕ} {a b : ι} (ha : l[j]? = some a) (hb : l[j + 1]? = some b)
    {J : Finset ι} (h : J ∈ 𝒥) (haJ : a ∈ J) (hbJ : b ∈ J) : ent 𝒥 l (j + 1) = ent 𝒥 l j := by
  unfold ent
  congr 2
  · ext x
    simp only [Finset.mem_filter, List.mem_toFinset]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩
    by_contra h4
    have h5 : x = a := (List.idxOf_inj h1).mp (by rw [(idx_eq hl ha).2]; omega)
    exact h3 J h (h5 ▸ haJ)
  · ext J'
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ?_⟩⟩
    · by_contra h4
      have h5 : x = a := idx_inj_block hl hJ h1 hx ha (by have := h2 x hx; omega)
      obtain rfl := block_unique hd h h1 haJ (h5 ▸ hx)
      have := h2 b hbJ
      rw [(idx_eq hl hb).2] at this
      omega
    · have := h2 x hx
      omega

include hl hJ hd in
/-- After the last label of an entry the number of entries is one larger. -/
theorem ent_succ {j : ℕ} {a : ι} (ha : l[j]? = some a)
    (h : (∀ J ∈ 𝒥, a ∉ J) ∨ ∃ J ∈ 𝒥, a ∈ J ∧ ∀ x ∈ J, l.idxOf x ≤ j) :
    ent 𝒥 l (j + 1) = ent 𝒥 l j + 1 := by
  obtain ⟨hal, haj⟩ := idx_eq hl ha
  unfold ent
  rcases h with h | ⟨J, h, haJ, hmax⟩
  · have e1 : (l.toFinset.filter fun x ↦ l.idxOf x < j + 1 ∧ ∀ J ∈ 𝒥, x ∉ J) =
        insert a (l.toFinset.filter fun x ↦ l.idxOf x < j ∧ ∀ J ∈ 𝒥, x ∉ J) := by
      ext x
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases h4 : l.idxOf x = j
        · exact .inl ((List.idxOf_inj h1).mp (h4.trans haj.symm))
        · exact .inr ⟨h1, by omega, h3⟩
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨hal, by omega, h⟩
        · exact ⟨h1, by omega, h3⟩
    have e2 : (𝒥.filter fun J ↦ ∀ x ∈ J, l.idxOf x < j + 1) =
        𝒥.filter fun J ↦ ∀ x ∈ J, l.idxOf x < j := by
      ext J'
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ?_⟩⟩
      · by_contra h4
        have h5 : x = a := idx_inj_block hl hJ h1 hx ha (by have := h2 x hx; omega)
        exact h J' h1 (h5 ▸ hx)
      · have := h2 x hx
        omega
    rw [e1, e2, Finset.card_insert_of_notMem (by simp [haj])]
    omega
  · have e1 : (l.toFinset.filter fun x ↦ l.idxOf x < j + 1 ∧ ∀ J ∈ 𝒥, x ∉ J) =
        l.toFinset.filter fun x ↦ l.idxOf x < j ∧ ∀ J ∈ 𝒥, x ∉ J := by
      ext x
      simp only [Finset.mem_filter, List.mem_toFinset]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩
      by_contra h4
      have h5 : x = a := (List.idxOf_inj h1).mp (by omega)
      exact h3 J h (h5 ▸ haJ)
    have e2 : (𝒥.filter fun J ↦ ∀ x ∈ J, l.idxOf x < j + 1) =
        insert J (𝒥.filter fun J ↦ ∀ x ∈ J, l.idxOf x < j) := by
      ext J'
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : a ∈ J'
        · exact .inl (block_unique hd h1 h h3 haJ)
        · refine .inr ⟨h1, fun x hx ↦ ?_⟩
          by_contra h4
          have h5 : x = a := idx_inj_block hl hJ h1 hx ha (by have := h2 x hx; omega)
          exact h3 (h5 ▸ hx)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨h, fun x hx ↦ by have := hmax x hx; omega⟩
        · exact ⟨h1, fun x hx ↦ by have := h2 x hx; omega⟩
    have hJn : J ∉ 𝒥.filter fun J ↦ ∀ x ∈ J, l.idxOf x < j := by
      simp only [Finset.mem_filter, not_and, not_forall]
      exact fun _ ↦ ⟨a, haJ, by omega⟩
    rw [e1, e2, Finset.card_insert_of_notMem hJn]
    omega

include hl hJ hd in
/-- Equation (4.7) for one row, at every rank, and the parity of the number of entries. -/
theorem alternate (s : ι → Bool) (c c' : Bool) (hne : 1 ≤ l.length)
    (h0 : ∀ J ∈ 𝒥, ∀ i ∈ J, s i = false)
    (h2 : ∀ j i i', l[j]? = some i → l[j + 1]? = some i' →
      (∃ J ∈ 𝒥, i ∈ J ∧ i' ∈ J) ∨ s i ≠ s i')
    (h3 : ∀ i, l.head? = some i → s i = c) (h3' : ∀ i, l.getLast? = some i → s i = c') :
    (∀ j i, l[j]? = some i → s i = (c != decide (Odd (ent 𝒥 l j)))) ∧
      (Odd (ent 𝒥 l l.length) ↔ c = c') := by
  have main : ∀ j i, l[j]? = some i → s i = (c != decide (Odd (ent 𝒥 l j))) := by
    intro j
    induction j with
    | zero =>
      intro i hi
      rw [ent_zero hJ, h3 i (by rw [List.head?_eq_getElem?]; exact hi)]
      simp
    | succ j ih =>
      intro b hb
      obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hb
      have ha : l[j]? = some l[j] := List.getElem?_eq_getElem (by omega)
      generalize l[j] = a at ha
      have iha := ih a ha
      by_cases hs : ∃ J ∈ 𝒥, a ∈ J ∧ b ∈ J
      · obtain ⟨J, h, haJ, hbJ⟩ := hs
        rw [ent_same hl hJ hd ha hb h haJ hbJ, ← iha, h0 J h a haJ, h0 J h b hbJ]
      · have hab := (h2 j a b ha hb).resolve_left hs
        rw [ent_succ hl hJ hd ha]
        · rw [iha] at hab
          exact alt_step _ _ _ hab
        · by_cases hout : ∀ J ∈ 𝒥, a ∉ J
          · exact .inl hout
          · push Not at hout
            obtain ⟨J, h, haJ⟩ := hout
            refine .inr ⟨J, h, haJ, fun x hx ↦ ?_⟩
            by_contra hlt
            obtain ⟨p, hp⟩ := hJ J h
            have h4 := (hp.2.2 x).mp hx
            have h5 := (hp.2.2 a).mp haJ
            obtain ⟨h6, h7⟩ := idx_eq hl hb
            have h8 := (idx_eq hl ha).2
            exact hs ⟨J, h, haJ, (hp.2.2 b).mpr ⟨h6, by omega, by omega⟩⟩
  refine ⟨main, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
  have ha : l[n]? = some l[n] := List.getElem?_eq_getElem (by omega)
  generalize l[n] = a at ha
  have h4 := h3' a (by rw [List.getLast?_eq_getElem?, hn]; exact ha)
  rw [main n a ha] at h4
  rw [hn, ent_succ hl hJ hd ha, ← h4]
  · exact alt_last _ _
  · by_cases hout : ∀ J ∈ 𝒥, a ∉ J
    · exact .inl hout
    · push Not at hout
      obtain ⟨J, h, haJ⟩ := hout
      refine .inr ⟨J, h, haJ, fun x hx ↦ ?_⟩
      obtain ⟨p, hp⟩ := hJ J h
      have h4 := (hp.2.2 x).mp hx
      have h5 := hp.2.1
      omega

end Row

end Enc
end SignedPermutationSnarks
end GraphPuzzles
