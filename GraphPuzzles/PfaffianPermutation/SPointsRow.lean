module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.PfaffianPermutation.FifteenBasic

@[expose] public section

/-!
# One row of a state of the searches of Section 4

A row is a list of gaps `l` with an injective position function `f` with values `< n`; the placed
labels are `p 0, …, p (k - 1)`. The structure `Row` collects the hypotheses. Main facts:

* `Row.exists_end`: every gap `u` has an end `e` (`IsEnd`), the position of the next placed label
  or `n`, and its width is the class of `e - f (p u.lab) - 1`;
* `Row.exists_gap`, `Row.gap_unique`: an unplaced label lies in exactly one gap;
* `IsEnd.gap_lt`, `IsEnd.inGap`: the labels in the gap `u` are those at the positions between
  `f (p u.lab)` and `e`;
* `Row.before_gap`: the number of placed labels before an unplaced label;
* `Row.look_eq`, `Row.mem_openGaps`: the computed ranks and parities are correct;
* `Row.dist`: formula (4.2) for one row.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SPoints

open BergeFulkersonPermutation Search

variable {n : ℕ}

/-! ### Width classes -/

theorem cls_mod (m : ℕ) : cls m % 2 = m % 2 := by unfold cls; split_ifs <;> omega

theorem cls_le (m : ℕ) : cls m ≤ m := by unfold cls; split_ifs <;> omega

theorem cls_eq_zero {m : ℕ} : cls m = 0 ↔ m = 0 := by unfold cls; split_ifs <;> omega

theorem cls_eq_one {m : ℕ} : cls m = 1 ↔ m = 1 := by unfold cls; split_ifs <;> omega

theorem two_le_cls {m : ℕ} : 2 ≤ cls m ↔ 2 ≤ m := by unfold cls; split_ifs <;> omega

theorem cls_lt_four (m : ℕ) : cls m < 4 := by unfold cls; split_ifs <;> omega

theorem cls_of_lt {m : ℕ} (h : cls m < 2) : cls m = m := by
  unfold cls at *; split_ifs at * <;> omega

/-! ### Positions along a row -/

/-- The position `e` is the end of the gap `u`: the position of the next placed label, or `n`. -/
structure IsEnd (n : ℕ) (F : ℕ → ℕ) (l : List Gap) (u : Gap) (e : ℕ) : Prop where
  lt : F u.lab < e
  le : e ≤ n
  width : u.w = cls (e - F u.lab - 1)
  next : ∀ v ∈ l, F u.lab < F v.lab → e ≤ F v.lab
  last : e = n ∨ ∃ v ∈ l, F v.lab = e

theorem fits_tail {F : ℕ → ℕ} {x : Gap} {l : List Gap} (h : RowFits n F (x :: l)) :
    RowFits n F l := by
  cases l with
  | nil => trivial
  | cons y l => exact h.2.2

theorem fits_head {F : ℕ → ℕ} {l : List Gap} : ∀ {x : Gap}, RowFits n F (x :: l) →
    ∀ y ∈ l, F x.lab < F y.lab := by
  induction l with
  | nil => intro x _ y hy; simp at hy
  | cons z l ih =>
    intro x h y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact h.1.trans (ih h.2.2 y hy)

/-- The positions increase along the row. -/
theorem fits_pairwise {F : ℕ → ℕ} {l : List Gap} (h : RowFits n F l) :
    l.Pairwise fun u v ↦ F u.lab < F v.lab := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih => exact List.pairwise_cons.2 ⟨fits_head h, ih (fits_tail h)⟩

theorem fits_end {F : ℕ → ℕ} {l : List Gap} (h : RowFits n F l) (hn : ∀ u ∈ l, F u.lab < n) :
    ∀ u ∈ l, ∃ e, IsEnd n F l u e := by
  induction l with
  | nil => intro u hu; simp at hu
  | cons x l ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu'
    · cases l with
      | nil =>
        refine ⟨n, hn u (by simp), le_rfl, h, ?_, Or.inl rfl⟩
        intro v hv hlt
        rw [List.mem_singleton.1 hv] at hlt
        omega
      | cons y l =>
        refine ⟨F y.lab, h.1, (hn y (by simp)).le, h.2.1, ?_, Or.inr ⟨y, by simp, rfl⟩⟩
        intro v hv hlt
        rcases List.mem_cons.1 hv with rfl | hv
        · omega
        · rcases List.mem_cons.1 hv with rfl | hv
          · exact le_rfl
          · exact (fits_head h.2.2 v hv).le
    · obtain ⟨e, he⟩ := ih (fits_tail h) (fun v hv ↦ hn v (List.mem_cons_of_mem _ hv)) u hu'
      refine ⟨e, he.lt, he.le, he.width, ?_, ?_⟩
      · intro v hv hlt
        rcases List.mem_cons.1 hv with rfl | hv
        · have := fits_head h u hu'
          omega
        · exact he.next v hv hlt
      · rcases he.last with h' | ⟨v, hv, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, h'⟩

/-! ### Rows -/

/-- The standing hypotheses on a row with the position function `f`. -/
structure Row (f : Fin n → ℕ) (p : ℕ → Fin n) (k : ℕ) (l : List Gap) : Prop where
  finj : Function.Injective f
  flt : ∀ x, f x < n
  zero : f (p 0) = 0
  pinj : ∀ i < k, ∀ j < k, p i = p j → i = j
  core : RowCore f p k l

theorem posA_inj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) : Function.Injective (posA π p) :=
  fun _ _ h ↦ Fifteen.off_inj _ h

theorem posB_inj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) : Function.Injective (posB π p) :=
  fun _ _ h ↦ π.injective (Fifteen.off_inj _ h)

theorem posA_surj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) {t : ℕ} (h : t < n) :
    ∃ x, posA π p x = t := Fifteen.exists_off _ h

theorem posB_surj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) {t : ℕ} (h : t < n) :
    ∃ x, posB π p x = t := by
  obtain ⟨y, hy⟩ := Fifteen.exists_off (π (p 0)) h
  exact ⟨π.symm y, by simp [posB, hy]⟩

theorem rowA {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}
    (h : Rep π p γ s) : Row (posA π p) p s.k s.a :=
  ⟨posA_inj π p, fun _ ↦ Fifteen.off_lt _ _, Fifteen.off_self _, h.inj, h.coreA⟩

theorem rowB {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}
    (h : Rep π p γ s) : Row (posB π p) p s.k s.b :=
  ⟨posB_inj π p, fun _ ↦ Fifteen.off_lt _ _, Fifteen.off_self _, h.inj, h.coreB⟩

section

variable {f : Fin n → ℕ} {p : ℕ → Fin n} {k : ℕ} {l : List Gap}

namespace Row

theorem lab_lt (R : Row f p k l) {u : Gap} (hu : u ∈ l) : u.lab < k :=
  List.mem_range.1 (R.core.2.1.mem_iff.1 (List.mem_map_of_mem hu))

theorem exists_entry (R : Row f p k l) {i : ℕ} (hi : i < k) : ∃ u ∈ l, u.lab = i :=
  List.mem_map.1 (R.core.2.1.mem_iff.2 (List.mem_range.2 hi))

theorem k_pos (R : Row f p k l) : 0 < k := by
  have h := R.core.1
  cases l with
  | nil => simp at h
  | cons x l => exact Nat.zero_lt_of_lt (R.lab_lt (u := x) (by simp))

theorem nodup (R : Row f p k l) : (l.map Gap.lab).Nodup :=
  R.core.2.1.nodup_iff.2 List.nodup_range

theorem length_eq (R : Row f p k l) : l.length = k := by
  simpa using R.core.2.1.length_eq

theorem fits (R : Row f p k l) : RowFits n (fun i ↦ f (p i)) l := R.core.2.2

/-- Two entries of the row with the same position are equal. -/
theorem entry_eq (R : Row f p k l) {u v : Gap} (hu : u ∈ l) (hv : v ∈ l)
    (h : f (p u.lab) = f (p v.lab)) : u = v :=
  List.inj_on_of_nodup_map R.nodup hu hv
    (R.pinj _ (R.lab_lt hu) _ (R.lab_lt hv) (R.finj h))

theorem exists_end (R : Row f p k l) {u : Gap} (hu : u ∈ l) :
    ∃ e, IsEnd n (fun i ↦ f (p i)) l u e :=
  fits_end R.fits (fun _ _ ↦ R.flt _) u hu

theorem pos_of_unplaced (R : Row f p k l) {x : Fin n} (hx : Unplaced p k x) : 0 < f x := by
  rcases Nat.eq_zero_or_pos (f x) with h | h
  · exact absurd (R.finj (R.zero.trans h.symm)) (hx 0 R.k_pos)
  · exact h

/-- Every label at a positive position lies in a gap. -/
theorem exists_gap_of_pos (R : Row f p k l) {x : Fin n} (hx : 0 < f x) :
    ∃ u, InGap f p l u x := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    ((Finset.range k).filter fun i ↦ f (p i) < f x) (fun i ↦ f (p i))
    ⟨0, by simp [R.k_pos, R.zero, hx]⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hi hmax
  obtain ⟨u, hu, rfl⟩ := R.exists_entry hi.1
  exact ⟨u, hu, hi.2, fun v hv hlt ↦ hmax v.lab ⟨R.lab_lt hv, hlt⟩⟩

/-- An unplaced label lies in a gap. -/
theorem exists_gap (R : Row f p k l) {x : Fin n} (hx : Unplaced p k x) : ∃ u, InGap f p l u x :=
  R.exists_gap_of_pos (R.pos_of_unplaced hx)

/-- The gap of a label is unique. -/
theorem gap_unique (R : Row f p k l) {x : Fin n} {u v : Gap} (hu : InGap f p l u x)
    (hv : InGap f p l v x) : u = v :=
  R.entry_eq hu.1 hv.1 (le_antisymm (hv.2.2 u hu.1 hu.2.1) (hu.2.2 v hv.1 hv.2.1))

end Row

/-- An unplaced label of the gap `u` stands before the end of the gap. -/
theorem IsEnd.gap_lt (R : Row f p k l) {u : Gap} {e : ℕ} (he : IsEnd n (fun i ↦ f (p i)) l u e)
    {x : Fin n} (hx : Unplaced p k x) (hu : InGap f p l u x) : f x < e := by
  rcases he.last with rfl | ⟨v, hv, h⟩
  · exact R.flt x
  · by_contra hlt
    have hne : f (p v.lab) ≠ f x := fun h' ↦ hx _ (R.lab_lt hv) (R.finj h')
    have h1 := hu.2.2 v hv (by omega)
    have h2 := he.lt
    omega

/-- A label at a position between `f (p u.lab)` and the end of the gap `u` is unplaced and lies in
this gap. -/
theorem IsEnd.inGap (R : Row f p k l) {u : Gap} (hu : u ∈ l) {e : ℕ}
    (he : IsEnd n (fun i ↦ f (p i)) l u e) {x : Fin n} (h1 : f (p u.lab) < f x) (h2 : f x < e) :
    Unplaced p k x ∧ InGap f p l u x := by
  constructor
  · rintro i hi rfl
    obtain ⟨v, hv, rfl⟩ := R.exists_entry hi
    have := he.next v hv h1
    omega
  · refine ⟨hu, h1, fun v hv hlt ↦ ?_⟩
    by_contra h
    have := he.next v hv (by simpa using h)
    omega

namespace Row

theorem gap_width_ne_zero (R : Row f p k l) {x : Fin n} (hx : Unplaced p k x) {u : Gap}
    (hu : InGap f p l u x) : u.w ≠ 0 := by
  obtain ⟨e, he⟩ := R.exists_end hu.1
  have h1 := he.gap_lt R hx hu
  have h2 := hu.2.1
  rw [he.width, Ne, cls_eq_zero]
  omega

/-- In a gap of width `1` the only slot is at distance `1`. -/
theorem gap_dist_one (R : Row f p k l) {x : Fin n} (hx : Unplaced p k x) {u : Gap}
    (hu : InGap f p l u x) (hw : u.w = 1) : f x = f (p u.lab) + 1 := by
  obtain ⟨e, he⟩ := R.exists_end hu.1
  have h1 := he.gap_lt R hx hu
  have h2 := hu.2.1
  have h3 := he.width
  rw [hw, eq_comm, cls_eq_one] at h3
  omega

/-- A gap with two labels has width `2` or `3`. -/
theorem gap_wide (R : Row f p k l) {x y : Fin n} (hxy : x ≠ y) (hx : Unplaced p k x)
    (hy : Unplaced p k y) {u : Gap} (hu : InGap f p l u x) (hv : InGap f p l u y) : 2 ≤ u.w := by
  have h0 := R.gap_width_ne_zero hx hu
  by_contra h
  exact hxy (R.finj ((R.gap_dist_one hx hu (by omega)).trans
    (R.gap_dist_one hy hv (by omega)).symm))

/-! ### Ranks -/

theorem before_mono (f : Fin n → ℕ) (p : ℕ → Fin n) (k : ℕ) {x y : Fin n} (h : f x ≤ f y) :
    before' f p k x ≤ before' f p k y := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at *
  exact ⟨hi.1, hi.2.trans_le h⟩

/-- A placed label is counted among the placed labels before a later label. -/
theorem before_lt {i : ℕ} (hi : i < k) {y : Fin n} (h : f (p i) < f y) :
    before' f p k (p i) < before' f p k y := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj ↦ ?_).2 ⟨i, ?_, ?_⟩)
  · rw [Finset.mem_filter] at *
    exact ⟨hj.1, hj.2.trans h⟩
  · simp [hi, h]
  · simp

/-- The placed labels before a label of the gap `u` are `p u.lab` and those before `p u.lab`. -/
theorem before_gap (R : Row f p k l) {x : Fin n} {u : Gap} (hu : InGap f p l u x) :
    before' f p k x = before' f p k (p u.lab) + 1 := by
  have hk := R.lab_lt hu.1
  unfold before'
  rw [← Finset.card_insert_of_notMem (a := u.lab) (by simp)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
  constructor
  · rintro ⟨hi, hlt⟩
    obtain ⟨v, hv, rfl⟩ := R.exists_entry hi
    rcases (hu.2.2 v hv hlt).lt_or_eq with h | h
    · exact Or.inr ⟨hi, h⟩
    · exact Or.inl (by rw [R.entry_eq hv hu.1 h])
  · rintro (rfl | ⟨hi, hlt⟩)
    · exact ⟨hk, hu.2.1⟩
    · exact ⟨hi, hlt.trans hu.2.1⟩

/-- `before'` counts entries of the row. -/
theorem before_countP (R : Row f p k l) (x : Fin n) :
    before' f p k x = l.countP fun v ↦ f (p v.lab) < f x := by
  have h : before' f p k x = (List.range k).countP fun i ↦ f (p i) < f x := by
    rw [List.countP_eq_length_filter]; rfl
  rw [h, ← R.core.2.1.countP_eq, List.countP_map]
  rfl

end Row

/-! ### The computed ranks and parities -/

theorem fits_parity {F : ℕ → ℕ} {x y : Gap} {l : List Gap} (h : RowFits n F (x :: y :: l)) :
    (F x.lab % 2 + 1 + x.w) % 2 = F y.lab % 2 := by
  have h1 := h.1
  have h2 := cls_mod (F y.lab - F x.lab - 1)
  rw [← h.2.1] at h2
  omega

theorem countP_head {F : ℕ → ℕ} {x : Gap} {l : List Gap} (h : RowFits n F (x :: l)) :
    ((x :: l).countP fun v ↦ F v.lab < F x.lab) = 0 := by
  rw [List.countP_eq_zero]
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · simp
  · have := fits_head h v hv
    simp only [decide_eq_true_eq]; omega

theorem countP_tail {F : ℕ → ℕ} {x u : Gap} {l : List Gap} (h : RowFits n F (x :: l))
    (hu : u ∈ l) : ((x :: l).countP fun v ↦ F v.lab < F u.lab) =
      (l.countP fun v ↦ F v.lab < F u.lab) + 1 := by
  rw [List.countP_cons_of_pos (by simpa using fits_head h u hu)]

theorem look_fits {F : ℕ → ℕ} {l : List Gap} : ∀ (i c : ℕ), RowFits n F l →
    (∀ x ∈ l.head?, c = F x.lab % 2) → ∀ u ∈ l,
      look u.lab i c l = (2 * (i + l.countP fun v ↦ F v.lab < F u.lab), F u.lab % 2) := by
  induction l with
  | nil => intro i c _ _ u hu; simp at hu
  | cons x l ih =>
    intro i c h hc u hu
    have hcx : c = F x.lab % 2 := hc x (by simp)
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [countP_head h]
      simp [look, hcx]
    · have hlt := fits_head h u hu
      have hne : (x.lab == u.lab) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        rw [e] at hlt
        exact lt_irrefl _ hlt
      rw [countP_tail h hu]
      simp only [look, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ _ (fits_tail h) ?_ u hu]
      · congr 1; ring
      · cases l with
        | nil => simp at hu
        | cons y l =>
          intro z hz
          obtain rfl : y = z := by simpa using hz
          rw [hcx]; exact fits_parity h

theorem mem_openGaps_fits {F : ℕ → ℕ} {l : List Gap} : ∀ (i c : ℕ), RowFits n F l →
    (∀ x ∈ l.head?, c = F x.lab % 2) → ∀ u ∈ l, u.w ≠ 0 →
      (i + (l.countP fun v ↦ F v.lab < F u.lab), F u.lab % 2, u) ∈ openGaps i c l := by
  induction l with
  | nil => intro i c _ _ u hu; simp at hu
  | cons x l ih =>
    intro i c h hc u hu hw
    have hcx : c = F x.lab % 2 := hc x (by simp)
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [countP_head h]
      simp [openGaps, hw, hcx]
    · have key := ih (i + 1) ((c + 1 + x.w) % 2) (fits_tail h) (by
        cases l with
        | nil => simp at hu
        | cons y l =>
          intro z hz
          obtain rfl : y = z := by simpa using hz
          rw [hcx]; exact fits_parity h) u hu hw
      rw [countP_tail h hu, show ∀ m, i + (m + 1) = i + 1 + m by intro m; ring]
      unfold openGaps
      split_ifs with h0
      · rw [beq_iff_eq] at h0
        rwa [h0, Nat.add_zero] at key
      · exact List.mem_cons_of_mem _ key

namespace Row

theorem head_parity (R : Row f p k l) : ∀ x ∈ l.head?, 0 = f (p x.lab) % 2 := by
  intro x hx
  have h := R.core.1
  rw [Option.mem_def.1 hx] at h
  have h0 : x.lab = 0 := by simpa using h
  rw [h0, R.zero]

/-- The key and the parity found by `look`. -/
theorem look_eq (R : Row f p k l) {i : ℕ} (hi : i < k) :
    look i 0 0 l = (2 * before' f p k (p i), f (p i) % 2) := by
  obtain ⟨u, hu, rfl⟩ := R.exists_entry hi
  rw [look_fits 0 0 R.fits R.head_parity u hu, R.before_countP, Nat.zero_add]

/-- The gaps of positive width are listed with their ranks and parities. -/
theorem mem_openGaps (R : Row f p k l) {u : Gap} (hu : u ∈ l) (hw : u.w ≠ 0) :
    (before' f p k (p u.lab), f (p u.lab) % 2, u) ∈ openGaps 0 0 l := by
  have h := mem_openGaps_fits 0 0 R.fits R.head_parity u hu hw
  rwa [Nat.zero_add, ← R.before_countP] at h

/-! ### Descriptions -/

/-- The parity of the distance from the label before the gap is one of the listed parities. -/
theorem mem_pars (R : Row f p k l) {x : Fin n} (hx : Unplaced p k x) {u : Gap}
    (hu : InGap f p l u x) : (f x - f (p u.lab)) % 2 ∈ pars u.w := by
  unfold pars
  split_ifs with h
  · rw [R.gap_dist_one hx hu (by simpa using h)]; simp
  · rcases Nat.mod_two_eq_zero_or_one (f x - f (p u.lab)) with h | h <;> simp [h]

theorem desc_placed (R : Row f p k l) {i : ℕ} (hi : i < k) (a d : ℕ) :
    DescRow f p k l (p i) (look i 0 0 l).1 (look i 0 0 l).2 a 0 d := by
  rw [R.look_eq hi]
  exact ⟨rfl, Or.inl ⟨⟨i, hi, rfl⟩, rfl, rfl⟩⟩

theorem desc_unplaced (R : Row f p k l) {x : Fin n} (hx : Unplaced p k x) {u : Gap}
    (hu : InGap f p l u x) : DescRow f p k l x (2 * before' f p k (p u.lab) + 1)
      ((f (p u.lab) % 2 + (f x - f (p u.lab)) % 2) % 2) u.lab u.w
      ((f x - f (p u.lab)) % 2) := by
  have h := hu.2.1
  refine ⟨by omega, Or.inr ⟨hx, ?_, u, hu, rfl, rfl, rfl⟩⟩
  rw [R.before_gap hu]; ring

/-- A smaller key stands at a smaller position. -/
theorem lt_of_key_lt (R : Row f p k l) {x x' : Fin n} {q c a w d q' c' a' w' d' : ℕ}
    (h : DescRow f p k l x q c a w d) (h' : DescRow f p k l x' q' c' a' w' d') (hq : q < q') :
    f x < f x' := by
  by_contra hle
  have hm := before_mono f p k (not_lt.1 hle)
  rcases h.2 with ⟨-, e, -⟩ | ⟨hx, e, -⟩ <;> rcases h'.2 with ⟨⟨i, hi, rfl⟩, e', -⟩ | ⟨-, e', -⟩
  · omega
  · omega
  · have hlt : f (p i) < f x ∨ f (p i) = f x := (not_lt.1 hle).lt_or_eq
    rcases hlt with hlt | heq
    · have := before_lt (p := p) hi hlt
      omega
    · exact absurd (R.finj heq) (hx i hi)
  · omega

/-- Two labels with the same key lie in one gap, of width `2` or `3`. -/
theorem gap_of_key_eq (R : Row f p k l) {x x' : Fin n} (hne : x ≠ x')
    {q c a w d q' c' a' w' d' : ℕ} (h : DescRow f p k l x q c a w d)
    (h' : DescRow f p k l x' q' c' a' w' d') (hq : q = q') :
    ∃ u, InGap f p l u x ∧ InGap f p l u x' ∧ w = u.w ∧ w' = u.w ∧ 2 ≤ u.w := by
  have hff : f x ≠ f x' := fun e ↦ hne (R.finj e)
  rcases h.2 with ⟨⟨j, hj, rfl⟩, e, -⟩ | ⟨hx, e, u, hu, -, hw, -⟩ <;>
    rcases h'.2 with ⟨⟨i, hi, rfl⟩, e', -⟩ | ⟨hx', e', v, hv, -, hw', -⟩
  · rcases hff.lt_or_gt with hlt | hlt
    · have := before_lt (p := p) hj hlt
      omega
    · have := before_lt (p := p) hi hlt
      omega
  · omega
  · omega
  · have huv : u = v := by
      have h1 := R.before_gap hu
      have h2 := R.before_gap hv
      refine R.entry_eq hu.1 hv.1 ?_
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · have := before_lt (p := p) (R.lab_lt hu.1) hlt
        omega
      · have := before_lt (p := p) (R.lab_lt hv.1) hlt
        omega
    subst huv
    exact ⟨u, hu, hv, hw, hw', R.gap_wide hne hx hx' hu hv⟩

/-- **Formula (4.2)** for one row, the distance being computed from the positions. -/
theorem dist (R : Row f p k l) (hn : n % 2 = 1) {x x' : Fin n} (hne : x ≠ x')
    {q c a w d q' c' a' w' d' : ℕ} (h : DescRow f p k l x q c a w d)
    (h' : DescRow f p k l x' q' c' a' w' d') :
    (q ≠ q' → fp c q c' q' = (if f x ≤ f x' then f x' - f x else f x' + n - f x) % 2 ∧
      (q < q' ↔ f x < f x')) ∧ (q = q' → 2 ≤ w ∧ 2 ≤ w') := by
  constructor
  · intro hq
    have hx := R.flt x
    have hc := h.1
    have hc' := h'.1
    unfold fp
    rcases Nat.lt_or_gt_of_ne hq with hlt | hlt
    · have hf := R.lt_of_key_lt h h' hlt
      simp only [not_lt.2 hlt.le, hf.le, ↓reduceIte, hlt, hf, and_true]
      omega
    · have hf := R.lt_of_key_lt h' h hlt
      simp only [not_lt.2 hlt.le, hlt, not_le.2 hf, not_lt.2 hf.le, ↓reduceIte, and_true]
      omega
  · intro hq
    obtain ⟨u, -, -, e, e', hw⟩ := R.gap_of_key_eq hne h h' hq
    omega

end Row

end

/-! ### Distances and a cut -/

/-- The distance computed from the positions on the row cut at `r`. -/
theorem off_cut (r x y : Fin n) :
    off x y = if off r x ≤ off r y then off r y - off r x else off r y + n - off r x := by
  have hx := x.isLt
  have hy := y.isLt
  have hr := r.isLt
  rw [Fifteen.off_eq x y, Fifteen.off_eq r x, Fifteen.off_eq r y]
  split_ifs <;> omega

theorem off_add {x y : Fin n} (h : x ≠ y) : off x y + off y x = n := by
  have hx := x.isLt
  have hy := y.isLt
  have hxy : x.val ≠ y.val := fun e ↦ h (Fin.ext e)
  rw [Fifteen.off_eq, Fifteen.off_eq]
  split_ifs <;> omega

/-- The reverse arrow: both distances are even. -/
theorem arrow_rev (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) {x y : Fin n} (h : x ≠ y) :
    Arrow π y x ↔ off x y % 2 = 0 ∧ off (π x) (π y) % 2 = 0 := by
  have h1 := off_add h
  have h2 := off_add fun e ↦ h (π.injective e)
  unfold Arrow
  omega

theorem not_arrow_self (π : Equiv.Perm (Fin n)) (x : Fin n) : ¬ Arrow π x x := by
  simp [Arrow, Fifteen.off_self]

end SPoints
end PfaffianPermutation
end GraphPuzzles
