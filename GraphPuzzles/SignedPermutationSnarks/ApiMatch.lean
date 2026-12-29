module

public import GraphPuzzles.SignedPermutationSnarks.ApiRank

@[expose] public section

/-!
# Basic lemmas: matching graphs
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

variable {ι : Type} [DecidableEq ι]

/-- The exchange of the two rows on the vertices of matching graphs. -/
def MV.swap : MV ι → MV ι
  | .u j => .v j
  | .v k => .u k
  | .w i => .w i

omit [DecidableEq ι] in
@[simp] theorem MV.swap_swap (a : MV ι) : a.swap.swap = a := by cases a <;> rfl

namespace Strip

variable (T : Strip ι) {t : ι → Bool}

/-! ## Vertices -/

@[simp] theorem u_mem_mverts {j : ℕ} : MV.u j ∈ T.mverts t ↔ j < T.len := Iff.rfl

@[simp] theorem v_mem_mverts {k : ℕ} : MV.v k ∈ T.mverts t ↔ k < T.len := Iff.rfl

@[simp] theorem w_mem_mverts {i : ι} : MV.w i ∈ T.mverts t ↔ i ∈ T.α ∧ t i = true := Iff.rfl

/-! ## Adjacency -/

variable {T} {a b : MV ι}

theorem MAdj.symm (h : T.MAdj t a b) : T.MAdj t b a := Or.symm h

theorem mAdj_comm : T.MAdj t a b ↔ T.MAdj t b a := or_comm

theorem MArc.mem (h : T.MArc t a b) : a ∈ T.mverts t ∧ b ∈ T.mverts t := by
  cases h with
  | rowA j h => exact ⟨Nat.lt_of_succ_lt h, h⟩
  | rowB k h => exact ⟨Nat.lt_of_succ_lt h, h⟩
  | spoke i h ht => exact ⟨rkA_lt h, rkB_lt h⟩
  | spokeA i h ht => exact ⟨rkA_lt h, h, ht⟩
  | spokeB i h ht => exact ⟨⟨h, ht⟩, rkB_lt h⟩

/-- Adjacent vertices are vertices of the matching graph. -/
theorem MAdj.mem (h : T.MAdj t a b) : a ∈ T.mverts t ∧ b ∈ T.mverts t :=
  h.elim MArc.mem fun h ↦ h.mem.symm

theorem MArc.ne (h : T.MArc t a b) : a ≠ b := by
  cases h with
  | rowA j h => exact fun e ↦ Nat.succ_ne_self j (MV.u.inj e).symm
  | rowB k h => exact fun e ↦ Nat.succ_ne_self k (MV.v.inj e).symm
  | spoke i h ht => exact fun e ↦ by cases e
  | spokeA i h ht => exact fun e ↦ by cases e
  | spokeB i h ht => exact fun e ↦ by cases e

theorem MAdj.ne (h : T.MAdj t a b) : a ≠ b := h.elim MArc.ne fun h ↦ h.ne.symm

theorem not_mAdj_self (a : MV ι) : ¬ T.MAdj t a a := fun h ↦ h.ne rfl

variable (T)

theorem mAdj_u_u {j j' : ℕ} :
    T.MAdj t (.u j) (.u j') ↔ j < T.len ∧ j' < T.len ∧ (j' = j + 1 ∨ j = j' + 1) := by
  constructor
  · rintro (h | h)
    · cases h with
      | rowA _ h => exact ⟨by omega, h, Or.inl rfl⟩
    · cases h with
      | rowA _ h => exact ⟨h, by omega, Or.inr rfl⟩
  · rintro ⟨h1, h2, rfl | rfl⟩
    · exact Or.inl (.rowA _ h2)
    · exact Or.inr (.rowA _ h1)

theorem mAdj_v_v {k k' : ℕ} :
    T.MAdj t (.v k) (.v k') ↔ k < T.len ∧ k' < T.len ∧ (k' = k + 1 ∨ k = k' + 1) := by
  constructor
  · rintro (h | h)
    · cases h with
      | rowB _ h => exact ⟨by omega, h, Or.inl rfl⟩
    · cases h with
      | rowB _ h => exact ⟨h, by omega, Or.inr rfl⟩
  · rintro ⟨h1, h2, rfl | rfl⟩
    · exact Or.inl (.rowB _ h2)
    · exact Or.inr (.rowB _ h1)

theorem mAdj_u_v {j k : ℕ} : T.MAdj t (.u j) (.v k) ↔
    ∃ i ∈ T.α, t i = false ∧ T.rkA i = j ∧ T.rkB i = k := by
  constructor
  · rintro (h | h)
    · cases h with
      | spoke i h ht => exact ⟨i, h, ht, rfl, rfl⟩
    · cases h
  · rintro ⟨i, h, ht, rfl, rfl⟩
    exact Or.inl (.spoke i h ht)

theorem mAdj_u_w {j : ℕ} {i : ι} :
    T.MAdj t (.u j) (.w i) ↔ i ∈ T.α ∧ t i = true ∧ T.rkA i = j := by
  constructor
  · rintro (h | h)
    · cases h with
      | spokeA i h ht => exact ⟨h, ht, rfl⟩
    · cases h
  · rintro ⟨h, ht, rfl⟩
    exact Or.inl (.spokeA i h ht)

theorem mAdj_v_w {k : ℕ} {i : ι} :
    T.MAdj t (.v k) (.w i) ↔ i ∈ T.α ∧ t i = true ∧ T.rkB i = k := by
  constructor
  · rintro (h | h)
    · cases h
    · cases h with
      | spokeB i h ht => exact ⟨h, ht, rfl⟩
  · rintro ⟨h, ht, rfl⟩
    exact Or.inr (.spokeB i h ht)

theorem not_mAdj_w_w {i i' : ι} : ¬ T.MAdj t (.w i) (.w i') := by
  rintro (h | h) <;> cases h

/-- The neighbours of `w i`. -/
theorem mAdj_w_iff {i : ι} : T.MAdj t (.w i) b ↔
    i ∈ T.α ∧ t i = true ∧ (b = .u (T.rkA i) ∨ b = .v (T.rkB i)) := by
  rw [mAdj_comm]
  cases b with
  | u j =>
    rw [mAdj_u_w]
    simp only [MV.u.injEq, reduceCtorEq, or_false, eq_comm]
  | v k =>
    rw [mAdj_v_w]
    simp only [MV.v.injEq, reduceCtorEq, false_or, eq_comm]
  | w i' =>
    simp only [not_mAdj_w_w, reduceCtorEq, or_false, and_false]

/-! ## The exchange of the rows -/

theorem swap_mem_mverts : a.swap ∈ T.swap.mverts t ↔ a ∈ T.mverts t := by
  cases a with
  | u j => rw [MV.swap, v_mem_mverts, len_swap, u_mem_mverts]
  | v j => rw [MV.swap, u_mem_mverts, len_swap, v_mem_mverts]
  | w i => rw [MV.swap, w_mem_mverts, mem_swap_α, w_mem_mverts]

variable {T} in
theorem MAdj.swap (h : T.MAdj t a b) : T.swap.MAdj t a.swap b.swap := by
  have key : ∀ {a b : MV ι}, T.MArc t a b → T.swap.MAdj t a.swap b.swap := by
    intro a b h
    cases h with
    | rowA j h => exact Or.inl (.rowB j (by rwa [len_swap]))
    | rowB k h => exact Or.inl (.rowA k (by rwa [len_swap]))
    | spoke i h ht => exact Or.inr (.spoke (T := T.swap) i (T.mem_swap_α.mpr h) ht)
    | spokeA i h ht => exact Or.inr (.spokeB (T := T.swap) i (T.mem_swap_α.mpr h) ht)
    | spokeB i h ht => exact Or.inr (.spokeA (T := T.swap) i (T.mem_swap_α.mpr h) ht)
  exact h.elim key fun h ↦ (key h).symm

theorem mAdj_swap_iff : T.swap.MAdj t a.swap b.swap ↔ T.MAdj t a b :=
  ⟨fun h ↦ by have := h.swap; rwa [MV.swap_swap, MV.swap_swap] at this, fun h ↦ h.swap⟩

theorem swap_mem_endSet {c c' e e' : Bool} :
    a.swap ∈ T.swap.endSet e e' c c' ↔ a ∈ T.endSet c c' e e' := by
  simp only [endSet, Set.mem_ofPred_eq, len_swap]
  cases a <;> simp [MV.swap]

variable {T} in
theorem HasPM.swap {c c' e e' : Bool} (h : T.HasPM t (T.endSet c c' e e')) :
    T.swap.HasPM t (T.swap.endSet e e' c c') := by
  obtain ⟨f, h⟩ := h
  have hm : ∀ a, a ∈ T.swap.mverts t \ T.swap.endSet e e' c c' ↔
      a.swap ∈ T.mverts t \ T.endSet c c' e e' := by
    intro a
    rw [Set.mem_sdiff, Set.mem_sdiff, ← swap_mem_mverts, ← swap_mem_endSet]
    exact Iff.rfl
  refine ⟨fun a ↦ (f a.swap).swap, fun a ha ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h _ ((hm a).mp ha)
  refine ⟨(hm _).mpr (by rwa [MV.swap_swap]), ?_, ?_⟩
  · have := h2.swap
    rwa [MV.swap_swap] at this
  · simp only [MV.swap_swap, h3]

theorem hasPM_swap_iff {c c' e e' : Bool} :
    T.swap.HasPM t (T.swap.endSet e e' c c') ↔ T.HasPM t (T.endSet c c' e e') :=
  ⟨fun h ↦ h.swap, fun h ↦ h.swap⟩

theorem hasMult_swap_iff {lam : ℤˣ} : T.swap.HasMult t lam ↔ T.HasMult t lam := by
  refine forall_congr' fun i ↦ imp_congr T.mem_swap_α ?_
  rw [rkA_swap, rkB_swap, Nat.add_comm (T.rkB i)]
  exact Iff.rfl

/-! ## Ends -/

variable {c c' e e' : Bool}

theorem mem_endSet : a ∈ T.endSet c c' e e' ↔
    (a = .u 0 ∧ c = true) ∨ (a = .u (T.len - 1) ∧ c' = true) ∨
      (a = .v 0 ∧ e = true) ∨ (a = .v (T.len - 1) ∧ e' = true) := Iff.rfl

@[simp] theorem w_notMem_endSet {i : ι} : MV.w i ∉ T.endSet c c' e e' := by
  simp [mem_endSet]

theorem u_mem_endSet {j : ℕ} : MV.u j ∈ T.endSet c c' e e' ↔
    (j = 0 ∧ c = true) ∨ (j = T.len - 1 ∧ c' = true) := by
  simp [mem_endSet]

theorem v_mem_endSet {k : ℕ} : MV.v k ∈ T.endSet c c' e e' ↔
    (k = 0 ∧ e = true) ∨ (k = T.len - 1 ∧ e' = true) := by
  simp [mem_endSet]

@[simp] theorem endSet_false : T.endSet false false false false = ∅ := by
  ext a; simp [mem_endSet]

theorem endSet_subset_mverts (h : 1 ≤ T.len) : T.endSet c c' e e' ⊆ T.mverts t := by
  rintro a (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)
  · exact h
  · exact Nat.sub_lt h Nat.one_pos
  · exact h
  · exact Nat.sub_lt h Nat.one_pos

/-- For `m ≥ 2` the four ends are distinct. -/
theorem ends_nodup (h : 2 ≤ T.len) :
    ([.u 0, .u (T.len - 1), .v 0, .v (T.len - 1)] : List (MV ι)).Nodup := by
  have h1 : 0 ≠ T.len - 1 := by omega
  simp [h1]

theorem u_zero_ne_u_last (h : 2 ≤ T.len) : (MV.u 0 : MV ι) ≠ .u (T.len - 1) := fun e ↦ by
  have := MV.u.inj e; omega

theorem v_zero_ne_v_last (h : 2 ≤ T.len) : (MV.v 0 : MV ι) ≠ .v (T.len - 1) := fun e ↦ by
  have := MV.v.inj e; omega

/-! ## Dependence on `t` -/

/-- Only the bits of the labels matter. -/
theorem mAdj_congr {t' : ι → Bool} (h : ∀ i ∈ T.α, t i = t' i) :
    T.MAdj t a b ↔ T.MAdj t' a b := by
  have key : ∀ {t t' : ι → Bool}, (∀ i ∈ T.α, t i = t' i) → ∀ {a b}, T.MArc t a b →
      T.MArc t' a b := by
    intro t t' h a b hab
    cases hab with
    | rowA j h => exact .rowA j h
    | rowB k h => exact .rowB k h
    | spoke i hi ht => exact .spoke i hi (by rw [← h i hi, ht])
    | spokeA i hi ht => exact .spokeA i hi (by rw [← h i hi, ht])
    | spokeB i hi ht => exact .spokeB i hi (by rw [← h i hi, ht])
  exact ⟨Or.imp (key h) (key h), Or.imp (key fun i hi ↦ (h i hi).symm)
    (key fun i hi ↦ (h i hi).symm)⟩

theorem mverts_congr {t' : ι → Bool} (h : ∀ i ∈ T.α, t i = t' i) :
    T.mverts t = T.mverts t' := by
  ext a
  cases a with
  | u j => rfl
  | v k => rfl
  | w i => exact and_congr_right fun hi ↦ by rw [h i hi]

theorem hasPM_congr {t' : ι → Bool} (h : ∀ i ∈ T.α, t i = t' i) {Q : Set (MV ι)} :
    T.HasPM t Q ↔ T.HasPM t' Q := by
  simp only [HasPM, T.mverts_congr h, T.mAdj_congr h]

/-! ## The parity `t(J)` -/

omit [DecidableEq ι] in
@[simp] theorem not_tOdd_empty (t : ι → Bool) : ¬ tOdd t ∅ := by
  simp [tOdd]

omit [DecidableEq ι] in
@[simp] theorem tOdd_singleton (t : ι → Bool) (i : ι) : tOdd t {i} ↔ t i = true := by
  cases h : t i <;> simp [tOdd, Finset.filter_singleton, h]

omit [DecidableEq ι] in
theorem not_tOdd_iff {J : Finset ι} :
    ¬ tOdd t J ↔ Even (J.filter fun i ↦ t i = true).card := Nat.not_odd_iff_even

/-- `t(J ∪ J') = t(J) + t(J')` for disjoint sets. -/
theorem tOdd_union {J J' : Finset ι} (h : Disjoint J J') :
    tOdd t (J ∪ J') ↔ (tOdd t J ↔ ¬ tOdd t J') := by
  rw [not_tOdd_iff, tOdd, tOdd, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter h), Nat.odd_add]

theorem tOdd_insert {J : Finset ι} {i : ι} (h : i ∉ J) :
    tOdd t (insert i J) ↔ (t i = true ↔ ¬ tOdd t J) := by
  rw [Finset.insert_eq, tOdd_union (Finset.disjoint_singleton_left.mpr h), tOdd_singleton]

theorem tOdd_sdiff {J K : Finset ι} (h : J ⊆ K) :
    tOdd t (K \ J) ↔ (tOdd t K ↔ ¬ tOdd t J) := by
  have := tOdd_union (t := t) (Finset.sdiff_disjoint (s := J) (t := K))
  rw [Finset.sdiff_union_of_subset h] at this
  tauto

omit [DecidableEq ι] in
theorem tOdd_congr {t' : ι → Bool} {J : Finset ι} (h : ∀ i ∈ J, t i = t' i) :
    tOdd t J ↔ tOdd t' J := by
  rw [tOdd, tOdd, Finset.filter_congr fun i hi ↦ by rw [h i hi]]

end Strip
end SignedPermutationSnarks
end GraphPuzzles
