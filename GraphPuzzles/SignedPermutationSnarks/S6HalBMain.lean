module

public import GraphPuzzles.SignedPermutationSnarks.S6HalBRow

@[expose] public section

/-!
# Lemma 6.6: the payments

From a set `Y` that violates Hall's condition we take `X = Y ∪ N(Y) ∪ D₀` and let `ζ` be the
indicator function of `X` on the row vertices.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6HalB

variable {ι : Type} [DecidableEq ι] (T : Strip ι) (s : ι) (E : S6Test ι) (Y : Finset (MV ι))

/-- The set `D₀`: the vertices of `D` of colour `0`. -/
def D0 : Finset (MV ι) :=
  (E.verts T s).filter fun a ↦ E.inD T s a = true ∧ E.vcol T a = false

/-- The set `X = Y ∪ N(Y) ∪ D₀`. -/
noncomputable def X : Finset (MV ι) := Y ∪ E.nbrs T s Y ∪ D0 T s E

/-- The signed indicator of `X`. -/
noncomputable def sX (a : MV ι) : ℤ := wt (E.vcol T a) (decide (a ∈ X T s E Y))

theorem mem_nbrs {a : MV ι} :
    a ∈ E.nbrs T s Y ↔ a ∈ E.rest T s ∧ ∃ y ∈ Y, E.Adj T s y a := by
  simp only [S6Test.nbrs, Finset.mem_filter]

theorem mem_verts_u {j : ℕ} : MV.u j ∈ E.verts T s ↔ (E.rowA T).ord j = true := by
  have := @ord_lt _ _ (E.rowA T) j
  simp only [S6Test.verts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, MV.u.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false,
    or_false]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨this h, h⟩⟩

theorem mem_verts_v {j : ℕ} : MV.v j ∈ E.verts T s ↔ (E.rowB T).ord j = true := by
  have := @ord_lt _ _ (E.rowB T) j
  simp only [S6Test.verts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, MV.v.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false,
    or_false, false_or]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [← T.length_β]; exact this h, h⟩⟩

theorem mem_verts_w {i : ι} : MV.w i ∈ E.verts T s ↔
    (i ∈ T.α ∧ i ∉ E.om) ∧ i ≠ s ∧ E.same T i = true := by
  simp [S6Test.verts]

theorem ordA {i : ι} (hi : i ∈ T.α) (ho : i ∉ E.om) : (E.rowA T).ord (T.rkA i) = true :=
  ord_idxOf (E.rowA T) hi ho

theorem ordB {i : ι} (hi : i ∈ T.α) (ho : i ∉ E.om) : (E.rowB T).ord (T.rkB i) = true :=
  ord_idxOf (E.rowB T) (T.perm.mem_iff.mp hi) ho

/-- Every edge of `H` joins two vertices of `H` of different colours. -/
theorem arc_facts {a b : MV ι} (h : E.Arc T s a b) :
    a ∈ E.verts T s ∧ b ∈ E.verts T s ∧ E.vcol T b = !E.vcol T a := by
  cases h with
  | rowA j h1 h2 => exact ⟨(mem_verts_u T s E).mpr h1, (mem_verts_u T s E).mpr h2, col_succ _ h1⟩
  | rowB j h1 h2 => exact ⟨(mem_verts_v T s E).mpr h1, (mem_verts_v T s E).mpr h2, col_succ _ h1⟩
  | spoke i h1 h2 h3 h4 =>
    refine ⟨(mem_verts_u T s E).mpr (ordA T E h1 h2), (mem_verts_v T s E).mpr (ordB T E h1 h2), ?_⟩
    simp only [S6Test.same] at h4
    simp only [S6Test.vcol]
    revert h4
    generalize (E.rowA T).col (T.rkA i) = c
    generalize (E.rowB T).col (T.rkB i) = c'
    revert c c'; decide
  | spokeA i h1 h2 h3 h4 =>
    exact ⟨(mem_verts_u T s E).mpr (ordA T E h1 h2), (mem_verts_w T s E).mpr ⟨⟨h1, h2⟩, h3, h4⟩,
      rfl⟩
  | spokeB i h1 h2 h3 h4 =>
    refine ⟨(mem_verts_w T s E).mpr ⟨⟨h1, h2⟩, h3, h4⟩, (mem_verts_v T s E).mpr (ordB T E h1 h2),
      ?_⟩
    simp only [S6Test.same] at h4
    simp only [S6Test.vcol]
    revert h4
    generalize (E.rowA T).col (T.rkA i) = c
    generalize (E.rowB T).col (T.rkB i) = c'
    revert c c'; decide

theorem adj_facts {a b : MV ι} (h : E.Adj T s a b) :
    a ∈ E.verts T s ∧ b ∈ E.verts T s ∧ E.vcol T b = !E.vcol T a := by
  rcases h with h | h
  · exact arc_facts T s E h
  · obtain ⟨h1, h2, h3⟩ := arc_facts T s E h
    exact ⟨h2, h1, by rw [h3, Bool.not_not]⟩

variable {T s E Y}

theorem nbrs_col (hY : E.HallSet T s Y) {a : MV ι} (h : a ∈ E.nbrs T s Y) :
    E.vcol T a = false := by
  obtain ⟨-, y, hy, h2⟩ := (mem_nbrs T s E Y).mp h
  rw [(adj_facts T s E h2).2.2, hY.2.1 y hy]; rfl

/-- The vertices of colour `1` in `X` are those of `Y`. -/
theorem mem_X_iff_of_col (hY : E.HallSet T s Y) {a : MV ι} (hc : E.vcol T a = true) :
    a ∈ X T s E Y ↔ a ∈ Y := by
  simp only [X, D0, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((h | h) | h)
    · exact h
    · rw [nbrs_col hY h] at hc; cases hc
    · rw [h.2.2] at hc; cases hc
  · exact fun h ↦ Or.inl (Or.inl h)

/-- All neighbours of a vertex of `Y` lie in `X`. -/
theorem mem_X_of_adj (hY : E.HallSet T s Y) {a b : MV ι} (ha : a ∈ Y) (h : E.Adj T s a b) :
    b ∈ X T s E Y := by
  obtain ⟨-, h2, h3⟩ := adj_facts T s E h
  rw [hY.2.1 a ha] at h3
  simp only [X, Finset.mem_union]
  by_cases hD : E.inD T s b = true
  · exact Or.inr (Finset.mem_filter.mpr ⟨h2, hD, h3⟩)
  · exact Or.inl (Or.inr ((mem_nbrs T s E Y).mpr
      ⟨Finset.mem_filter.mpr ⟨h2, by simpa using hD⟩, a, ha, h⟩))

/-- An edge contributes `1` if it belongs to the boundary of `X`, and `0` otherwise. -/
theorem edge_eq (hY : E.HallSet T s Y) {a b : MV ι} (h : E.Adj T s a b) :
    sX T s E Y a + sX T s E Y b =
      if decide (a ∈ X T s E Y) ≠ decide (b ∈ X T s E Y) then 1 else 0 := by
  have main : ∀ {a b : MV ι}, E.Adj T s a b → E.vcol T a = true →
      sX T s E Y a + sX T s E Y b =
        if decide (a ∈ X T s E Y) ≠ decide (b ∈ X T s E Y) then 1 else 0 := by
    intro a b h hc
    have h3 := (adj_facts T s E h).2.2
    rw [hc] at h3
    by_cases ha : a ∈ X T s E Y
    · have hb := mem_X_of_adj hY ((mem_X_iff_of_col hY hc).mp ha) h
      simp [sX, wt, hc, h3, ha, hb]
    · by_cases hb : b ∈ X T s E Y <;> simp [sX, wt, h3, ha, hb]
  by_cases hc : E.vcol T a = true
  · exact main h hc
  · have h' : E.Adj T s b a := Or.symm h
    have hc' : E.vcol T b = true := by
      rw [(adj_facts T s E h).2.2]; simpa using hc
    rw [add_comm, main h' hc']
    simp only [ne_comm]

/-- A vertex of `D` is in `X` if and only if it has colour `0`. -/
theorem mem_X_of_inD (hY : E.HallSet T s Y) {a : MV ι} (hv : a ∈ E.verts T s)
    (hD : E.inD T s a = true) : decide (a ∈ X T s E Y) = !E.vcol T a := by
  by_cases hc : E.vcol T a = true
  · have : a ∉ X T s E Y := by
      rw [mem_X_iff_of_col hY hc]
      intro h
      have := (Finset.mem_filter.mp (hY.1 h)).2
      rw [hD] at this; cases this
    simp [this, hc]
  · have hc' : E.vcol T a = false := by simpa using hc
    have : a ∈ X T s E Y :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hD, hc'⟩)
    simp [this, hc']

theorem card_D0_le : (D0 T s E).card ≤ (E.rowA T).q0 + (E.rowB T).q0 := by
  refine le_trans (Finset.card_le_card (t :=
    (((Finset.range (E.rowA T).l.length).filter fun j ↦
      (E.rowA T).selAt j = true ∧ (E.rowA T).col j = false).image MV.u) ∪
    (((Finset.range (E.rowB T).l.length).filter fun j ↦
      (E.rowB T).selAt j = true ∧ (E.rowB T).col j = false).image MV.v)) ?_) ?_
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ha
    cases a with
    | u j =>
      simp only [S6Test.vcol] at h3
      simp only [S6Test.inD, S6Row.dAt, h3, Bool.and_false, Bool.or_false] at h2
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ord_lt _ ((mem_verts_u T s E).mp h1)), h2, h3⟩))
    | v j =>
      simp only [S6Test.vcol] at h3
      simp only [S6Test.inD, S6Row.dAt, h3, Bool.and_false, Bool.or_false] at h2
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ord_lt _ ((mem_verts_v T s E).mp h1)), h2, h3⟩))
    | w i => simp [S6Test.inD] at h2
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (card_selAt_le _)
    · exact Finset.card_image_le.trans (card_selAt_le _)

/-- `|X₀| - |Y| ≤ q₀ - 1`. -/
theorem sum_sX_le (hY : E.HallSet T s Y) : ∑ a ∈ E.verts T s, sX T s E Y a ≤
    ((E.rowA T).q0 + (E.rowB T).q0 : ℕ) - 1 := by
  have hpt : ∀ a ∈ E.verts T s, sX T s E Y a ≤ (if a ∈ E.nbrs T s Y then 1 else 0) +
      (if a ∈ D0 T s E then 1 else 0) - (if a ∈ Y then 1 else 0) := by
    intro a _
    by_cases hc : E.vcol T a = true
    · have h1 : a ∉ E.nbrs T s Y := fun h ↦ by rw [nbrs_col hY h] at hc; cases hc
      have h2 : a ∉ D0 T s E := fun h ↦ by
        rw [(Finset.mem_filter.mp h).2.2] at hc; cases hc
      have h3 := mem_X_iff_of_col hY hc
      by_cases h4 : a ∈ Y <;> simp [sX, wt, hc, h1, h2, h3, h4]
    · have h1 : a ∉ Y := fun h ↦ hc (hY.2.1 a h)
      by_cases h2 : a ∈ E.nbrs T s Y <;> by_cases h3 : a ∈ D0 T s E <;>
        simp [sX, wt, hc, h1, h2, h3, X]
  have hsub : ∀ Z : Finset (MV ι), Z ⊆ E.verts T s →
      ∑ a ∈ E.verts T s, (if a ∈ Z then (1 : ℤ) else 0) = Z.card := by
    intro Z hZ
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hZ]
    simp
  have h := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsub, hsub, hsub] at h
  · have h1 := hY.2.2
    have h2 := card_D0_le (T := T) (s := s) (E := E)
    push_cast at *
    omega
  · exact fun a ha ↦ (Finset.mem_filter.mp (hY.1 ha)).1
  · exact Finset.filter_subset _ _
  · exact fun a ha ↦ (Finset.mem_filter.mp ((mem_nbrs T s E Y).mp ha).1).1

/-- The sum over the vertices of `H`, by ordinary labels. -/
theorem sum_verts (F : MV ι → ℤ) : ∑ a ∈ E.verts T s, F a =
    (∑ i ∈ T.labels \ E.om, F (.u (T.rkA i))) + (∑ i ∈ T.labels \ E.om, F (.v (T.rkB i))) +
      ∑ i ∈ T.labels \ E.om, if i ≠ s ∧ E.same T i = true then F (.w i) else 0 := by
  have hA := sum_ord (E.rowA T) T.nodup fun j ↦ F (.u j)
  have hB := sum_ord (E.rowB T) (T.perm.nodup_iff.mp T.nodup) fun j ↦ F (.v j)
  have hlB : (E.rowB T).l.toFinset = T.labels := T.toFinset_β
  have hlen : (E.rowB T).l.length = T.len := T.length_β
  rw [hlB, hlen] at hB
  unfold S6Test.verts
  rw [Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_image,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  · exact congrArg₂ _ (congrArg₂ _ hA hB) rfl
  · intro a _ b _ h; exact MV.w.inj h
  · intro a _ b _ h; exact MV.v.inj h
  · intro a _ b _ h; exact MV.u.inj h
  · rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k, -, h⟩ := Finset.mem_image.mp h2
    cases h
  · rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h | h <;> obtain ⟨j, -, h⟩ := Finset.mem_image.mp h <;>
      cases h

variable (T s E Y)

/-- The function `ζ` on the first row. -/
noncomputable def zA (i : ι) : Bool := decide (MV.u (T.rkA i) ∈ X T s E Y)

/-- The function `ζ` on the second row. -/
noncomputable def zB (i : ι) : Bool := decide (MV.v (T.rkB i) ∈ X T s E Y)

variable {T s E Y}

theorem valA {j : ℕ} (h : (E.rowA T).ord j = true) :
    (E.rowA T).valAt (zA T s E Y) j = decide (MV.u j ∈ X T s E Y) := by
  obtain ⟨i, h1, -⟩ := exists_of_ord _ h
  have h2 : T.rkA i = j := T.rkA_eq_of_getElem? h1
  simp [S6Row.valAt, h1, zA, h2]

theorem valB {j : ℕ} (h : (E.rowB T).ord j = true) :
    (E.rowB T).valAt (zB T s E Y) j = decide (MV.v j ∈ X T s E Y) := by
  obtain ⟨i, h1, -⟩ := exists_of_ord _ h
  have h2 : T.rkB i = j := T.swap.rkA_eq_of_getElem? h1
  simp [S6Row.valAt, h1, zB, h2]

/-- The vertex of a selected tip is an ordinary row vertex in `D`. -/
theorem sel_facts (R : S6Row ι) {g : ℕ} (h : R.sel g = true) :
    R.ord (R.tipRank g) = true ∧ R.selAt (R.tipRank g) = true ∧
      R.pref g = !R.col (R.tipRank g) := by
  simp only [S6Row.sel, S6Row.isTip, Bool.and_eq_true, Bool.or_eq_true] at h
  have hp : R.pref g = !R.col (R.tipRank g) := by simp [S6Row.pref, S6Row.tipCol, h.2]
  by_cases hi : R.isInit g = true
  · have hr : R.tipRank g = g := by simp [S6Row.tipRank, hi]
    refine ⟨?_, ?_, hp⟩
    · rw [hr]; simp only [S6Row.isInit, Bool.and_eq_true] at hi; exact hi.1
    · rw [hr]; simp [S6Row.selAt, hi, h.2]
  · have hf : R.isFin g = true := h.1.resolve_left hi
    have hr : R.tipRank g = g - 1 := by simp [S6Row.tipRank, hi]
    have hf' := hf
    simp only [S6Row.isFin, Bool.and_eq_true, decide_eq_true_eq] at hf'
    refine ⟨?_, ?_, hp⟩
    · rw [hr]; exact hf'.1.2
    · rw [hr]; simp [S6Row.selAt, Nat.sub_add_cancel hf'.1.1, hf, h.2]

theorem z1A (hY : E.HallSet T s Y) (g : ℕ) (h : (E.rowA T).sel g = true) :
    (E.rowA T).valAt (zA T s E Y) ((E.rowA T).tipRank g) = (E.rowA T).pref g := by
  obtain ⟨h1, h2, h3⟩ := sel_facts _ h
  rw [valA h1, h3]
  exact mem_X_of_inD hY ((mem_verts_u T s E).mpr h1) (by simp [S6Test.inD, S6Row.dAt, h2])

theorem z1B (hY : E.HallSet T s Y) (g : ℕ) (h : (E.rowB T).sel g = true) :
    (E.rowB T).valAt (zB T s E Y) ((E.rowB T).tipRank g) = (E.rowB T).pref g := by
  obtain ⟨h1, h2, h3⟩ := sel_facts _ h
  rw [valB h1, h3]
  exact mem_X_of_inD hY ((mem_verts_v T s E).mpr h1) (by simp [S6Test.inD, S6Row.dAt, h2])

theorem costA (hY : E.HallSet T s Y) :
    ((E.rowA T).rowCost (zA T s E Y) : ℤ) + (E.rowA T).q0 =
      2 * (∑ i ∈ T.labels \ E.om, sX T s E Y (.u (T.rkA i))) + (E.rowA T).f1 -
        (E.rowA T).q1 := by
  rw [rowCost_eq (E.rowA T) (zA T s E Y)]
  · have h := sum_ord (E.rowA T) T.nodup fun j ↦ sX T s E Y (.u j)
    have h' : (∑ j ∈ Finset.range (E.rowA T).l.length, if (E.rowA T).ord j = true then
        wt ((E.rowA T).col j) ((E.rowA T).valAt (zA T s E Y) j) else 0) =
        ∑ i ∈ T.labels \ E.om, sX T s E Y (.u (T.rkA i)) := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
      split_ifs with hj
      · rw [valA hj]; rfl
      · rfl
    rw [h']
  · intro j h1 h2
    rw [valA h1, valA h2]
    exact edge_eq hY (Or.inl (.rowA j h1 h2))
  · exact fun g _ h ↦ z1A hY g h

theorem costB (hY : E.HallSet T s Y) :
    ((E.rowB T).rowCost (zB T s E Y) : ℤ) + (E.rowB T).q0 =
      2 * (∑ i ∈ T.labels \ E.om, sX T s E Y (.v (T.rkB i))) + (E.rowB T).f1 -
        (E.rowB T).q1 := by
  rw [rowCost_eq (E.rowB T) (zB T s E Y)]
  · have h := sum_ord (E.rowB T) (T.perm.nodup_iff.mp T.nodup) fun j ↦ sX T s E Y (.v j)
    have hlB : (E.rowB T).l.toFinset = T.labels := T.toFinset_β
    rw [hlB] at h
    have h' : (∑ j ∈ Finset.range (E.rowB T).l.length, if (E.rowB T).ord j = true then
        wt ((E.rowB T).col j) ((E.rowB T).valAt (zB T s E Y) j) else 0) =
        ∑ i ∈ T.labels \ E.om, sX T s E Y (.v (T.rkB i)) := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
      split_ifs with hj
      · rw [valB hj]; rfl
      · rfl
    rw [h']
  · intro j h1 h2
    rw [valB h1, valB h2]
    exact edge_eq hY (Or.inl (.rowB j h1 h2))
  · exact fun g _ h ↦ z1B hY g h

/-- The spoke path of a label that disagrees has an edge in the boundary of `X`. -/
theorem spoke_le (hY : E.HallSet T s Y) {i : ι} (hi : i ∈ T.α) (ho : i ∉ E.om) (hs : i ≠ s) :
    (if zA T s E Y i ≠ zB T s E Y i then 1 else 0 : ℤ) ≤
      sX T s E Y (.u (T.rkA i)) + sX T s E Y (.v (T.rkB i)) +
        2 * (if i ≠ s ∧ E.same T i = true then sX T s E Y (.w i) else 0) := by
  by_cases h : E.same T i = true
  · have h1 := edge_eq hY (Or.inl (.spokeA i hi ho hs h))
    have h2 := edge_eq hY (Or.inl (.spokeB i hi ho hs h))
    have h3 : ∀ a b c : Bool, (if a ≠ b then 1 else 0 : ℤ) ≤
        (if a ≠ c then 1 else 0) + if c ≠ b then 1 else 0 := by decide
    have h4 := h3 (zA T s E Y i) (zB T s E Y i) (decide (MV.w i ∈ X T s E Y))
    unfold zA zB at h4 ⊢
    rw [← h1, ← h2] at h4
    simp only [hs, h, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h4 ⊢
    linarith
  · have h1 := edge_eq hY (Or.inl (.spoke i hi ho hs (by simpa using h)))
    simp only [h, and_false, ↓reduceIte, mul_zero, add_zero, Bool.false_eq_true]
    exact h1.symm.le

/-- An occurrence of `s` is in `X` only if it has colour `0`. -/
theorem s_eqA (hY : E.HallSet T s Y) (hs : s ∈ T.α) (ho : s ∉ E.om) :
    sX T s E Y (.u (T.rkA s)) = ((zA T s E Y s).toNat : ℤ) := by
  by_cases hc : (E.rowA T).col (T.rkA s) = true
  · have h1 : (E.rowA T).l[T.rkA s]? = some s := T.getElem?_rkA hs
    have := mem_X_of_inD hY ((mem_verts_u T s E).mpr (ordA T E hs ho))
      (by simp [S6Test.inD, S6Row.dAt, h1, hc])
    simp only [S6Test.vcol, hc] at this
    simp [sX, zA, this, wt]
  · by_cases hX : MV.u (T.rkA s) ∈ X T s E Y <;> simp [sX, zA, wt, S6Test.vcol, hc, hX]

theorem s_eqB (hY : E.HallSet T s Y) (hs : s ∈ T.α) (ho : s ∉ E.om) :
    sX T s E Y (.v (T.rkB s)) = ((zB T s E Y s).toNat : ℤ) := by
  by_cases hc : (E.rowB T).col (T.rkB s) = true
  · have h1 : (E.rowB T).l[T.rkB s]? = some s := T.swap.getElem?_rkA (T.perm.mem_iff.mp hs)
    have := mem_X_of_inD hY ((mem_verts_v T s E).mpr (ordB T E hs ho))
      (by simp [S6Test.inD, S6Row.dAt, h1, hc])
    simp only [S6Test.vcol, hc] at this
    simp [sX, zB, this, wt]
  · by_cases hX : MV.v (T.rkB s) ∈ X T s E Y <;> simp [sX, zB, wt, S6Test.vcol, hc, hX]

/-- The payments of the ordinary labels are at most the weight of the spoke paths. -/
theorem pay_le (hY : E.HallSet T s Y) (hs : s ∈ T.α) (ho : s ∉ E.om) :
    (T.S6pay E.om s (zA T s E Y) (zB T s E Y) : ℤ) ≤
      2 * ∑ i ∈ T.labels \ E.om, (sX T s E Y (.u (T.rkA i)) + sX T s E Y (.v (T.rkB i)) +
        2 * (if i ≠ s ∧ E.same T i = true then sX T s E Y (.w i) else 0)) := by
  have hmem : s ∈ T.labels \ E.om := by simp [hs, ho]
  have hc : (((T.labels \ E.om).filter fun i ↦
      i ≠ s ∧ zA T s E Y i ≠ zB T s E Y i).card : ℤ) =
      ∑ i ∈ (T.labels \ E.om).erase s, if zA T s E Y i ≠ zB T s E Y i then 1 else 0 := by
    rw [Finset.card_filter, ← Finset.sum_erase_add _ _ hmem]
    push_cast
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  have hle := Finset.sum_le_sum fun i (hi : i ∈ (T.labels \ E.om).erase s) ↦ by
    have h1 := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)
    exact spoke_le hY (T.mem_labels.mp h1.1) h1.2 (Finset.ne_of_mem_erase hi)
  rw [← Finset.sum_erase_add _ _ hmem, s_eqA hY hs ho, s_eqB hY hs ho]
  unfold Strip.S6pay
  push_cast
  rw [hc]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hle ⊢
  linarith

/-- **Lemma 6.6**, second half. -/
theorem s6HallPayStatement : S6HallPayStatement := by
  intro ι _ T s E Y h1 hV hY
  refine ⟨zA T s E Y, zB T s E Y, fun g _ h ↦ z1A hY g h, fun g _ h ↦ z1B hY g h, ?_⟩
  have hA := costA hY
  have hB := costB hY
  have hP := pay_le hY h1.mem hV.s_ord
  have hS := sum_sX_le hY
  rw [sum_verts] at hS
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hP
  unfold S6Test.K
  push_cast at *
  linarith

/-- **Lemma 6.6.** -/
theorem s6HallStatement (hSet : S6HallSetStatement) : S6HallStatement := by
  intro ι _ T s E h1 hV hb hM
  obtain ⟨Y, hY⟩ := hSet ι T s E h1 hV hb hM
  exact s6HallPayStatement ι T s E Y h1 hV hY

end S6HalB
end SignedPermutationSnarks
end GraphPuzzles
