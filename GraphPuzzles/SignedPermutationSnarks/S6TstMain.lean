module

public import GraphPuzzles.SignedPermutationSnarks.S6TstRow

@[expose] public section

/-!
# Lemmas 6.4 and 6.5: normal quadruples, and currents from the matching tests
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Tst

variable {ι : Type} [DecidableEq ι]

/-! ## Lemma 6.4 -/

/-- The pair of a row of type `n`, reversed if `r = true`. -/
def pr (n r : Bool) : ZMod 5 × ZMod 5 := if r then (-S6hi n, -S6lo n) else (S6lo n, S6hi n)

theorem pr_exists : ∀ a c : ZMod 5, a ≠ 0 → a + c ≠ 0 → c ≠ 0 →
    ∃ n r : Bool, a = c * (pr n r).1 ∧ a + c = c * (pr n r).2 := by
  decide

/-- **Lemma 6.4.** -/
theorem s6NormalStatement (hSym : SymmetryStatement) : S6NormalStatement := by
  intro ι _ T h a a' b b' ⟨ha, ha', hb, hb', hne, hr⟩
  have hc : a' - a ≠ 0 := sub_ne_zero.mpr hne
  have h1 : sg 1 = 1 := by decide
  rw [h1, one_mul] at hr
  obtain ⟨nA, rA, e1, e2⟩ := pr_exists a (a' - a) ha (by simpa using ha') hc
  obtain ⟨nB, rB, e3, e4⟩ := pr_exists b (a' - a) hb (by rw [← hr]; simpa using hb') hc
  have e2 : a' = (a' - a) * (pr nA rA).2 := by rw [← e2]; ring
  have e4 : b' = (a' - a) * (pr nB rB).2 := by rw [← e4, ← hr]; ring
  have key : T.Extends (pr nA rA).1 (pr nA rA).2 (pr nB rB).1 (pr nB rB).2 := by
    obtain ⟨h1, h2, h3, h4⟩ := h nA nB
    have rrA : ∀ U : Strip ι, U.revA.revA = U := fun U ↦ by
      cases U; simp [Strip.revA]
    have rrB : ∀ U : Strip ι, U.revB.revB = U := fun U ↦ by
      cases U; simp [Strip.revB]
    cases rA <;> cases rB
    · exact h1
    · have := (hSym ι _ _ _ _ _ h3).2.2.1
      rwa [rrB] at this
    · have := (hSym ι _ _ _ _ _ h2).2.1
      rwa [rrA] at this
    · have := (hSym ι _ _ _ _ _ h4).2.2.1
      rw [rrB] at this
      have := (hSym ι _ _ _ _ _ this).2.1
      rwa [rrA] at this
  have := (hSym ι T _ _ _ _ key).1 _ hc
  rwa [← e1, ← e2, ← e3, ← e4] at this

/-! ## Lemma 6.5 -/

section Graph

variable (E : S6Test ι) (T : Strip ι) (s : ι)

theorem get_rkA {i : ι} (hi : i ∈ T.α) : T.α[T.rkA i]? = some i :=
  (getElem?_eq_some_iff_idxOf T.nodup).mpr ⟨hi, rfl⟩

theorem get_rkB {i : ι} (hi : i ∈ T.α) : T.β[T.rkB i]? = some i :=
  (getElem?_eq_some_iff_idxOf T.nodup_β).mpr ⟨T.perm.mem_iff.mp hi, rfl⟩

theorem ordA {i : ι} (hi : i ∈ T.α) : (E.rowA T).ord (T.rkA i) = decide (i ∉ E.om) :=
  ord_of_get (E.rowA T) (get_rkA T hi)

theorem ordB {i : ι} (hi : i ∈ T.α) : (E.rowB T).ord (T.rkB i) = decide (i ∉ E.om) :=
  ord_of_get (E.rowB T) (get_rkB T hi)

theorem lt_of_ord (R : S6Row ι) {j : ℕ} (h : R.ord j = true) : j < R.l.length := by
  by_contra h'
  simp [S6Row.ord, List.getElem?_eq_none (not_lt.mp h')] at h

theorem mem_u (j : ℕ) : MV.u j ∈ E.rest T s ↔
    (E.rowA T).ord j = true ∧ (E.rowA T).dAt s j = false := by
  have : (E.rowA T).ord j = true → j < T.len := lt_of_ord (E.rowA T)
  rw [S6Test.rest, Finset.mem_filter]
  simp only [S6Test.verts, S6Test.inD, Finset.mem_filter, Finset.mem_union,
    Finset.mem_image, Finset.mem_range, MV.u.injEq, reduceCtorEq, and_false, exists_false,
    or_false, exists_eq_right]
  tauto

theorem mem_v (j : ℕ) : MV.v j ∈ E.rest T s ↔
    (E.rowB T).ord j = true ∧ (E.rowB T).dAt s j = false := by
  have : (E.rowB T).ord j = true → j < T.len := fun h ↦ by
    have := lt_of_ord (E.rowB T) h
    rwa [Strip.len, T.perm.length_eq]
  rw [S6Test.rest, Finset.mem_filter]
  simp only [S6Test.verts, S6Test.inD, Finset.mem_filter, Finset.mem_union,
    Finset.mem_image, Finset.mem_range, MV.v.injEq, reduceCtorEq, and_false, exists_false,
    or_false, false_or, exists_eq_right]
  tauto

theorem mem_w (i : ι) : MV.w i ∈ E.rest T s ↔
    i ∈ T.α ∧ i ∉ E.om ∧ i ≠ s ∧ E.same T i = true := by
  rw [S6Test.rest, Finset.mem_filter]
  simp only [S6Test.verts, S6Test.inD, Finset.mem_filter, Finset.mem_union,
    Finset.mem_image, Finset.mem_sdiff, MV.w.injEq, reduceCtorEq, and_false, exists_false,
    false_or, exists_eq_right, Strip.labels, List.mem_toFinset]
  tauto

variable {E T s}

theorem adj_u {j : ℕ} {b : MV ι} (h : E.Adj T s (.u j) b) :
    (∃ j', b = .u j' ∧ (j' = j + 1 ∨ j = j' + 1)) ∨
      ∃ i ∈ T.α, i ≠ s ∧ T.rkA i = j ∧
        ((E.same T i = false ∧ b = .v (T.rkB i)) ∨ (E.same T i = true ∧ b = .w i)) := by
  rcases h with h | h <;> cases h
  · exact .inl ⟨_, rfl, .inl rfl⟩
  · exact .inr ⟨_, ‹_›, ‹_›, rfl, .inl ⟨‹_›, rfl⟩⟩
  · exact .inr ⟨_, ‹_›, ‹_›, rfl, .inr ⟨‹_›, rfl⟩⟩
  · exact .inl ⟨_, rfl, .inr rfl⟩

theorem adj_v {j : ℕ} {b : MV ι} (h : E.Adj T s (.v j) b) :
    (∃ j', b = .v j' ∧ (j' = j + 1 ∨ j = j' + 1)) ∨
      ∃ i ∈ T.α, i ≠ s ∧ T.rkB i = j ∧
        ((E.same T i = false ∧ b = .u (T.rkA i)) ∨ (E.same T i = true ∧ b = .w i)) := by
  rcases h with h | h <;> cases h
  · exact .inl ⟨_, rfl, .inl rfl⟩
  · exact .inl ⟨_, rfl, .inr rfl⟩
  · exact .inr ⟨_, ‹_›, ‹_›, rfl, .inl ⟨‹_›, rfl⟩⟩
  · exact .inr ⟨_, ‹_›, ‹_›, rfl, .inr ⟨‹_›, rfl⟩⟩

theorem adj_w {i : ι} {b : MV ι} (h : E.Adj T s (.w i) b) :
    b = .u (T.rkA i) ∨ b = .v (T.rkB i) := by
  rcases h with h | h <;> cases h
  · exact .inr rfl
  · exact .inl rfl

end Graph

theorem dAt_ne (R : S6Row ι) {s i : ι} {j : ℕ} (h : R.l[j]? = some i) (hi : i ≠ s) :
    R.dAt s j = R.selAt j := by
  simp [S6Row.dAt, h, hi]

/-- The value of `p` at an occurrence of `s` differs from its colour. -/
theorem at_s (R : S6Row ι) {s : ι} (hV : R.Valid s) {j : ℕ} (h : R.l[j]? = some s) {p : Bool}
    {C : Prop} (hp : p = true ↔ R.selAt j = true ∨ (R.dAt s j = false ∧ C))
    (hC : R.dAt s j = false → C) : R.col j ≠ p := by
  cases hc : R.col j
  · have hd : R.dAt s j = R.selAt j := by simp [S6Row.dAt, hc]
    cases hs : R.selAt j
    · have := hp.mpr (.inr ⟨by rw [hd, hs], hC (by rw [hd, hs])⟩)
      simp [this]
    · simp [hp.mpr (.inl hs)]
  · have hs := hV.atS j h hc
    have hd : R.dAt s j = true := by simp [S6Row.dAt, h, hc]
    have : p = false := by
      rw [← Bool.not_eq_true, hp]
      simp [hs, hd]
    simp [this]

/-- **Lemma 6.5.** -/
theorem s6TestStatement : S6TestStatement := by
  intro ι _ T s E hone hV hPM
  obtain ⟨f, hf⟩ := hPM
  obtain ⟨X, X_ne, X_out, X_inc⟩ := row_currents (E.rowA T) s hV.rA (fun j j' ↦ f (.u j) = .u j')
    (fun j a b h1 h2 ↦ by simpa using h1.symm.trans h2)
    (fun j j' ho hd h ↦ by
      obtain ⟨h1, h2, h3⟩ := hf _ ((mem_u E T s j).mpr ⟨ho, hd⟩)
      rw [h] at h1 h2 h3
      obtain ⟨h4, h5⟩ := (mem_u E T s j').mp h1
      refine ⟨?_, h4, h5, h3⟩
      rcases adj_u h2 with ⟨j'', h6, h7⟩ | ⟨i, -, -, -, ⟨-, h6⟩ | ⟨-, h6⟩⟩
      · obtain rfl : j' = j'' := by simpa using h6
        exact h7
      · simp at h6
      · simp at h6)
  obtain ⟨Y, Y_ne, Y_out, Y_inc⟩ := row_currents (E.rowB T) s hV.rB (fun j j' ↦ f (.v j) = .v j')
    (fun j a b h1 h2 ↦ by simpa using h1.symm.trans h2)
    (fun j j' ho hd h ↦ by
      obtain ⟨h1, h2, h3⟩ := hf _ ((mem_v E T s j).mpr ⟨ho, hd⟩)
      rw [h] at h1 h2 h3
      obtain ⟨h4, h5⟩ := (mem_v E T s j').mp h1
      refine ⟨?_, h4, h5, h3⟩
      rcases adj_v h2 with ⟨j'', h6, h7⟩ | ⟨i, -, -, -, ⟨-, h6⟩ | ⟨-, h6⟩⟩
      · obtain rfl : j' = j'' := by simpa using h6
        exact h7
      · simp at h6
      · simp at h6)
  have lenB : (E.rowB T).l.length = T.len := T.perm.length_eq.symm
  have one_ne : (1 : ZMod 5) ≠ 0 := by decide
  have neg_ne : (-1 : ZMod 5) ≠ 0 := by decide
  -- the two increments at every label
  have key : ∀ i ∈ T.α, X (T.rkA i + 1) - X (T.rkA i) ≠ 0 ∧
      Y (T.rkB i + 1) - Y (T.rkB i) = sg (T.ρ i) * (X (T.rkA i + 1) - X (T.rkA i)) := by
    intro i hi
    have gA : (E.rowA T).l[T.rkA i]? = some i := get_rkA T hi
    have gB : (E.rowB T).l[T.rkB i]? = some i := get_rkB T hi
    by_cases hom : i ∈ E.om
    · -- an omitted label
      have his : i ≠ s := fun h ↦ hV.s_ord (h ▸ hom)
      have oA : (E.rowA T).ord (T.rkA i) = false := by simp [ordA E T hi, hom]
      have oB : (E.rowB T).ord (T.rkB i) = false := by simp [ordB E T hi, hom]
      rw [X_out _ (by simp [S6Row.isInner, oA]), X_out _ (by simp [S6Row.isInner, oA]),
        Y_out _ (by simp [S6Row.isInner, oB]), Y_out _ (by simp [S6Row.isInner, oB]),
        hone.neg i hi his]
      obtain ⟨h1, h2⟩ := hV.T4 i hi hom
      refine ⟨sub_ne_zero.mpr h1, h2.trans ?_⟩
      have : sg (-1) = -1 := by decide
      rw [this, neg_one_mul]
      rfl
    have oA : (E.rowA T).ord (T.rkA i) = true := by simp [ordA E T hi, hom]
    have oB : (E.rowB T).ord (T.rkB i) = true := by simp [ordB E T hi, hom]
    obtain ⟨p, hp, iA⟩ := X_inc _ oA
    obtain ⟨q, hq, iB⟩ := Y_inc _ oB
    rw [iA, iB]
    refine ⟨by split_ifs <;> assumption, ?_⟩
    -- a vertex that is not covered along its row is covered along the spoke path
    have cA : (E.rowA T).dAt s (T.rkA i) = false → (∃ j', f (.u (T.rkA i)) = .u j') ∨
        (i ≠ s ∧ f (f (.u (T.rkA i))) = .u (T.rkA i) ∧ f (.u (T.rkA i)) ∈ E.rest T s ∧
          ((E.same T i = false ∧ f (.u (T.rkA i)) = .v (T.rkB i)) ∨
            (E.same T i = true ∧ f (.u (T.rkA i)) = .w i))) := by
      intro hd
      obtain ⟨h1, h2, h3⟩ := hf _ ((mem_u E T s _).mpr ⟨oA, hd⟩)
      rcases adj_u h2 with ⟨j', h4, -⟩ | ⟨i', hi', h4, h5, h6⟩
      · exact .inl ⟨j', h4⟩
      · obtain rfl := (T.rkA_inj hi' hi).mp h5
        exact .inr ⟨h4, h3, h1, h6⟩
    have cB : (E.rowB T).dAt s (T.rkB i) = false → (∃ j', f (.v (T.rkB i)) = .v j') ∨
        (i ≠ s ∧ f (f (.v (T.rkB i))) = .v (T.rkB i) ∧ f (.v (T.rkB i)) ∈ E.rest T s ∧
          ((E.same T i = false ∧ f (.v (T.rkB i)) = .u (T.rkA i)) ∨
            (E.same T i = true ∧ f (.v (T.rkB i)) = .w i))) := by
      intro hd
      obtain ⟨h1, h2, h3⟩ := hf _ ((mem_v E T s _).mpr ⟨oB, hd⟩)
      rcases adj_v h2 with ⟨j', h4, -⟩ | ⟨i', hi', h4, h5, h6⟩
      · exact .inl ⟨j', h4⟩
      · obtain rfl := (T.rkB_inj hi' hi).mp h5
        exact .inr ⟨h4, h3, h1, h6⟩
    by_cases his : i = s
    · subst his
      have nA := at_s (E.rowA T) hV.rA gA hp
        (fun hd ↦ (cA hd).resolve_right fun h ↦ h.1 rfl)
      have nB := at_s (E.rowB T) hV.rB gB hq
        (fun hd ↦ (cB hd).resolve_right fun h ↦ h.1 rfl)
      simp only [nA, nB, ↓reduceIte, hone.one]
      decide
    rw [dAt_ne _ gA his] at hp cA
    rw [dAt_ne _ gB his] at hq cB
    -- the numbers `p` at the two occurrences
    have pq : p = q ↔ E.same T i = false := by
      cases hpv : p <;> cases hqv : q
      · -- both on the spoke path
        have sA : (E.rowA T).selAt (T.rkA i) = false := by
          by_contra h; simp [hp.mpr (.inl (by simpa using h))] at hpv
        have sB : (E.rowB T).selAt (T.rkB i) = false := by
          by_contra h; simp [hq.mpr (.inl (by simpa using h))] at hqv
        rcases cA sA with h | ⟨-, h1, -, ⟨h2, -⟩ | ⟨h2, h3⟩⟩
        · simp [hp.mpr (.inr ⟨sA, h⟩)] at hpv
        · simp [h2]
        rcases cB sB with h | ⟨-, h4, -, ⟨h5, -⟩ | ⟨-, h5⟩⟩
        · simp [hq.mpr (.inr ⟨sB, h⟩)] at hqv
        · simp [h2] at h5
        · rw [h3] at h1
          rw [h5, h1] at h4
          simp at h4
      · -- the second occurrence is covered along its row
        have sA : (E.rowA T).selAt (T.rkA i) = false := by
          by_contra h; simp [hp.mpr (.inl (by simpa using h))] at hpv
        rcases cA sA with h | ⟨-, h1, h0, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
        · simp [hp.mpr (.inr ⟨sA, h⟩)] at hpv
        · rw [h3] at h1 h0
          rcases hq.mp hqv with h | ⟨-, j', h⟩
          · have := ((mem_v E T s _).mp h0).2
            simp [dAt_ne _ gB his, h] at this
          · simp [h] at h1
        · simp [h2]
      · have sB : (E.rowB T).selAt (T.rkB i) = false := by
          by_contra h; simp [hq.mpr (.inl (by simpa using h))] at hqv
        rcases cB sB with h | ⟨-, h1, h0, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
        · simp [hq.mpr (.inr ⟨sB, h⟩)] at hqv
        · rw [h3] at h1 h0
          rcases hp.mp hpv with h | ⟨-, j', h⟩
          · have := ((mem_u E T s _).mp h0).2
            simp [dAt_ne _ gA his, h] at this
          · simp [h] at h1
        · simp [h2]
      · -- both covered along the rows: there is no vertex `w i`
        simp only [true_iff]
        by_contra hs
        have hw := (mem_w E T s i).mpr ⟨hi, hom, his, by simpa using hs⟩
        obtain ⟨h1, h2, h3⟩ := hf _ hw
        rcases adj_w h2 with h | h
        · rw [h] at h1 h3
          rcases hp.mp hpv with h' | ⟨-, j', h'⟩
          · have := ((mem_u E T s _).mp h1).2
            simp [dAt_ne _ gA his, h'] at this
          · simp [h'] at h3
        · rw [h] at h1 h3
          rcases hq.mp hqv with h' | ⟨-, j', h'⟩
          · have := ((mem_v E T s _).mp h1).2
            simp [dAt_ne _ gB his, h'] at this
          · simp [h'] at h3
    rw [hone.neg i hi his]
    unfold S6Test.same at pq
    clear hp hq iA iB cA cB
    generalize (E.rowA T).col (T.rkA i) = c at *
    generalize (E.rowB T).col (T.rkB i) = c' at *
    revert pq
    revert p q c c'
    decide
  have oA : (E.rowA T).isInner T.len = false := by
    have : (E.rowA T).ord T.len = false := ord_len (E.rowA T)
    simp [S6Row.isInner, this]
  have oB : (E.rowB T).isInner T.len = false := by
    have := ord_len (E.rowB T)
    rw [lenB] at this
    simp [S6Row.isInner, this]
  exact ⟨X, Y, ⟨X_ne, fun k hk ↦ Y_ne k (lenB ▸ hk), fun i hi ↦ (key i hi).2,
    fun i hi ↦ sub_ne_zero.mp (key i hi).1⟩, X_out 0 (by simp [S6Row.isInner]), X_out _ oA,
    Y_out 0 (by simp [S6Row.isInner]), Y_out _ oB⟩

end S6Tst
end SignedPermutationSnarks
end GraphPuzzles
