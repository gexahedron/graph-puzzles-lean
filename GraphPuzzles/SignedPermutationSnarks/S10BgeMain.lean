module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 10: the labels of the `B`-runs as arcs of `C_B`

`s10BGeoStatement`: equation (81) and the `B`-side geometry used in Cases 1 to 4 of Lemma 10.6.
The circuit `C_B` is read from `r` or `x`: it is `r, E` in a test at a label, and
`x, E, y, F reversed` or `x, F, y, E reversed` in a test at an edge (`BRow`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Bge

variable {ι : Type} [DecidableEq ι]

/-! ## Cyclic orders read from a label -/

theorem cons_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hk : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr h
  have h2 : l.rotate (l.idxOf r) = r :: (l.drop (l.idxOf r + 1) ++ l.take (l.idxOf r)) := by
    rw [List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk]
    simp
  rw [labelsAfter, h2, List.tail_cons]

theorem isRotated_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) : l ~r r :: labelsAfter l r :=
  ⟨l.idxOf r, (cons_labelsAfter h).symm⟩

/-- Two consecutive entries of a rotation of `l` are neighbours in the cyclic order `l`. -/
theorem next_prev_of_split {l a b : List ι} {i j : ι} (hl : l.Nodup)
    (h : l ~r a ++ i :: j :: b) : cycNext l i = j ∧ cycPrev l j = i := by
  obtain ⟨r, hr⟩ := h
  have hlen : l.length = a.length + (b.length + 2) := by
    have := congrArg List.length hr
    simpa using this
  have h1 : l[(a.length + r) % l.length]? = some i := by
    rw [← List.getElem?_rotate (by omega), hr]; simp
  have h2 : l[(a.length + r + 1) % l.length]? = some j := by
    rw [show a.length + r + 1 = a.length + 1 + r by omega,
      ← List.getElem?_rotate (by omega), hr]
    simp
  have e1 := idxOf_eq_of_getElem? hl h1
  have e2 := idxOf_eq_of_getElem? hl h2
  have hq : (a.length + r) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hs : (a.length + r + 1) % l.length = ((a.length + r) % l.length + 1) % l.length := by simp
  constructor
  · rw [cycNext, e1, ← hs, List.getD_eq_getElem?_getD, h2]; rfl
  · have : ((a.length + r + 1) % l.length + l.length - 1) % l.length
        = (a.length + r) % l.length := by
      rw [hs]
      rcases Nat.lt_or_ge ((a.length + r) % l.length + 1) l.length with h | h
      · rw [Nat.mod_eq_of_lt h, show (a.length + r) % l.length + 1 + l.length - 1
          = (a.length + r) % l.length + l.length by omega, Nat.add_mod_right, Nat.mod_mod]
      · rw [show (a.length + r) % l.length + 1 = l.length by omega, Nat.mod_self,
          show 0 + l.length - 1 = (a.length + r) % l.length by omega, Nat.mod_mod]
    rw [cycPrev, e2, this, List.getD_eq_getElem?_getD, h1]; rfl

/-- A proper infix of a rotation is an arc. -/
theorem isCycArc_of_infix {l a P c : List ι} (hl : l.Nodup) (h : l ~r a ++ P ++ c) (ha : a ≠ [])
    (hP : P ≠ []) : Strip.IsCycArc l P.toFinset := by
  have hnd : (a ++ P ++ c).Nodup := h.perm.nodup_iff.mp hl
  have hPn : P.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hlen := h.perm.length_eq
  have hap := List.length_pos_iff.mpr ha
  simp only [List.length_append] at hlen
  rw [Strip.isCycArc_iff_isRotated, List.toFinset_card_of_nodup hPn]
  refine ⟨(List.exists_mem_of_ne_nil P hP).imp fun _ h ↦ List.mem_toFinset.mpr h, by omega, P ++ (c ++ a), h.trans ?_, by simp⟩
  rw [List.append_assoc, ← List.append_assoc P c a]
  exact List.isRotated_append

/-- Two infixes of a rotation, separated by labels on both sides, are two runs. -/
theorem runs_two (hTwo : S10TwoArcsStatement) {l a P b P' c : List ι} (hl : l.Nodup)
    (h : l ~r a ++ P ++ b ++ P' ++ c) (ha : a ≠ []) (hP : P ≠ []) (hb : b ≠ []) (hP' : P' ≠ []) :
    S10runs l (P.toFinset ∪ P'.toFinset) = 2 := by
  have hnd : (a ++ P ++ b ++ P' ++ c).Nodup := h.perm.nodup_iff.mp hl
  have hdis : ∀ j, j ∈ a ∨ j ∈ P ∨ j ∈ b → j ∉ P' := by
    intro j hj hj'
    have := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 j (by simpa using hj) j hj'
    exact this rfl
  have h1 : Strip.IsCycArc l P.toFinset :=
    isCycArc_of_infix (a := a) (c := b ++ P' ++ c) hl (by simpa using h) ha hP
  have h2 : Strip.IsCycArc l P'.toFinset :=
    isCycArc_of_infix (a := a ++ P ++ b) (c := c) hl (by simpa using h) (by simp [ha]) hP'
  refine ((hTwo ι l P.toFinset P'.toFinset hl h1).2 h2 ?_ ?_).1
  · rw [Finset.disjoint_left]
    intro j hj
    simpa using hdis j (.inr (.inl (by simpa using hj)))
  · intro i hi
    obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hi)
    constructor
    · obtain ⟨j, t, ht⟩ := List.exists_cons_of_ne_nil (l := P₂ ++ b) (by simp [hb])
      have hj : j ∈ P₂ ++ b := by simp [ht]
      have e : a ++ (P₁ ++ i :: P₂) ++ b ++ P' ++ c = (a ++ P₁) ++ i :: j :: (t ++ P' ++ c) := by
        have : (a ++ P₁) ++ i :: ((P₂ ++ b) ++ P' ++ c)
            = (a ++ P₁) ++ i :: j :: (t ++ P' ++ c) := by rw [ht]; simp
        rw [← this]; simp
      rw [(next_prev_of_split hl (e ▸ h)).1, List.mem_toFinset]
      refine hdis j ?_
      rcases List.mem_append.mp hj with hj | hj
      · exact .inr (.inl (by simp [hj]))
      · exact .inr (.inr hj)
    · obtain ⟨t, j, ht⟩ : ∃ t j, a ++ P₁ = t ++ [j] :=
        ⟨_, _, (List.dropLast_append_getLast (l := a ++ P₁) (by simp [ha])).symm⟩
      have hj : j ∈ a ++ P₁ := by simp [ht]
      have e : a ++ (P₁ ++ i :: P₂) ++ b ++ P' ++ c = t ++ j :: i :: (P₂ ++ b ++ P' ++ c) := by
        have : (a ++ P₁) ++ i :: (P₂ ++ b ++ P' ++ c) = t ++ j :: i :: (P₂ ++ b ++ P' ++ c) := by
          rw [ht]; simp
        rw [← this]; simp
      rw [(next_prev_of_split hl (e ▸ h)).2, List.mem_toFinset]
      refine hdis j ?_
      rcases List.mem_append.mp hj with hj | hj
      · exact .inl hj
      · exact .inr (.inl (by simp [hj]))

/-! ## Runs as infixes -/

omit [DecidableEq ι] in
theorem take_split (l : List ι) (p ℓ : ℕ) :
    l = l.take p ++ (l.drop p).take ℓ ++ l.drop (p + ℓ) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

omit [DecidableEq ι] in
theorem oneRun_split {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {p ℓ : ℕ}
    (h : TestGraph.OneRun mk l K p ℓ) : ∃ a P b, l = a ++ P ++ b ∧ P.length = ℓ ∧ P ≠ [] ∧
      ∀ i ∈ l, mk i ∈ K ↔ i ∈ P := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlen : ((l.drop p).take ℓ).length = ℓ := by simp; omega
  refine ⟨l.take p, (l.drop p).take ℓ, l.drop (p + ℓ), take_split l p ℓ, hlen, ?_, ?_⟩
  · rw [← List.length_pos_iff]; omega
  · intro i hi
    constructor
    · intro hK
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
      obtain ⟨h4, h5⟩ := (h3 j i hj).mp hK
      refine List.mem_iff_getElem?.mpr ⟨j - p, ?_⟩
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h4, hj]
    · intro hP
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hP
      have hjl : j < ℓ := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        omega
      rw [List.getElem?_take_of_lt hjl, List.getElem?_drop] at hj
      exact (h3 _ i hj).mpr (by omega)

omit [DecidableEq ι] in
theorem twoRuns_split {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {p ℓ p' ℓ' : ℕ}
    (h : TestGraph.TwoRuns mk l K p ℓ p' ℓ') : ∃ a P b P' c, l = a ++ P ++ b ++ P' ++ c ∧
      P.length = ℓ ∧ P'.length = ℓ' ∧ P ≠ [] ∧ b ≠ [] ∧ P' ≠ [] ∧
      ∀ i ∈ l, mk i ∈ K ↔ i ∈ P ∨ i ∈ P' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hlen : ((l.drop p).take ℓ).length = ℓ := by simp; omega
  have hlen' : ((l.drop p').take ℓ').length = ℓ' := by simp; omega
  have hlenb : ((l.drop (p + ℓ)).take (p' - (p + ℓ))).length = p' - (p + ℓ) := by simp; omega
  refine ⟨l.take p, (l.drop p).take ℓ, (l.drop (p + ℓ)).take (p' - (p + ℓ)), (l.drop p').take ℓ',
    l.drop (p' + ℓ'), ?_, hlen, hlen', ?_, ?_, ?_, ?_⟩
  · have e1 := take_split l p ℓ
    have e2 : l.drop (p + ℓ) = (l.drop (p + ℓ)).take (p' - (p + ℓ)) ++ l.drop p' := by
      have := (List.take_append_drop (p' - (p + ℓ)) (l.drop (p + ℓ))).symm
      rwa [List.drop_drop, Nat.add_sub_cancel' h2.le] at this
    have e3 : l.drop p' = (l.drop p').take ℓ' ++ l.drop (p' + ℓ') := by
      have := (List.take_append_drop ℓ' (l.drop p')).symm
      rwa [List.drop_drop] at this
    rw [List.append_assoc _ _ (l.drop (p' + ℓ')), ← e3, List.append_assoc _ _ (l.drop p'), ← e2,
      ← e1]
  · rw [← List.length_pos_iff]; omega
  · rw [← List.length_pos_iff]; omega
  · rw [← List.length_pos_iff]; omega
  · intro i hi
    constructor
    · intro hK
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
      rcases (h5 j i hj).mp hK with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · refine .inl (List.mem_iff_getElem?.mpr ⟨j - p, ?_⟩)
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h6, hj]
      · refine .inr (List.mem_iff_getElem?.mpr ⟨j - p', ?_⟩)
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h6, hj]
    · rintro (hP | hP)
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hP
        have hjl : j < ℓ := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          omega
        rw [List.getElem?_take_of_lt hjl, List.getElem?_drop] at hj
        exact (h5 _ i hj).mpr (by omega)
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hP
        have hjl : j < ℓ' := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          omega
        rw [List.getElem?_take_of_lt hjl, List.getElem?_drop] at hj
        exact (h5 _ i hj).mpr (by omega)

/-! ## The circuit `C_B` of a test -/

/-- `C_B` read from `x`, in terms of the `B`-paths `E` and `F`. -/
def BRow (l E F : List ι) : Prop :=
  ∃ x, (F = [] ∧ l ~r x :: E) ∨ ∃ y, l ~r x :: (E ++ y :: F.reverse) ∨
    l ~r x :: (F ++ y :: E.reverse)

theorem bRow (hArc : S9ArcStatement) {T : Strip ι} {Θ : TestGraph ι} {S K : Finset (TV ι)}
    (h : T.S10Fail Θ S K) : BRow T.β Θ.E Θ.F := by
  rcases h.test with ⟨d, r, hr, -, rfl⟩ | ⟨x, hx, hB, rfl⟩
  · exact ⟨r, .inl ⟨rfl, isRotated_labelsAfter (T.mem_β_iff.mpr hr)⟩⟩
  · have hβ := isRotated_labelsAfter (T.mem_β_iff.mpr hx)
    have h5 : 5 ≤ T.α.length := h.five
    have hk : T.α.idxOf x < T.α.length := List.idxOf_lt_length_iff.mpr hx
    have hm : (T.α.idxOf x + 1) % T.α.length < T.α.length := Nat.mod_lt _ (by omega)
    have hy : cycNext T.α x = T.α[(T.α.idxOf x + 1) % T.α.length] := by
      rw [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; rfl
    have hne : x ≠ cycNext T.α x := by
      intro he
      have := congrArg T.α.idxOf he
      rw [hy, T.nodup.idxOf_getElem] at this
      rcases Nat.lt_or_ge (T.α.idxOf x + 1) T.α.length with h | h
      · rw [Nat.mod_eq_of_lt h] at this; omega
      · rw [show T.α.idxOf x + 1 = T.α.length by omega, Nat.mod_self] at this; omega
    refine ⟨x, .inr ⟨cycNext T.α x, ?_⟩⟩
    rcases (hArc ι T x _ h.odd hx (hy ▸ List.getElem_mem hm) hne hB).2.2.1 with e | e
    · exact .inl (e ▸ hβ)
    · exact .inr (e ▸ hβ)

theorem BRow.arc {l E F a P b : List ι} (hl : l.Nodup) (h : BRow l E F) (hE : E = a ++ P ++ b)
    (hP : P ≠ []) : Strip.IsCycArc l P.toFinset := by
  subst hE
  obtain ⟨x, ⟨-, h⟩ | ⟨y, h | h⟩⟩ := h
  · exact isCycArc_of_infix (a := x :: a) (c := b) hl (by simpa using h) (by simp) hP
  · exact isCycArc_of_infix (a := x :: a) (c := b ++ y :: F.reverse) hl (by simpa using h)
      (by simp) hP
  · rw [← List.toFinset_reverse]
    exact isCycArc_of_infix (a := x :: (F ++ y :: b.reverse)) (c := a.reverse) hl
      (by simpa using h) (by simp) (by simpa using hP)

theorem BRow.runsE (hTwo : S10TwoArcsStatement) {l E F a P b P' c : List ι} (hl : l.Nodup)
    (h : BRow l E F) (hE : E = a ++ P ++ b ++ P' ++ c) (hP : P ≠ []) (hb : b ≠ [])
    (hP' : P' ≠ []) : S10runs l (P.toFinset ∪ P'.toFinset) = 2 := by
  subst hE
  obtain ⟨x, ⟨-, h⟩ | ⟨y, h | h⟩⟩ := h
  · exact runs_two hTwo (a := x :: a) (b := b) (c := c) hl (by simpa using h) (by simp) hP hb hP'
  · exact runs_two hTwo (a := x :: a) (b := b) (c := c ++ y :: F.reverse) hl (by simpa using h)
      (by simp) hP hb hP'
  · rw [Finset.union_comm, ← List.toFinset_reverse (l := P), ← List.toFinset_reverse (l := P')]
    exact runs_two hTwo (a := x :: (F ++ y :: c.reverse)) (b := b.reverse) (c := a.reverse) hl
      (by simpa using h) (by simp) (by simpa using hP') (by simpa using hb) (by simpa using hP)

theorem BRow.runsEF (hTwo : S10TwoArcsStatement) {l E F a P b a' P' b' : List ι} (hl : l.Nodup)
    (h : BRow l E F) (hE : E = a ++ P ++ b) (hF : F = a' ++ P' ++ b') (hP : P ≠ [])
    (hP' : P' ≠ []) : S10runs l (P.toFinset ∪ P'.toFinset) = 2 := by
  subst hE
  obtain ⟨x, ⟨h0, -⟩ | ⟨y, h | h⟩⟩ := h
  · simp [hF, hP'] at h0
  · subst hF
    rw [← List.toFinset_reverse (l := P')]
    exact runs_two hTwo (a := x :: a) (b := b ++ y :: b'.reverse) (c := a'.reverse) hl
      (by simpa using h) (by simp) hP (by simp) (by simpa using hP')
  · subst hF
    rw [Finset.union_comm, ← List.toFinset_reverse (l := P)]
    exact runs_two hTwo (a := x :: a') (b := b' ++ y :: b.reverse) (c := a.reverse) hl
      (by simpa using h) (by simp) hP' (by simp) (by simpa using hP)

/-! ## The statement -/

theorem mem_LB {Θ : TestGraph ι} (hv : Θ.Valid) {K : Finset (TV ι)} {i : ι} :
    i ∈ Θ.S10LB K ↔ (i ∈ Θ.E ∨ i ∈ Θ.F) ∧ TV.v i ∈ K := by
  rw [TestGraph.S10LB, Finset.mem_filter, List.mem_toFinset, ← hv.perm.mem_iff, List.mem_append]

/-- The labels of the ends of `E` with bit `1` are not in `L_B`. -/
theorem notMem_LB_of_ones {Θ : TestGraph ι} {S K : Finset (TV ι)} (h : Θ.Barrier S K) {i : ι}
    (hi : TV.v i ∈ Θ.ones) : i ∉ Θ.S10LB K := by
  intro hm
  have h1 := h.comp.2.1 (Finset.mem_filter.mp hm).2
  exact (Finset.mem_sdiff.mp h1).2 (h.Q_sub (List.mem_toFinset.mpr hi))

theorem s10BGeoStatement (hArc : S9ArcStatement) (hTwo : S10TwoArcsStatement) :
    S10BGeoStatement := by
  intro ι _ T Θ S K h
  have hl : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have hv : Θ.Valid := h.good.toValid
  have hR := bRow hArc h
  have hnd : (Θ.E ++ Θ.F).Nodup := hv.perm.nodup_iff.mpr hv.nodup
  have hEn := (List.nodup_append.mp hnd).1
  have hFn := (List.nodup_append.mp hnd).2.1
  have h5 : 5 ≤ T.α.length := h.five
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k m h1 h2
    obtain ⟨a, P, b, hE, hm, hP, hK⟩ := oneRun_split h1
    have e : Θ.S10LB K = P.toFinset := by
      ext i
      rw [mem_LB hv, List.mem_toFinset]
      constructor
      · rintro ⟨hi | hi, hi'⟩
        · exact (hK i hi).mp hi'
        · exact absurd hi' (h2 i hi)
      · intro hi
        have : i ∈ Θ.E := by rw [hE]; simp [hi]
        exact ⟨.inl this, (hK i this).mpr hi⟩
    have hPn : P.Nodup := by
      rw [hE] at hEn
      exact (List.nodup_append.mp (List.nodup_append.mp hEn).1).2.1
    rw [e, List.toFinset_card_of_nodup hPn]
    exact ⟨hR.arc hl hE hP, hm⟩
  · rintro ⟨p, ℓ, -, -, -, ⟨k, m, k', m', h1, h2, h3⟩ | ⟨k, m, k', m', h1, h2, h3, h4⟩⟩
    · obtain ⟨a, P, b, P', c, hE, hm, hm', hP, hb, hP', hK⟩ := twoRuns_split h1
      have e : Θ.S10LB K = P.toFinset ∪ P'.toFinset := by
        ext i
        rw [mem_LB hv, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
        constructor
        · rintro ⟨hi | hi, hi'⟩
          · exact (hK i hi).mp hi'
          · exact absurd hi' (h3 i hi)
        · intro hi
          have : i ∈ Θ.E := by rw [hE]; rcases hi with hi | hi <;> simp [hi]
          exact ⟨.inl this, (hK i this).mpr hi⟩
      have hs : (P ++ P').Sublist Θ.E := by
        rw [hE, List.append_assoc (a ++ P ++ b), List.append_assoc (a ++ P), List.append_assoc a]
        refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
        refine List.Sublist.append (List.Sublist.refl _) ?_
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      rw [e]
      refine ⟨hR.runsE hTwo hl hE hP hb hP', ?_⟩
      rw [← List.toFinset_append, List.toFinset_card_of_nodup (hEn.sublist hs),
        List.length_append, hm, hm']
      have h6 := h1.1
      have h7 := h1.2.2.1
      rw [Nat.even_iff, Nat.odd_iff] at h2
      omega
    · obtain ⟨a, P, b, hE, hm, hP, hK⟩ := oneRun_split h1
      obtain ⟨a', P', b', hF, hm', hP', hK'⟩ := oneRun_split h3
      have hs : P.Sublist Θ.E := by
        rw [hE]; exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      have hs' : P'.Sublist Θ.F := by
        rw [hF]; exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
      have hdis := (List.nodup_append.mp hnd).2.2
      have e : Θ.S10LB K = P.toFinset ∪ P'.toFinset := by
        ext i
        rw [mem_LB hv, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
        constructor
        · rintro ⟨hi | hi, hi'⟩
          · exact .inl ((hK i hi).mp hi')
          · exact .inr ((hK' i hi).mp hi')
        · rintro (hi | hi)
          · exact ⟨.inl (hs.subset hi), (hK i (hs.subset hi)).mpr hi⟩
          · exact ⟨.inr (hs'.subset hi), (hK' i (hs'.subset hi)).mpr hi⟩
      rw [e]
      refine ⟨hR.runsEF hTwo hl hE hF hP hP', ?_⟩
      rw [← List.toFinset_append, List.toFinset_card_of_nodup (hnd.sublist (hs.append hs')),
        List.length_append, hm, hm']
      have h6 := h1.1
      have h7 := h3.1
      rw [Nat.even_iff] at h2
      omega
  · rintro d r hr rfl
    have hrA : r ∉ (T.testR d r).A := by
      have hr' : r ∈ dirRow d T.α := by cases d <;> simpa [dirRow] using hr
      have hn : (dirRow d T.α).Nodup := by
        cases d <;> simpa [dirRow] using T.nodup
      have := (isRotated_labelsAfter hr').perm.nodup_iff.mp hn
      exact (List.nodup_cons.mp this).1
    have hrβ : r ∈ T.β := T.mem_β_iff.mpr hr
    have hrot := isRotated_labelsAfter hrβ
    have hne : labelsAfter T.β r ≠ [] := hv.E_ne
    obtain ⟨i, t, hi⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨t', j, hj⟩ : ∃ t' j, labelsAfter T.β r = t' ++ [j] :=
      ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    have hN : cycNext T.β r = i :=
      (next_prev_of_split (a := []) (b := t) hl (by simpa [hi] using hrot)).1
    have hPr : cycPrev T.β r = j := by
      refine (next_prev_of_split (a := t') (b := []) hl ?_).2
      refine hrot.trans ⟨1, ?_⟩
      rw [hj]; simp
    have hends : TV.v i ∈ (T.testR d r).ones ∧ TV.v j ∈ (T.testR d r).ones := by
      have h1 : (labelsAfter T.β r).head? = some i := by rw [hi]; rfl
      have h2 : (labelsAfter T.β r).getLast? = some j := by rw [hj]; simp
      constructor <;>
        simp [TestGraph.ones, TestGraph.ends, Strip.testR, endPair, h1, h2]
    refine ⟨fun hm ↦ hrA (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1),
      fun hm ↦ hrA (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1), ?_, ?_⟩
    · rw [hN]; exact notMem_LB_of_ones h.bar hends.1
    · rw [hPr]; exact notMem_LB_of_ones h.bar hends.2
  · rintro x hx rfl
    have hrot := isRotated_labelsAfter hx
    have hn := hrot.perm.nodup_iff.mp T.nodup
    have hlen := hrot.perm.length_eq
    have hne : labelsAfter T.α x ≠ [] := by
      intro h0; rw [h0] at hlen; simp at hlen; omega
    obtain ⟨y, t, hy⟩ := List.exists_cons_of_ne_nil hne
    have hN : cycNext T.α x = y :=
      (next_prev_of_split (a := []) (b := t) T.nodup (by simpa [hy] using hrot)).1
    have hA : (T.testE x).A = t := by simp [Strip.testE, hy]
    rw [hy] at hn
    have hxA : x ∉ (T.testE x).A := by
      rw [hA]; intro hm; exact (List.nodup_cons.mp hn).1 (by simp [hm])
    have hyA : cycNext T.α x ∉ (T.testE x).A := by
      rw [hA, hN]; exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    exact ⟨fun hm ↦ hxA (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1),
      fun hm ↦ hxA (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1),
      fun hm ↦ hyA (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1),
      fun hm ↦ hyA (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)⟩

end S10Bge
end SignedPermutationSnarks
end GraphPuzzles
