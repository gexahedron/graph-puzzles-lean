module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemmas 9.1 and 9.2: primitive common intervals

* `s9PrimitiveAStatement`: every nontrivial common interval contains a primitive one.
* `s9PrimitiveBStatement`: the standard replacement of a primitive nontrivial common interval has
  exactly one break, and at most one break lies outside the footprint.
* `s9NoIntervalStatement`: for `D ≥ 5` there is no nontrivial common interval.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9CI

open Strip

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-! ### Other cut forms -/

theorem shiftPN_α (a b : ℕ) : (T.shiftPN a b).α = T.α.rotate a := by
  rw [shiftPN, rotB_iterate_α, rotA_iterate_α]

theorem shiftPN_β (a b : ℕ) : (T.shiftPN a b).β = T.β.rotate b := by
  rw [shiftPN, rotB_iterate_β, rotA_iterate_β]

theorem shiftPN_len (a b : ℕ) : (T.shiftPN a b).len = T.len := by
  rw [shiftPN, rotB_iterate_len, rotA_iterate_len]

theorem isCommonInterval_shiftPN {J : Finset ι} (a b : ℕ) :
    (T.shiftPN a b).IsCommonInterval J ↔ T.IsCommonInterval J := by
  rw [IsCommonInterval, IsCommonInterval, shiftPN_α, shiftPN_β, isCycArc_rotate, isCycArc_rotate]

theorem exists_frontForm (hIB : IntervalBlockStatement) {I : Finset ι}
    (h : T.IsCommonInterval I) : ∃ U, T.FrontForm I U := by
  obtain ⟨a, b, hab⟩ := hIB ι T 1 (-1) I h
  exact ⟨_, a, b, rfl, hab⟩

/-! ### Lemma 9.1 -/

/-- **Lemma 9.1 (a).** -/
theorem s9PrimitiveAStatement (hIB : IntervalBlockStatement) : S9PrimitiveAStatement := by
  classical
  intro ι _ T J hJ
  obtain ⟨I, hI, hmin⟩ := Finset.exists_min_image
    (J.powerset.filter fun K ↦ T.IsCommonInterval K ∧ 2 ≤ K.card) Finset.card
    ⟨J, by simpa using ⟨hJ.1, hJ.2.1⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hI hmin
  obtain ⟨hIJ, hIc, hI2⟩ := hI
  have hle := Finset.card_le_card hIJ
  have hJn := hJ.2.2
  refine ⟨I, hIJ, ⟨hIc, hI2, by omega⟩, ?_⟩
  obtain ⟨U, hU⟩ := exists_frontForm hIB hIc
  refine ⟨U, hU, ?_⟩
  obtain ⟨a, b, rfl, hB⟩ := hU
  rw [hB.isPrimitive_restrict_iff]
  intro K hKI hK
  by_contra hcon
  rw [not_or] at hcon
  have hlt : K.card < I.card := Finset.card_lt_card (hKI.ssubset_of_ne hcon.2)
  have hKc : T.IsCommonInterval K := (isCommonInterval_shiftPN a b).1
    (hK.isCommonInterval (by rw [shiftPN_len]; omega))
  have := hmin K ⟨hKI.trans hIJ, hKc, by omega⟩
  omega

/-- **Lemma 9.1 (b).** -/
theorem s9PrimitiveBStatement (hNO : S9NeedOutsideStatement) : S9PrimitiveBStatement := by
  intro ι _ T U I h1 h3 h4 hI hU hprim
  obtain ⟨hodd, heven⟩ := hNO ι T U I h1.odd hI hU
  have hB : U.IsBlockAt I 0 0 := by
    obtain ⟨a, b, -, hB⟩ := hU
    exact hB
  have hsum := card_ratioClass_add (T := U.restrict I)
  rw [hB.len_restrict] at hsum
  rcases Nat.even_or_odd I.card with he | ho
  · have h2 : Even ((U.restrict I).ratioClass 1).card := by
      by_contra hne
      rw [Nat.not_even_iff_odd] at hne
      refine h4 ⟨I, hI, U, hU, hne, ?_⟩
      rw [Nat.odd_iff] at hne ⊢
      rw [Nat.even_iff] at he
      omega
    have hb : (U.erase I).breaks = 1 :=
      h3 _ ⟨I, U, hI, hU, .inl hprim, .inr ⟨he, h2, rfl⟩⟩
    exact ⟨.inr ⟨he, h2, hb⟩, hb ▸ heven he⟩
  · have hb : ∀ r ∈ I, ∀ τ : ℤˣ, Odd ((U.restrict I).ratioClass τ).card →
        (U.contract I r τ).breaks = 1 := fun r hr τ hτ ↦
      h3 _ ⟨I, U, hI, hU, .inl hprim, .inl ⟨ho, r, hr, τ, hτ, rfl⟩⟩
    refine ⟨.inl ⟨ho, hb⟩, ?_⟩
    obtain ⟨r, hr⟩ := hB.nonempty
    have hτ : ∃ τ : ℤˣ, Odd ((U.restrict I).ratioClass τ).card := by
      rcases Nat.even_or_odd ((U.restrict I).ratioClass 1).card with h | h
      · refine ⟨-1, ?_⟩
        rw [Nat.odd_iff] at ho ⊢
        rw [Nat.even_iff] at h
        omega
      · exact ⟨1, h⟩
    obtain ⟨τ, hτ⟩ := hτ
    exact hb r hr τ hτ ▸ hodd r hr τ

/-! ### Lemma 9.2 -/

/-- Only two edges of a cyclic order have exactly one end in a given arc. -/
theorem card_boundary_le {l : List ι} (hl : l.Nodup) {I : Finset ι} (h : IsCycArc l I)
    (S : Finset ℕ)
    (hS : ∀ k ∈ S, ∃ i i', l[k]? = some i ∧ l[(k + 1) % l.length]? = some i' ∧
      ((i ∈ I ∧ i' ∉ I) ∨ (i ∉ I ∧ i' ∈ I))) : S.card ≤ 2 := by
  have hlt := h.2.1
  have hpos := h.1.card_pos
  obtain ⟨r, hr, hm⟩ := h.exists_rank hl
  have key : ∀ k i, l[k]? = some i →
      (i ∈ I ↔ (if r ≤ k then k - r else k + l.length - r) < I.card) := by
    intro k i hk
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hk
    rw [hm, hl.idxOf_getElem]
    have : (k + l.length - r) % l.length = if r ≤ k then k - r else k + l.length - r := by
      split_ifs with hrk
      · rw [show k + l.length - r = (k - r) + l.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [this]
    simp
  refine (Finset.card_le_card (t := {if r + (I.card - 1) < l.length then r + (I.card - 1)
    else r + (I.card - 1) - l.length, if r = 0 then l.length - 1 else r - 1})
    fun k hk ↦ ?_).trans Finset.card_le_two
  obtain ⟨i, i', hi, hi', hx⟩ := hS k hk
  have hkl : k < l.length := (List.getElem?_eq_some_iff.1 hi).1
  rw [key k i hi, key _ i' hi'] at hx
  have hn : (k + 1) % l.length = if k + 1 = l.length then 0 else k + 1 := by
    split_ifs with e
    · rw [e, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hn] at hx
  rw [Finset.mem_insert, Finset.mem_singleton]
  split_ifs at hx ⊢ <;> omega

/-- Two disjoint common intervals whose footprints miss at most one break each: `D ≤ 4`. -/
theorem breaks_le_four {I I' : Finset ι} (hI : IsCycArc T.β I) (hd : Disjoint I I')
    (h : (T.outBreaks I).card ≤ 1) (h' : (T.outBreaks I').card ≤ 1) : T.breaks ≤ 4 := by
  classical
  let B := (Finset.range T.len).filter fun k ↦ T.IsBreakAt k
  have hB : T.breaks = B.card := by
    unfold breaks B
    congr
  have h2 : (B \ (T.outBreaks I ∪ T.outBreaks I')).card ≤ 2 := by
    refine card_boundary_le T.nodup_β hI _ fun k hk ↦ ?_
    simp only [B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or, outBreaks] at hk
    obtain ⟨⟨hkn, hbr⟩, hk1, hk2⟩ := hk
    obtain ⟨i, i', hi, hi', -⟩ := id hbr
    have hlen : T.β.length = T.len := T.perm.length_eq.symm
    refine ⟨i, i', hi, by rw [hlen]; exact hi', ?_⟩
    simp only [hkn, hbr, hi, hi', true_and, Option.some.injEq, forall_eq'] at hk1 hk2
    have d1 : i ∈ I → i ∉ I' := fun a ↦ Finset.disjoint_left.1 hd a
    have d2 : i' ∈ I → i' ∉ I' := fun a ↦ Finset.disjoint_left.1 hd a
    tauto
  have h3 := Finset.card_union_le (T.outBreaks I) (T.outBreaks I')
  have h4 := Finset.card_le_card_sdiff_add_card (s := B)
    (t := T.outBreaks I ∪ T.outBreaks I')
  omega

/-- Two consecutive labels form an arc. -/
theorem isCycArc_pair_of_next {l : List ι} (hn : 3 ≤ l.length) {i j : ι} (hi : i ∈ l)
    (hj : j ∈ l) (hij : i ≠ j) (h : (l.idxOf i + 1) % l.length = l.idxOf j) :
    IsCycArc l {i, j} := by
  have hc : ({i, j} : Finset ι).card = 2 := Finset.card_pair hij
  refine ⟨⟨i, by simp⟩, by omega, l.idxOf i, ?_⟩
  rw [hc]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [List.mem_toFinset, List.mem_take_iff_getElem]
    have hi' := List.idxOf_lt_length_iff.2 hi
    rcases ha with rfl | rfl
    · refine ⟨0, by rw [List.length_rotate]; omega, ?_⟩
      simp [List.getElem_rotate, Nat.mod_eq_of_lt hi']
    · refine ⟨1, by rw [List.length_rotate]; omega, ?_⟩
      simp [List.getElem_rotate, add_comm 1, h]
  · rw [hc]
    exact (List.toFinset_card_le _).trans (List.length_take_le _ _)

theorem isCycArc_pair {l : List ι} (hn : 3 ≤ l.length) {i j : ι} (h : CycAdj l i j) :
    IsCycArc l {i, j} := by
  obtain ⟨hi, hj, hij, h | h⟩ := h
  · exact isCycArc_pair_of_next hn hi hj hij h
  · rw [Finset.pair_comm]
    exact isCycArc_pair_of_next hn hj hi hij.symm h

/-- Two labels that are `A`-adjacent and `B`-adjacent form a nontrivial common interval. -/
theorem isNontrivialCI_pair (hn : 4 ≤ T.len) {i j : ι} (hA : T.AAdj i j) (hB : T.BAdj i j) :
    T.IsNontrivialCI {i, j} := by
  have hc : ({i, j} : Finset ι).card = 2 := Finset.card_pair hA.2.2.1
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  have hlen' : T.α.length = T.len := rfl
  exact ⟨⟨isCycArc_pair (by omega) hA, isCycArc_pair (by omega) hB⟩, by omega, by omega⟩

/-- **Lemma 9.2.** -/
theorem s9NoIntervalStatement (hIB : IntervalBlockStatement) (hNO : S9NeedOutsideStatement) :
    S9NoIntervalStatement := by
  intro ι _ T h1 h3 h4 h5
  have hno : ¬ ∃ J, T.IsNontrivialCI J := by
    rintro ⟨J, hJ⟩
    obtain ⟨I, hIJ, hI, U, hU, hp⟩ := s9PrimitiveAStatement hIB ι T J hJ
    obtain ⟨I', hIJ', hI', U', hU', hp'⟩ := s9PrimitiveAStatement hIB ι T _ hJ.compl
    have hd : Disjoint I I' :=
      Finset.disjoint_of_subset_left hIJ (Finset.disjoint_of_subset_right hIJ'
        Finset.disjoint_sdiff)
    have := breaks_le_four hI.1.2 hd
      (s9PrimitiveBStatement hNO ι T U I h1 h3 h4 hI hU hp).2
      (s9PrimitiveBStatement hNO ι T U' I' h1 h3 h4 hI' hU' hp').2
    omega
  have := h1.five
  exact ⟨hno, fun i j h ↦ hno ⟨_, isNontrivialCI_pair (by omega) h.1 h.2⟩⟩

end S9CI
end SignedPermutationSnarks
end GraphPuzzles
