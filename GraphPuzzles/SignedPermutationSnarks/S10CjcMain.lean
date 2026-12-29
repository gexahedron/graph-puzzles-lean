module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Section 10, Case 4 for a test at a label with (4c)

The set `V ∖ I`, where `I = L_B` and `L_A = I ∪ {h}`, is a shore of the test. Its `A`-runs are
`V ∖ L_A` and `{h}`, and it is a `B`-arc.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Cjc

variable {ι : Type} [DecidableEq ι]

/-- One label of a cyclic order with at least two labels is an arc. -/
theorem isCycArc_singleton {l : List ι} {h : ι} (hh : h ∈ l) (h2 : 2 ≤ l.length) :
    Strip.IsCycArc l {h} := by
  refine ⟨Finset.singleton_nonempty h, by rw [Finset.card_singleton]; omega, l.idxOf h, ?_⟩
  have hlt : l.idxOf h < l.length := List.idxOf_lt_length_iff.mpr hh
  rw [Finset.card_singleton, List.rotate_eq_drop_append_take hlt.le,
    List.drop_eq_getElem_cons hlt]
  simp

/-- A function that has the same value at any two consecutive labels of an arc is constant on the
arc. -/
theorem const_on_arc (hCross : S10CrossStatement) {l : List ι} (hl : l.Nodup) {J : Finset ι}
    (hJ : Strip.IsCycArc l J) (κ : ι → Bool)
    (hκ : ∀ i ∈ J, cycNext l i ∈ J → κ i = κ (cycNext l i)) :
    ∀ i ∈ J, ∀ j ∈ J, κ i = κ j := by
  intro a ha b hb
  by_contra hab
  have hsub := hJ.subset
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  have hex : ∀ L ⊆ J, L.Nonempty → ∃ i ∈ L, cycNext l i ∉ L := by
    intro L hL hne
    have hLne : L ≠ l.toFinset := by
      intro h
      have h1 := Finset.card_le_card hL
      have h2 := hJ.2.1
      rw [h, hcard] at h1
      omega
    have h1 := ((hCross ι l L hl (hL.trans hsub)).2.2 hne hLne).1
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S10runs l L from h1)
    exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hJne : J ≠ l.toFinset := by
    intro h
    have h2 := hJ.2.1
    rw [h, hcard] at h2
    omega
  have hone : S10runs l J = 1 := ((hCross ι l J hl hsub).2.2 hJ.1 hJne).2.1.mpr hJ
  obtain ⟨i, hi, hi'⟩ := hex (J.filter fun x ↦ κ x = κ a) (Finset.filter_subset _ _)
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨j, hj, hj'⟩ := hex (J.filter fun x ↦ κ x ≠ κ a) (Finset.filter_subset _ _)
    ⟨b, Finset.mem_filter.mpr ⟨hb, fun h ↦ hab h.symm⟩⟩
  rw [Finset.mem_filter] at hi hi' hj hj'
  have hiJ : cycNext l i ∉ J := fun h ↦ hi' ⟨h, (hκ i hi.1 h).symm.trans hi.2⟩
  have hjJ : cycNext l j ∉ J := fun h ↦ hj' ⟨h, fun h' ↦ hj.2 ((hκ j hj.1 h).trans h')⟩
  have hij : i = j := Finset.card_le_one.mp (le_of_eq hone) i
    (Finset.mem_filter.mpr ⟨hi.1, hiJ⟩) j (Finset.mem_filter.mpr ⟨hj.1, hjJ⟩)
  exact hj.2 (hij ▸ hi.2)

/-- **Lemma 10.6**, the set `T` for a test at `r` with (4c). -/
theorem s10Case4CStatement (hJst : S10Case4JStatement) (hShift : S10ShiftStatement)
    (hAGeo : S10AGeoStatement) (hBGeo : S10BGeoStatement) (hArcsR : S10ArcsRStatement)
    (hTwo : S10TwoArcsStatement) (hFirst : S10FirstStatement) (hBd : S10BdStatement)
    (hBreak : S10BreakBoundStatement) (hCross : S10CrossStatement) (hRev : S10RevStatement) :
    S10Case4CStatement := by
  intro ι _ T d r S K hsimple hD hr hfail hone hnot
  obtain ⟨-, -, hJn, -, hcases⟩ := hJst ι T _ S K hsimple hfail hone
  obtain ⟨hAJ, -⟩ := hJst ι T _ S K hsimple hfail hone
  have hrun : ∃ p ℓ, TestGraph.OneRun .u (T.testR d r).A K p ℓ ∧ Odd ℓ := by
    rcases hone.2 with ⟨p, ℓ, k, ℓ', h, hs⟩ | ⟨p, ℓ, hs⟩
    · exact ⟨p, ℓ, hs.1, hs.2.1⟩
    · exact ⟨p, ℓ, hs.1, hs.2.1⟩
  obtain ⟨p, ℓ, hrun, hℓ⟩ := hrun
  obtain ⟨-, -, -, hX, hXarc⟩ := (hAGeo ι T _ S K hfail).1 p ℓ hrun
  obtain ⟨-, hrB, hnB, hpB⟩ := (hBGeo ι T _ S K hfail).2.2.1 d r hr rfl
  obtain ⟨-, hrX, hnA, hXeven, c, hc, hcpos⟩ := hArcsR ι T d r S K hr hfail (Or.inl hone)
  have hshA := (hShift ι T _ S K hfail).1
  have hsh0 := (hShift ι T _ S K hfail).2.2.1 hone.1
  have hβ : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  obtain ⟨hAn, -, -, hAadj⟩ := hRev ι T.α T.nodup
  obtain ⟨hBn, -, -, hBadj⟩ := hRev ι T.β hβ
  have hrβ : r ∈ T.β := T.perm.mem_iff.mp hr
  generalize hI : (T.testR d r).S10LB K = I at *
  generalize hJ : (T.testR d r).S10LA K = J at *
  generalize hXX : T.S10X (T.testR d r) K = X at *
  obtain ⟨h, hh, hhI, hJI, hBI, hI2, hhn, hhp⟩ : ∃ h, h ∈ T.α ∧ h ∉ I ∧ J = insert h I ∧
      Strip.IsCycArc T.β I ∧ 2 ≤ I.card ∧ cycNext T.α h ∈ I ∧ cycPrev T.α h ∈ I := by
    rcases hcases with h | ⟨h, -, -, h1, -⟩ | h
    · exact absurd h.ge hnot
    · exact absurd (h1 ▸ Finset.subset_insert _ _) hnot
    · exact h
  have hfive : 5 ≤ T.len := hsimple.five
  have hIsub : I ⊆ T.labels := by
    have := hBI.subset
    rwa [Strip.toFinset_β] at this
  have hIJ : I ⊆ J := hJI ▸ Finset.subset_insert _ _
  have hJcard : J.card = I.card + 1 := by rw [hJI, Finset.card_insert_of_notMem hhI]
  have memT : ∀ i, i ∈ T.labels \ I ↔ i ∈ T.α ∧ i ∉ I := fun i ↦ by
    rw [Finset.mem_sdiff, Strip.mem_labels]
  have memX : ∀ i, i ∈ X ↔ i ∈ T.α ∧ i ∉ I ∧ i ≠ h := fun i ↦ by
    rw [hX, Finset.mem_sdiff, Strip.mem_labels, hJI, Finset.mem_insert]
    tauto
  have hTX : T.labels \ I = X ∪ {h} := by
    ext i
    rw [memT, Finset.mem_union, memX, Finset.mem_singleton]
    by_cases hi : i = h
    · subst hi; tauto
    · tauto
  -- the runs
  have hharc : Strip.IsCycArc T.α {h} := isCycArc_singleton hh (by
    have : T.len = T.α.length := rfl
    omega)
  obtain ⟨hruns, hXrun, -, -⟩ := (hTwo ι T.α X {h} T.nodup hXarc).2 hharc
    (Finset.disjoint_singleton_right.mpr fun h' ↦ ((memX h).mp h').2.2 rfl) (by
      intro i hi
      obtain ⟨hiα, hiI, -⟩ := (memX i).mp hi
      rw [Finset.mem_singleton, Finset.mem_singleton]
      obtain ⟨-, -, -, -, h1, h2⟩ := hAn i hiα
      exact ⟨fun h' ↦ hiI (h1 ▸ h'.symm ▸ hhp), fun h' ↦ hiI (h2 ▸ h'.symm ▸ hhn)⟩)
  rw [← hTX] at hruns hXrun
  have hrunB : S10runs T.β (T.labels \ I) = 1 := by
    obtain ⟨-, h1, h2⟩ := hCross ι T.β I hβ hBI.subset
    rw [Strip.toFinset_β] at h1 h2
    rw [h1]
    refine (h2 hBI.1 fun h' ↦ ?_).2.1.mpr hBI
    exact hhI (h' ▸ (Strip.mem_labels T).mpr hh)
  have hTsub : T.labels \ I ⊆ T.labels := Finset.sdiff_subset
  have hTcard : (T.labels \ I).card = T.len - I.card := Strip.card_compl hIsub
  -- the shifts
  have h0 : ∀ i ∈ X, T.S10shift (T.testR d r) S i = false := by
    intro i hi
    have hi' := (memX i).mp hi
    refine (hsh0 i hi'.1 ?_ hi'.2.1).1 p ℓ hrun hℓ
    rw [hJI, Finset.mem_insert]
    tauto
  -- both neighbours of `h` along `A` belong to `I`
  have hhA : ∀ j, T.AAdj h j → j ∈ I := by
    intro j hj
    rcases ((hAadj h j).mp hj).2.2 with h1 | h1
    · exact h1 ▸ hhn
    · exact h1 ▸ hhp
  have hbal : T.S10Balanced (T.labels \ I) := by
    refine ⟨T.S10shift (T.testR d r) S, fun i hi j hj ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩
    · have hi' := (memT i).mp hi
      have hj' := (memT j).mp hj
      have hih : i ≠ h := fun h' ↦ hj'.2 (hhA j (h' ▸ hij))
      have hjh : j ≠ h := fun h' ↦ hi'.2 (hhA i (h' ▸ hij.symm))
      rw [h0 i ((memX i).mpr ⟨hi'.1, hi'.2, hih⟩), h0 j ((memX j).mpr ⟨hj'.1, hj'.2, hjh⟩)]
    · exact hshA i j hij ((memT i).mp hi).2 ((memT j).mp hj).2
  have hbase : T.S10Base (T.labels \ I) :=
    { sub := hTsub
      two := by omega
      compl := by omega
      bd := by rw [(hBd ι T _ hTsub).1, hruns, hrunB]
      bal := hbal
      three := by omega }
  obtain ⟨-, -, hnβ, hpβ, -, -⟩ := hBn r hrβ
  have hXT : X ⊆ T.labels \ I := hTX ▸ Finset.subset_union_left
  refine ⟨⟨hbase, (memT r).mpr ⟨hr, hrB⟩, (memT _).mpr ⟨T.perm.mem_iff.mpr hnβ, hnB⟩,
    (memT _).mpr ⟨T.perm.mem_iff.mpr hpβ, hpB⟩, hXT hnA,
    X, hXrun, hrX, hXeven, c, hc, hcpos⟩, ?_, ?_⟩
  · -- property (ii)
    rintro ⟨κ, hκ⟩
    have hconst : ∀ i ∈ J, ∀ j ∈ J, κ i = κ j := by
      refine const_on_arc hCross T.nodup hAJ κ fun i hi hi' ↦ ?_
      by_cases hne : i = cycNext T.α i
      · exact congrArg κ hne
      have hiα : i ∈ T.α := List.mem_toFinset.mp (hAJ.subset hi)
      refine (hκ i _ ?_).1 ((hAadj i _).mpr ⟨hiα, hne, Or.inl rfl⟩)
      rintro ⟨h1, h2⟩
      rw [hJI, Finset.mem_insert] at hi hi'
      exact hne ((hi.resolve_right ((memT _).mp h1).2).trans
        (hi'.resolve_right ((memT _).mp h2).2).symm)
    have hle := hBreak ι T (T.labels \ I) {h} hsimple.odd hfive hTsub (by
      intro i j hij hb
      by_contra hcon
      rw [not_or, not_or, not_not, Finset.mem_singleton, Finset.mem_singleton] at hcon
      obtain ⟨hiff, hih, hjh⟩ := hcon
      have hiα : i ∈ T.α := T.perm.mem_iff.mpr hij.1
      have hjα : j ∈ T.α := T.perm.mem_iff.mpr hij.2.1
      by_cases hiT : i ∈ T.labels \ I
      · have hi' := (memT i).mp hiT
        have hj' := (memT j).mp (hiff.mp hiT)
        refine (hshA i j hij hi'.2 hj'.2).mp hb ?_
        rw [h0 i ((memX i).mpr ⟨hiα, hi'.2, hih⟩), h0 j ((memX j).mpr ⟨hjα, hj'.2, hjh⟩)]
      · have hiI : i ∈ I := by
          by_contra h'
          exact hiT ((memT i).mpr ⟨hiα, h'⟩)
        have hjI : j ∈ I := by
          by_contra h'
          exact hiT (hiff.mpr ((memT j).mpr ⟨hjα, h'⟩))
        exact ((hκ i j fun h' ↦ hiT h'.1).2 hij).mp hb
          (hconst i (hIJ hiI) j (hIJ hjI)))
    rw [hrunB, Finset.card_singleton] at hle
    omega
  · -- property (iii)
    intro d' v hrv _ hvn hvp _
    have hvα : v ∈ T.α := T.perm.mem_iff.mpr hrv.2.1
    have hvI : v ∉ I := by
      rcases ((hBadj r v).mp hrv).2.2 with h1 | h1
      · exact h1 ▸ hnB
      · exact h1 ▸ hpB
    have hvh : v ≠ h := by
      rintro rfl
      refine ((memT _).mp hvn).2 ?_
      cases d' with
      | true => exact hhn
      | false => exact (hAn v hh).1.symm ▸ hhp
    exact hFirst ι T.α (T.labels \ I) X d d' v r c T.nodup hXrun hXeven hc hcpos
      ((memX v).mpr ⟨hvα, hvI, hvh⟩) hvp

end S10Cjc
end SignedPermutationSnarks
end GraphPuzzles
