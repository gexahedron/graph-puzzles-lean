module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 10: unions of two arcs, and arcs with a label deleted or added

* `s10TwoArcsStatement`: two disjoint arcs without an edge between them are the runs of their union.
* `s10EraseArcStatement`: an arc with a label deleted or added is an arc or has two runs.

An *exit* of `X` is a label of `X` whose next label is outside `X`; the number of runs is the number
of exits, and an arc has exactly one exit (`S10CrossStatement`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Lsb

open Strip

variable {ι : Type} [DecidableEq ι] {l : List ι}

/-- The labels of `X` whose next label is outside `X`. -/
def exits (l : List ι) (X : Finset ι) : Finset ι := X.filter fun i ↦ cycNext l i ∉ X

theorem mem_exits {X : Finset ι} {i : ι} : i ∈ exits l X ↔ i ∈ X ∧ cycNext l i ∉ X := by
  simp [exits]

theorem card_exits (X : Finset ι) : (exits l X).card = S10runs l X := rfl

/-- `Q` is a union of runs of `X`. -/
def Closed (l : List ι) (X Q : Finset ι) : Prop :=
  ∀ i ∈ Q, (cycNext l i ∈ X → cycNext l i ∈ Q) ∧ (cycPrev l i ∈ X → cycPrev l i ∈ Q)

theorem arc_ne (hl : l.Nodup) {P : Finset ι} (hP : IsCycArc l P) : P ≠ l.toFinset := by
  intro h
  have h1 := hP.2.1
  have h2 := List.toFinset_card_of_nodup hl
  rw [← h] at h2
  omega

theorem arc_exit (hC : S10CrossStatement) (hl : l.Nodup) {P : Finset ι} (hP : IsCycArc l P) :
    ∃ e, exits l P = {e} := by
  have h := ((hC ι l P hl hP.subset).2.2 hP.1 (arc_ne hl hP)).2.1.2 hP
  exact Finset.card_eq_one.1 h

theorem exists_exit (hC : S10CrossStatement) (hl : l.Nodup) {X : Finset ι} (hX : X ⊆ l.toFinset)
    (h0 : X.Nonempty) (h1 : X ≠ l.toFinset) : ∃ e, e ∈ exits l X :=
  Finset.card_pos.1 ((hC ι l X hl hX).2.2 h0 h1).1

/-- A non-empty union of runs of an arc is the whole arc. -/
theorem closed_eq (hC : S10CrossStatement) (hR : S10RevStatement) (hl : l.Nodup) {P Q : Finset ι}
    (hP : IsCycArc l P) (hQ : Q ⊆ P) (h0 : Q.Nonempty) (hc : Closed l P Q) : Q = P := by
  obtain ⟨e, he⟩ := arc_exit hC hl hP
  have hPl := hP.subset
  have hne := arc_ne hl hP
  have key : ∀ i, i ∈ P → cycNext l i ∉ P → i = e := fun i h h' ↦ by
    have : i ∈ exits l P := mem_exits.2 ⟨h, h'⟩
    rwa [he, Finset.mem_singleton] at this
  have proper : ∀ Y ⊆ P, Y ≠ l.toFinset := fun Y hY h ↦
    hne (Finset.Subset.antisymm hPl (h ▸ hY))
  by_contra hcon
  obtain ⟨i, hi⟩ := exists_exit hC hl (hQ.trans hPl) h0 (proper Q hQ)
  rw [mem_exits] at hi
  have hie := key i (hQ hi.1) fun h ↦ hi.2 ((hc i hi.1).1 h)
  have h0' : (P \ Q).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h ↦ hcon (Finset.Subset.antisymm hQ h)
  obtain ⟨j, hj⟩ := exists_exit hC hl (Finset.sdiff_subset.trans hPl) h0'
    (proper _ Finset.sdiff_subset)
  rw [mem_exits, Finset.mem_sdiff, Finset.mem_sdiff] at hj
  obtain ⟨⟨hjP, hjQ⟩, hj2⟩ := hj
  have hje := key j hjP fun h ↦ by
    have hq : cycNext l j ∈ Q := by
      by_contra h'
      exact hj2 ⟨h, h'⟩
    have hpn := ((hR ι l hl).1 j (List.mem_toFinset.1 (hPl hjP))).2.2.2.2.1
    have := (hc _ hq).2 (by rwa [hpn])
    rw [hpn] at this
    exact hjQ this
  exact hjQ (by rw [hje, ← hie]; exact hi.1)

theorem s10TwoArcsStatement (hC : S10CrossStatement) (hR : S10RevStatement) :
    S10TwoArcsStatement := by
  intro ι _ l P P' hl hP
  refine ⟨⟨⟨hP, Finset.Subset.refl _, fun i _ ↦ ⟨id, id⟩⟩, fun P₁ h ↦
    closed_eq hC hR hl hP h.2.1 h.1.1 h.2.2⟩, fun hP' hd hn ↦ ?_⟩
  have hn' : ∀ i ∈ P', cycNext l i ∉ P ∧ cycPrev l i ∉ P := fun i hi ↦ by
    have h := (hR ι l hl).1 i (List.mem_toFinset.1 (hP'.subset hi))
    constructor
    · intro h'
      have := (hn _ h').2
      rw [h.2.2.2.2.1] at this
      exact this hi
    · intro h'
      have := (hn _ h').1
      rw [h.2.2.2.2.2] at this
      exact this hi
  have hruns : S10runs l (P ∪ P') = 2 := by
    obtain ⟨e, he⟩ := arc_exit hC hl hP
    obtain ⟨e', he'⟩ := arc_exit hC hl hP'
    have hU : exits l (P ∪ P') = exits l P ∪ exits l P' := by
      ext i
      simp only [mem_exits, Finset.mem_union]
      have h1 := hn i
      have h2 := hn' i
      tauto
    have heP : e ∈ exits l P := by simp [he]
    have heP' : e' ∈ exits l P' := by simp [he']
    rw [← card_exits, hU, he, he']
    refine Finset.card_pair fun h ↦ ?_
    subst h
    exact Finset.disjoint_left.1 hd (mem_exits.1 heP).1 (mem_exits.1 heP').1
  have hUne : P ∪ P' ≠ l.toFinset := by
    obtain ⟨e, he⟩ := arc_exit hC hl hP
    have heP : e ∈ exits l P := by simp [he]
    rw [mem_exits] at heP
    intro h
    have hm := ((hR ι l hl).1 e (List.mem_toFinset.1 (hP.subset heP.1))).2.2.1
    rw [← List.mem_toFinset, ← h, Finset.mem_union] at hm
    exact hm.elim heP.2 (hn e heP.1).1
  refine ⟨hruns, ⟨hP, Finset.subset_union_left, fun i hi ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩,
    ⟨hP', Finset.subset_union_right, fun i hi ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩, fun P₁ h ↦ ?_⟩
  · exact (Finset.mem_union.1 h).resolve_right (hn i hi).1
  · exact (Finset.mem_union.1 h).resolve_right (hn i hi).2
  · exact (Finset.mem_union.1 h).resolve_left (hn' i hi).1
  · exact (Finset.mem_union.1 h).resolve_left (hn' i hi).2
  · obtain ⟨ha, hs, hc⟩ := h
    have part : ∀ R, IsCycArc l R → R ⊆ P ∪ P' → (P₁ ∩ R).Nonempty → R ⊆ P₁ := by
      intro R hRa hRs h0
      have := closed_eq hC hR hl hRa Finset.inter_subset_right h0 fun i hi ↦
        ⟨fun h ↦ Finset.mem_inter.2 ⟨(hc i (Finset.mem_inter.1 hi).1).1 (hRs h), h⟩,
          fun h ↦ Finset.mem_inter.2 ⟨(hc i (Finset.mem_inter.1 hi).1).2 (hRs h), h⟩⟩
      rw [← this]
      exact Finset.inter_subset_left
    by_cases h1 : (P₁ ∩ P).Nonempty
    · have s1 := part P hP Finset.subset_union_left h1
      by_cases h2 : (P₁ ∩ P').Nonempty
      · have s2 := part P' hP' Finset.subset_union_right h2
        have hE : P₁ = P ∪ P' := Finset.Subset.antisymm hs (Finset.union_subset s1 s2)
        have := ((hC ι l P₁ hl ha.subset).2.2 ha.1 (arc_ne hl ha)).2.1.2 ha
        rw [hE, hruns] at this
        omega
      · refine Or.inl (Finset.Subset.antisymm (fun i hi ↦ ?_) s1)
        exact (Finset.mem_union.1 (hs hi)).resolve_right fun h ↦
          h2 ⟨i, Finset.mem_inter.2 ⟨hi, h⟩⟩
    · have hs' : P₁ ⊆ P' := fun i hi ↦ (Finset.mem_union.1 (hs hi)).resolve_left fun h ↦
        h1 ⟨i, Finset.mem_inter.2 ⟨hi, h⟩⟩
      obtain ⟨i, hi⟩ := ha.1
      exact Or.inr (Finset.Subset.antisymm hs'
        (part P' hP' Finset.subset_union_right ⟨i, Finset.mem_inter.2 ⟨hi, hs' hi⟩⟩))

/-- Deleting a label from an arc. -/
theorem erase_arc (hC : S10CrossStatement) (hR : S10RevStatement) (hl : l.Nodup) {P : Finset ι}
    {h : ι} (hP : IsCycArc l P) (hh : h ∈ P) (h2 : 2 ≤ P.card) :
    IsCycArc l (P.erase h) ∨
      (cycNext l h ∈ P.erase h ∧ cycPrev l h ∈ P.erase h ∧ S10runs l (P.erase h) = 2) := by
  have hPl := hP.subset
  have hv := fun i (hi : i ∈ P) ↦ (hR ι l hl).1 i (List.mem_toFinset.1 (hPl hi))
  obtain ⟨e, he⟩ := arc_exit hC hl hP
  have key : ∀ i, i ∈ P ∧ cycNext l i ∉ P ↔ i = e := fun i ↦ by
    rw [← mem_exits, he, Finset.mem_singleton]
  have hee := (key e).2 rfl
  have hsub : P.erase h ⊆ l.toFinset := (Finset.erase_subset _ _).trans hPl
  have h0 : (P.erase h).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hh]
    omega
  have h1 : P.erase h ≠ l.toFinset := fun h' ↦
    Finset.notMem_erase h P (by rw [h']; exact hPl hh)
  have hX := (hC ι l _ hl hsub).2.2 h0 h1
  -- the next and the previous label of `h` are different from `h`
  have hself : cycNext l h ≠ h ∧ cycPrev l h ≠ h := by
    have hs : ¬ (cycNext l h = h ∧ cycPrev l h = h) := fun hb ↦ by
      have := closed_eq hC hR hl hP (Finset.singleton_subset_iff.2 hh)
        (Finset.singleton_nonempty h) (by
          intro i hi
          rw [Finset.mem_singleton] at hi
          subst hi
          simp [hb.1, hb.2])
      rw [← this, Finset.card_singleton] at h2
      omega
    constructor
    · intro hb
      exact hs ⟨hb, by have := (hv h hh).2.2.2.2.1; rwa [hb] at this⟩
    · intro hb
      exact hs ⟨by have := (hv h hh).2.2.2.2.2; rwa [hb] at this, hb⟩
  -- the exits of `P.erase h`
  have hex : ∀ j, j ∈ exits l (P.erase h) ↔
      (j = e ∧ j ≠ h) ∨ (j = cycPrev l h ∧ cycPrev l h ∈ P) := fun j ↦ by
    rw [mem_exits, Finset.mem_erase, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hj, hjP⟩, hn⟩
      by_cases hb : cycNext l j = h
      · have := (hv j hjP).2.2.2.2.1
        rw [hb] at this
        exact Or.inr ⟨this.symm, by rwa [this]⟩
      · exact Or.inl ⟨(key j).1 ⟨hjP, fun h' ↦ hn ⟨hb, h'⟩⟩, hj⟩
    · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
      · exact ⟨⟨hj, hee.1⟩, fun h' ↦ hee.2 h'.2⟩
      · exact ⟨⟨hself.2, hj⟩, fun h' ↦ h'.1 (hv h hh).2.2.2.2.2⟩
  by_cases hn : cycNext l h ∈ P
  · have heh : e ≠ h := by
      rintro rfl
      exact hee.2 hn
    by_cases hp : cycPrev l h ∈ P
    · refine Or.inr ⟨Finset.mem_erase.2 ⟨hself.1, hn⟩, Finset.mem_erase.2 ⟨hself.2, hp⟩, ?_⟩
      have : exits l (P.erase h) = {e, cycPrev l h} := by
        ext j
        rw [hex, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h' | h')
          · exact Or.inl h'.1
          · exact Or.inr h'.1
        · rintro (rfl | h')
          · exact Or.inl ⟨rfl, heh⟩
          · exact Or.inr ⟨h', hp⟩
      rw [← card_exits, this]
      refine Finset.card_pair fun h' ↦ hee.2 ?_
      rw [h', (hv h hh).2.2.2.2.2]
      exact hh
    · refine Or.inl (hX.2.1.1 (le_antisymm ?_ hX.1))
      rw [← card_exits]
      refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
      rw [hex] at ha hb
      rw [(ha.resolve_right fun h' ↦ hp h'.2).1, (hb.resolve_right fun h' ↦ hp h'.2).1]
  · have heh : h = e := (key h).1 ⟨hh, hn⟩
    refine Or.inl (hX.2.1.1 (le_antisymm ?_ hX.1))
    rw [← card_exits]
    refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
    rw [hex, ← heh] at ha hb
    rw [(ha.resolve_left fun h' ↦ h'.2 h'.1).1, (hb.resolve_left fun h' ↦ h'.2 h'.1).1]

theorem s10EraseArcStatement (hC : S10CrossStatement) (hR : S10RevStatement) :
    S10EraseArcStatement := by
  intro ι _ l P h hl hP hh
  refine ⟨fun hhP h2 ↦ erase_arc hC hR hl hP hhP h2, fun hhP h2 ↦ ?_⟩
  have hPl := hP.subset
  have hlc : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  have hsub : insert h P ⊆ l.toFinset :=
    Finset.insert_subset (List.mem_toFinset.2 hh) hPl
  have hne : insert h P ≠ l.toFinset := fun h' ↦ by
    have := congrArg Finset.card h'
    rw [Finset.card_insert_of_notMem hhP] at this
    omega
  have hcard : 2 ≤ (l.toFinset \ P).card := by
    rw [Finset.card_sdiff_of_subset hPl]
    omega
  have hE : (l.toFinset \ P).erase h = l.toFinset \ insert h P := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
    tauto
  have hX := hC ι l _ hl hsub
  have hA := (hX.2.2 (Finset.insert_nonempty h P) hne).2.2
  rcases erase_arc hC hR hl (hP.compl hl) (Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hh, hhP⟩)
    hcard with h' | ⟨h3, h4, h5⟩
  · exact Or.inl (hA.2 (hE ▸ h'))
  · rw [hE, hX.2.1] at h5
    exact Or.inr ⟨(Finset.mem_sdiff.1 (Finset.mem_of_mem_erase h3)).2,
      (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase h4)).2, h5⟩

end S10Lsb
end SignedPermutationSnarks
end GraphPuzzles
