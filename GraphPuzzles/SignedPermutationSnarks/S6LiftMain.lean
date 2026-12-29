module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Common intervals after replacing several disjoint common intervals by single labels

The set `L*` in the proof of Proposition 2.5 of *Graph Puzzles V.8*. The two rows are treated
separately: for one cyclic row the intervals of `𝒥` are restored one at a time.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Lift

open Strip List

variable {ι : Type} [DecidableEq ι]

/-- An arc of a cyclic row is the first of two non-empty pieces of the row. -/
theorem isCycArc_iff_append {l : List ι} (hl : l.Nodup) {J : Finset ι} :
    IsCycArc l J ↔ ∃ u v, u ≠ [] ∧ v ≠ [] ∧ l ~r (u ++ v) ∧ u.toFinset = J := by
  rw [isCycArc_iff_isRotated]
  constructor
  · rintro ⟨hne, hlt, l', hr, hJ⟩
    have hlen := hr.perm.length_eq
    refine ⟨l'.take J.card, l'.drop J.card, ?_, ?_, by rwa [List.take_append_drop], hJ⟩
    · rintro h
      rw [h] at hJ
      exact hne.ne_empty hJ.symm
    · intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
  · rintro ⟨u, v, hu, hv, hr, rfl⟩
    have hn : (u ++ v).Nodup := hr.perm.nodup_iff.mp hl
    have hc : u.toFinset.card = u.length := List.toFinset_card_of_nodup hn.of_append_left
    have hlen := hr.perm.length_eq
    have := List.length_pos_iff.mpr hv
    rw [List.length_append] at hlen
    refine ⟨(List.toFinset_nonempty_iff u).mpr hu, by omega, u ++ v, hr, ?_⟩
    rw [hc, List.take_left]

omit [DecidableEq ι] in
/-- Two rotated lists are `a ++ b` and `b ++ a`. -/
theorem exists_append_of_isRotated {l l' : List ι} (h : l ~r l') :
    ∃ a b, l = a ++ b ∧ l' = b ++ a := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
  exact ⟨l.take n, l.drop n, (List.take_append_drop n l).symm,
    List.rotate_eq_drop_append_take hn⟩

omit [DecidableEq ι] in
/-- The filters of two rotated lists are rotated. -/
theorem isRotated_filter {l l' : List ι} (h : l ~r l') (p : ι → Bool) :
    l.filter p ~r l'.filter p := by
  obtain ⟨a, b, rfl, rfl⟩ := exists_append_of_isRotated h
  rw [List.filter_append, List.filter_append]
  exact List.isRotated_append

omit [DecidableEq ι] in
/-- Replacing every entry by a list respects rotation. -/
theorem isRotated_flatMap {l l' : List ι} (h : l ~r l') (f : ι → List ι) :
    l.flatMap f ~r l'.flatMap f := by
  obtain ⟨a, b, rfl, rfl⟩ := exists_append_of_isRotated h
  rw [List.flatMap_append, List.flatMap_append]
  exact List.isRotated_append

/-- One arc `I` of a cyclic row `l` is restored; `K` contains exactly one label of `I`. -/
theorem isCycArc_restore {l : List ι} (hl : l.Nodup) {I K L : Finset ι} (hI : IsCycArc l I)
    (hIK : (I ∩ K).card = 1) (hK : ∀ i ∈ l, i ∉ K → i ∈ I)
    (hL : IsCycArc (l.filter (· ∈ K)) L) :
    IsCycArc l (L ∪ if (I ∩ L).Nonempty then I else ∅) := by
  obtain ⟨w, x, -, -, hr, rfl⟩ := (isCycArc_iff_append hl).mp hI
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hIK
  have hn : (w ++ x).Nodup := hr.perm.nodup_iff.mp hl
  have hmem : ∀ i, i ∈ w ∧ i ∈ K ↔ i = k := fun i ↦ by
    simpa using Finset.ext_iff.mp hk i
  have hkw : k ∈ w := ((hmem k).mpr rfl).1
  have hdis : ∀ i ∈ w, i ∉ x := fun i hi hx ↦ (List.nodup_append.mp hn).2.2 i hi i hx rfl
  have hfw : w.filter (· ∈ K) = [k] := by
    have hnw := hn.of_append_left.filter (fun i ↦ decide (i ∈ K))
    apply List.perm_singleton.mp
    rw [List.perm_ext_iff_of_nodup hnw (List.nodup_singleton k)]
    intro i
    simpa using hmem i
  have hfx : x.filter (· ∈ K) = x := by
    rw [List.filter_eq_self]
    intro i hi
    by_contra h
    exact hdis i (List.mem_toFinset.mp (hK i (hr.perm.mem_iff.mpr (by simp [hi]))
      (by simpa using h))) hi
  obtain ⟨u, v, hu, hv, hr', rfl⟩ := (isCycArc_iff_append (hl.filter _)).mp hL
  have h1 : (k :: x) ~r (u ++ v) := by
    have := isRotated_filter hr (fun i ↦ decide (i ∈ K))
    rw [List.filter_append, hfw, hfx] at this
    exact this.symm.trans hr'
  let f : ι → List ι := fun i ↦ if i = k then w else [i]
  have hf : ∀ i, f i ≠ [] := by
    intro i
    by_cases h : i = k
    · simpa [f, h] using List.ne_nil_of_mem hkw
    · simp [f, h]
  have hfne : ∀ y : List ι, y ≠ [] → y.flatMap f ≠ [] := by
    intro y hy h
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil y hy
    exact hf i (List.flatMap_eq_nil_iff.mp h i hi)
  have hfl : (k :: x).flatMap f = w ++ x := by
    have : ∀ y : List ι, k ∉ y → y.flatMap f = y := by
      intro y
      induction y with
      | nil => simp
      | cons a y ih =>
        intro hy
        rw [List.mem_cons, not_or] at hy
        simp [f, Ne.symm hy.1, ih hy.2]
    rw [List.flatMap_cons, this x (hdis k hkw)]
    simp [f]
  refine (isCycArc_iff_append hl).mpr ⟨u.flatMap f, v.flatMap f, hfne u hu, hfne v hv, ?_, ?_⟩
  · rw [← List.flatMap_append]
    exact hr.trans (hfl ▸ isRotated_flatMap h1 f)
  · have huK : ∀ i ∈ u, i ∈ K := fun i hi ↦ by
      have : i ∈ l.filter (· ∈ K) := hr'.perm.mem_iff.mpr (by simp [hi])
      simpa using (List.mem_filter.mp this).2
    have hiff : (w.toFinset ∩ u.toFinset).Nonempty ↔ k ∈ u := by
      constructor
      · rintro ⟨i, hi⟩
        simp only [Finset.mem_inter, List.mem_toFinset] at hi
        exact (hmem i).mp ⟨hi.1, huK i hi.2⟩ ▸ hi.2
      · exact fun h ↦ ⟨k, by simp [h, hkw]⟩
    ext i
    simp only [hiff, List.mem_toFinset, List.mem_flatMap, Finset.mem_union]
    constructor
    · rintro ⟨a, ha, hi⟩
      by_cases h : a = k
      · subst h
        simp only [f, ↓reduceIte] at hi
        simp [ha, hi]
      · simp only [f, h, ↓reduceIte, List.mem_singleton] at hi
        exact .inl (hi ▸ ha)
    · rintro (hi | hi)
      · by_cases h : i = k
        · exact ⟨i, hi, by simp [f, h, hkw]⟩
        · exact ⟨i, hi, by simp [f, h]⟩
      · split_ifs at hi with h
        · exact ⟨k, h, by simpa [f] using hi⟩
        · simp at hi

/-- The trace of an arc on a subset of the labels that contains it is an arc of the smaller
row, if another label remains. -/
theorem isCycArc_filter {l : List ι} (hl : l.Nodup) {I K : Finset ι} (hI : IsCycArc l I)
    (hIK : I ⊆ K) (hK : ∃ i ∈ l, i ∈ K ∧ i ∉ I) : IsCycArc (l.filter (· ∈ K)) I := by
  obtain ⟨u, v, hu, -, hr, rfl⟩ := (isCycArc_iff_append hl).mp hI
  have hfu : u.filter (· ∈ K) = u := by
    rw [List.filter_eq_self]
    exact fun i hi ↦ by simpa using hIK (List.mem_toFinset.mpr hi)
  refine (isCycArc_iff_append (hl.filter _)).mpr ⟨u, v.filter (· ∈ K), hu, ?_, ?_, rfl⟩
  · obtain ⟨i, hi, hiK, hiu⟩ := hK
    have : i ∈ u ++ v := hr.perm.mem_iff.mp hi
    have hiv : i ∈ v := (List.mem_append.mp this).resolve_left (by simpa using hiu)
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hiv, by simpa using hiK⟩)
  · have := isRotated_filter hr (fun i ↦ decide (i ∈ K))
    rwa [List.filter_append, hfu] at this

/-- The statement for one cyclic row. -/
theorem isCycArc_lift {l : List ι} (hl : l.Nodup) (𝒥 : Finset (Finset ι)) :
    ∀ K L : Finset ι, (∀ I ∈ 𝒥, IsCycArc l I) →
      (∀ I ∈ 𝒥, ∀ J ∈ 𝒥, I ≠ J → Disjoint I J) → (∀ I ∈ 𝒥, (I ∩ K).card = 1) →
      (∀ i ∈ l, i ∉ K → ∃ I ∈ 𝒥, i ∈ I) → IsCycArc (l.filter (· ∈ K)) L →
      IsCycArc l (L ∪ 𝒥.biUnion fun I ↦ if (I ∩ L).Nonempty then I else ∅) := by
  induction 𝒥 using Finset.induction_on with
  | empty =>
    intro K L _ _ _ hK hL
    have : l.filter (· ∈ K) = l := by
      rw [List.filter_eq_self]
      intro i hi
      by_contra h
      obtain ⟨I, hI, -⟩ := hK i hi (by simpa using h)
      simp at hI
    rw [this] at hL
    simpa using hL
  | insert I 𝒥 hI𝒥 ih =>
    intro K L hA hD h1 hK hL
    have hII := Finset.mem_insert_self I 𝒥
    have hdis : ∀ J ∈ 𝒥, Disjoint J I := fun J hJ ↦
      hD J (Finset.mem_insert_of_mem hJ) I hII (fun h ↦ hI𝒥 (h ▸ hJ))
    have hint : ∀ J ∈ 𝒥, ∀ X Y : Finset ι, Y ⊆ I → J ∩ (X ∪ Y) = J ∩ X := by
      intro J hJ X Y hY
      rw [Finset.inter_union_distrib_left,
        Finset.disjoint_iff_inter_eq_empty.mp ((hdis J hJ).mono_right hY), Finset.union_empty]
    -- the label set and the arc after `I` is restored
    set K' := K ∪ I with hK'
    set Y : Finset ι := if (I ∩ L).Nonempty then I else ∅ with hY
    have hYI : Y ⊆ I := by
      rw [hY]
      split_ifs
      · exact subset_rfl
      · exact Finset.empty_subset I
    have hff : (l.filter (· ∈ K')).filter (· ∈ K) = l.filter (· ∈ K) := by
      rw [List.filter_filter]
      refine List.filter_congr fun i _ ↦ ?_
      by_cases h : i ∈ K <;> simp [h, hK']
    have hother : ∃ i ∈ l, i ∈ K' ∧ i ∉ I := by
      by_contra hcon
      push Not at hcon
      have hsub : (l.filter (· ∈ K)).toFinset ⊆ I ∩ K := by
        intro i hi
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
        exact Finset.mem_inter.mpr ⟨hcon i hi.1 (Finset.mem_union_left _ hi.2), hi.2⟩
      have hle := Finset.card_le_card hsub
      rw [h1 I hII, List.toFinset_card_of_nodup (hl.filter _)] at hle
      have h2 := hL.1.card_pos
      have h3 := hL.2.1
      omega
    have hstep : IsCycArc (l.filter (· ∈ K')) (L ∪ Y) := by
      refine isCycArc_restore (hl.filter _)
        (isCycArc_filter hl (hA I hII) Finset.subset_union_right hother) (h1 I hII) ?_
        (hff.symm ▸ hL)
      intro i hi hiK
      have : i ∈ K' := by simpa using (List.mem_filter.mp hi).2
      exact (Finset.mem_union.mp this).resolve_left hiK
    have key := ih K' (L ∪ Y) (fun J hJ ↦ hA J (Finset.mem_insert_of_mem hJ))
      (fun J hJ J' hJ' ↦ hD J (Finset.mem_insert_of_mem hJ) J' (Finset.mem_insert_of_mem hJ'))
      (fun J hJ ↦ by rw [hint J hJ K I subset_rfl]; exact h1 J (Finset.mem_insert_of_mem hJ))
      (fun i hi hiK ↦ by
        rw [hK', Finset.mem_union, not_or] at hiK
        obtain ⟨J, hJ, hiJ⟩ := hK i hi hiK.1
        rcases Finset.mem_insert.mp hJ with rfl | hJ
        · exact absurd hiJ hiK.2
        · exact ⟨J, hJ, hiJ⟩) hstep
    have hU : (𝒥.biUnion fun J ↦ if (J ∩ (L ∪ Y)).Nonempty then J else ∅) =
        𝒥.biUnion fun J ↦ if (J ∩ L).Nonempty then J else ∅ :=
      Finset.biUnion_congr rfl fun J hJ ↦ by rw [hint J hJ L Y hYI]
    rwa [hU, Finset.union_assoc, hY, ← Finset.biUnion_insert (s := 𝒥) (a := I)
      (t := fun J ↦ if (J ∩ L).Nonempty then J else ∅)] at key

/-- Common intervals of the display in which disjoint common intervals are replaced by single
labels give common intervals of the original display. -/
theorem s6LiftCIStatement : S6LiftCIStatement := by
  intro ι _ T 𝒥 K L hA hD _ h1 hK hL
  exact ⟨isCycArc_lift T.nodup 𝒥 K L (fun I hI ↦ (hA I hI).1) hD h1 hK hL.1,
    isCycArc_lift (T.perm.nodup_iff.mp T.nodup) 𝒥 K L (fun I hI ↦ (hA I hI).2) hD h1
      (fun i hi ↦ hK i (T.perm.mem_iff.mpr hi)) hL.2⟩

end S6Lift
end SignedPermutationSnarks
end GraphPuzzles
