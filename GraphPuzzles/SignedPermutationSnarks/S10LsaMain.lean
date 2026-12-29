module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Runs of a set of labels in a cyclic order (Section 10)

* `s10CrossStatement`: the number of edges of a circuit that leave a set is twice the number of
  its runs, a set and its complement have the same number of runs, and the arcs are the sets with
  one run.
* `s10RevStatement`: reversing a cyclic order exchanges next and previous labels and keeps arcs
  and runs.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Lsa

variable {ι : Type} [DecidableEq ι] {l : List ι}

/-! ## Next and previous labels -/

theorem cycNext_getElem (hl : l.Nodup) {k : ℕ} (hk : k < l.length) :
    cycNext l l[k] = l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  have hm : (k + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  simp [cycNext, hl.idxOf_getElem, List.getD_eq_getElem?_getD, hm]

theorem cycNext_getElem_succ (hl : l.Nodup) {k : ℕ} (hk : k + 1 < l.length) :
    cycNext l l[k] = l[k + 1] := by
  rw [cycNext_getElem hl (by omega)]
  simp only [Nat.mod_eq_of_lt hk]

theorem cycPrev_getElem (hl : l.Nodup) {k : ℕ} (hk : k < l.length) :
    cycPrev l l[k] = l[(k + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  have hm : (k + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  simp [cycPrev, hl.idxOf_getElem, List.getD_eq_getElem?_getD, hm]

theorem cycNext_mem (hl : l.Nodup) {i : ι} (hi : i ∈ l) : cycNext l i ∈ l := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
  rw [cycNext_getElem hl hk]
  exact List.getElem_mem _

theorem cycPrev_mem (hl : l.Nodup) {i : ι} (hi : i ∈ l) : cycPrev l i ∈ l := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
  rw [cycPrev_getElem hl hk]
  exact List.getElem_mem _

theorem cycPrev_cycNext (hl : l.Nodup) {i : ι} (hi : i ∈ l) : cycPrev l (cycNext l i) = i := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
  rw [cycNext_getElem hl hk, cycPrev_getElem hl, hl.getElem_inj_iff]
  rcases Nat.lt_or_ge (k + 1) l.length with h | h
  · rw [Nat.mod_eq_of_lt h, show k + 1 + l.length - 1 = k + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]
  · rw [show k + 1 = l.length by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cycNext_cycPrev (hl : l.Nodup) {i : ι} (hi : i ∈ l) : cycNext l (cycPrev l i) = i := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
  rw [cycPrev_getElem hl hk, cycNext_getElem hl, hl.getElem_inj_iff, Nat.mod_add_mod,
    show k + l.length - 1 + 1 = k + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem cycNext_inj (hl : l.Nodup) {i j : ι} (hi : i ∈ l) (hj : j ∈ l)
    (h : cycNext l i = cycNext l j) : i = j := by
  rw [← cycPrev_cycNext hl hi, h, cycPrev_cycNext hl hj]

theorem cycNext_reverse (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycNext l.reverse i = cycPrev l i := by
  have hk := List.idxOf_lt_length_iff.2 hi
  have hr := idxOf_reverse hl hi
  unfold cycNext cycPrev
  rw [hr, List.length_reverse]
  generalize l.idxOf i = k at hk
  have hm : (l.length - 1 - k + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hidx : l.length - 1 - (l.length - 1 - k + 1) % l.length = (k + l.length - 1) % l.length := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · have e1 : l.length - 1 - 0 + 1 = l.length := by omega
      have e2 : 0 + l.length - 1 = l.length - 1 := by omega
      rw [e1, e2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
    · have e1 : l.length - 1 - k + 1 = l.length - k := by omega
      have e2 : k + l.length - 1 = (k - 1) + l.length := by omega
      rw [e1, e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse hm, hidx]

theorem cycPrev_reverse (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycPrev l.reverse i = cycNext l i := by
  have h := cycNext_reverse (List.nodup_reverse.2 hl) (List.mem_reverse.2 hi)
  rw [List.reverse_reverse] at h
  exact h.symm

theorem cycNext_rotate (hl : l.Nodup) (r : ℕ) {i : ι} (hi : i ∈ l) :
    cycNext (l.rotate r) i = cycNext l i := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_rotate (n := r) |>.2 hi)
  have hk' : k < l.length := by simpa using hk
  rw [cycNext_getElem (List.nodup_rotate.2 hl) hk, List.getElem_rotate, List.getElem_rotate,
    cycNext_getElem hl, hl.getElem_inj_iff]
  rw [List.length_rotate, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

theorem cycAdj_iff (hl : l.Nodup) {i j : ι} :
    Strip.CycAdj l i j ↔ i ∈ l ∧ i ≠ j ∧ (j = cycNext l i ∨ j = cycPrev l i) := by
  have key : ∀ {a b : ι}, a ∈ l → b ∈ l →
      ((l.idxOf a + 1) % l.length = l.idxOf b ↔ b = cycNext l a) := by
    intro a b ha hb
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hb
    rw [cycNext_getElem hl hp, hl.idxOf_getElem, hl.idxOf_getElem, hl.getElem_inj_iff]
    exact eq_comm
  constructor
  · rintro ⟨hi, hj, hne, h | h⟩
    · exact ⟨hi, hne, Or.inl ((key hi hj).1 h)⟩
    · refine ⟨hi, hne, Or.inr ?_⟩
      rw [(key hj hi).1 h, cycPrev_cycNext hl hj]
  · rintro ⟨hi, hne, rfl | rfl⟩
    · exact ⟨hi, cycNext_mem hl hi, hne, Or.inl ((key hi (cycNext_mem hl hi)).2 rfl)⟩
    · exact ⟨hi, cycPrev_mem hl hi, hne,
        Or.inr ((key (cycPrev_mem hl hi) hi).2 (cycNext_cycPrev hl hi).symm)⟩

/-! ## Reversal -/

theorem s10RevStatement : S10RevStatement := by
  intro ι _ l hl
  refine ⟨fun i hi ↦ ⟨cycNext_reverse hl hi, cycPrev_reverse hl hi, cycNext_mem hl hi,
    cycPrev_mem hl hi, cycPrev_cycNext hl hi, cycNext_cycPrev hl hi⟩,
    fun P ↦ Strip.isCycArc_reverse, fun X P ↦ ?_, fun i j ↦ cycAdj_iff hl⟩
  unfold S10IsRun
  rw [Strip.isCycArc_reverse]
  refine and_congr_right fun hP ↦ and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
  have hil : i ∈ l := List.mem_toFinset.1 (hP.subset hi)
  rw [cycNext_reverse hl hil, cycPrev_reverse hl hil]
  exact and_comm

/-! ## Runs -/

/-- As many edges enter a set as leave it. -/
theorem card_enter (hl : l.Nodup) {X : Finset ι} (hX : X ⊆ l.toFinset) :
    (l.toFinset.filter fun i ↦ i ∉ X ∧ cycNext l i ∈ X).card = S10runs l X := by
  have h1 : (l.toFinset.filter fun i ↦ cycNext l i ∈ X).card = X.card := by
    refine Finset.card_bij (fun i _ ↦ cycNext l i) (fun i hi ↦ (Finset.mem_filter.1 hi).2)
      (fun i hi j hj h ↦ ?_) fun j hj ↦ ?_
    · exact cycNext_inj hl (List.mem_toFinset.1 (Finset.mem_filter.1 hi).1)
        (List.mem_toFinset.1 (Finset.mem_filter.1 hj).1) h
    · have hjl := List.mem_toFinset.1 (hX hj)
      refine ⟨cycPrev l j, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (cycPrev_mem hl hjl), ?_⟩,
        cycNext_cycPrev hl hjl⟩
      rwa [cycNext_cycPrev hl hjl]
  have h2 := Finset.card_filter_add_card_filter_not (s := X) (fun i ↦ cycNext l i ∈ X)
  have h3 := Finset.card_filter_add_card_filter_not
    (s := l.toFinset.filter fun i ↦ cycNext l i ∈ X) (fun i ↦ i ∈ X)
  have h4 : ((l.toFinset.filter fun i ↦ cycNext l i ∈ X).filter fun i ↦ i ∈ X) =
      X.filter fun i ↦ cycNext l i ∈ X := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hX h.1, h.2⟩, h.1⟩⟩
  have h5 : ((l.toFinset.filter fun i ↦ cycNext l i ∈ X).filter fun i ↦ ¬ i ∈ X) =
      l.toFinset.filter fun i ↦ i ∉ X ∧ cycNext l i ∈ X := by
    ext i
    simp only [Finset.mem_filter]
    tauto
  rw [h4, h5] at h3
  unfold S10runs
  omega

theorem card_cross (hl : l.Nodup) {X : Finset ι} (hX : X ⊆ l.toFinset) :
    (l.toFinset.filter fun i ↦ ¬ (i ∈ X ↔ cycNext l i ∈ X)).card = 2 * S10runs l X := by
  have h : (l.toFinset.filter fun i ↦ ¬ (i ∈ X ↔ cycNext l i ∈ X)) =
      (X.filter fun i ↦ cycNext l i ∉ X) ∪
        l.toFinset.filter fun i ↦ i ∉ X ∧ cycNext l i ∈ X := by
    ext i
    have := @hX i
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [h, Finset.card_union_of_disjoint, card_enter hl hX, two_mul]
  · rfl
  · refine Finset.disjoint_left.2 fun i hi hi' ↦ ?_
    exact (Finset.mem_filter.1 hi').2.1 (Finset.mem_filter.1 hi).1

theorem runs_compl (hl : l.Nodup) {X : Finset ι} (hX : X ⊆ l.toFinset) :
    S10runs l (l.toFinset \ X) = S10runs l X := by
  rw [← card_enter hl hX]
  unfold S10runs
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hi, hiX⟩, h⟩
    exact ⟨hi, hiX, by_contra fun h' ↦ h ⟨cycNext_mem hl hi, h'⟩⟩
  · rintro ⟨hi, hiX, h⟩
    exact ⟨⟨hi, hiX⟩, fun h' ↦ h'.2 h⟩

theorem runs_rotate (hl : l.Nodup) (r : ℕ) {X : Finset ι} (hX : X ⊆ l.toFinset) :
    S10runs (l.rotate r) X = S10runs l X := by
  unfold S10runs
  congr 1
  refine Finset.filter_congr fun i hi ↦ ?_
  rw [cycNext_rotate hl r (List.mem_toFinset.1 (hX hi))]

/-- A set closed under next labels is empty or everything. -/
theorem runs_pos (hl : l.Nodup) {X : Finset ι} (hX : X ⊆ l.toFinset) (h0 : X.Nonempty)
    (h1 : X ≠ l.toFinset) : 1 ≤ S10runs l X := by
  by_contra h
  have hz : X.filter (fun i ↦ cycNext l i ∉ X) = ∅ := Finset.card_eq_zero.1 (by
    unfold S10runs at h; omega)
  have hcl : ∀ i ∈ X, cycNext l i ∈ X := fun i hi ↦ by
    by_contra h'
    have : i ∈ X.filter (fun i ↦ cycNext l i ∉ X) := Finset.mem_filter.2 ⟨hi, h'⟩
    rw [hz] at this
    exact Finset.notMem_empty _ this
  obtain ⟨x, hx⟩ := h0
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 (hX hx))
  have key : ∀ t, l[(p + t) % l.length]'(Nat.mod_lt _ (by omega)) ∈ X := by
    intro t
    induction t with
    | zero => simpa only [Nat.add_zero, Nat.mod_eq_of_lt hp] using hx
    | succ t ih =>
      have := hcl _ ih
      rw [cycNext_getElem hl] at this
      simpa only [Nat.mod_add_mod, Nat.add_assoc] using this
  refine h1 (Finset.Subset.antisymm hX fun j hj ↦ ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hj)
  have := key (q + l.length - p)
  simpa only [show p + (q + l.length - p) = q + l.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hq] using this

theorem mem_take_iff (hl : l.Nodup) {m k : ℕ} (hk : k < l.length) :
    l[k] ∈ (l.take m).toFinset ↔ k < m := by
  rw [List.mem_toFinset, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [hl.getElem_inj_iff] at h
    omega
  · exact fun h ↦ ⟨k, by omega, rfl⟩

/-- An arc has one run. -/
theorem runs_of_arc (hl : l.Nodup) {X : Finset ι} (h : Strip.IsCycArc l X) : S10runs l X = 1 := by
  have hX := h.subset
  obtain ⟨h0, h1, r, hr⟩ := h
  rw [← runs_rotate hl r hX]
  have hl' : (l.rotate r).Nodup := List.nodup_rotate.2 hl
  have h1' : X.card < (l.rotate r).length := by simpa using h1
  have hX' : X ⊆ (l.rotate r).toFinset := fun i hi ↦ by simpa using hX hi
  generalize l.rotate r = l' at *
  have hc : 0 < X.card := h0.card_pos
  have hmem : ∀ k (hk : k < l'.length), l'[k] ∈ X ↔ k < X.card := fun k hk ↦ by
    have := mem_take_iff (m := X.card) hl' hk
    rwa [hr] at this
  refine Finset.card_eq_one.2 ⟨l'[X.card - 1], ?_⟩
  ext i
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hn⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 (hX' hi))
    have hkc := (hmem k hk).1 hi
    rw [cycNext_getElem_succ hl' (by omega), hmem] at hn
    rw [hl'.getElem_inj_iff]
    omega
  · rintro rfl
    refine ⟨(hmem _ _).2 (by omega), ?_⟩
    rw [cycNext_getElem_succ hl' (by omega), hmem]
    omega

/-- A set with one run is an arc. -/
theorem arc_of_runs (hl : l.Nodup) {X : Finset ι} (hX : X ⊆ l.toFinset) (hne : X ≠ l.toFinset)
    (h : S10runs l X = 1) : Strip.IsCycArc l X := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
  have hxm : x ∈ X ∧ cycNext l x ∉ X := Finset.mem_filter.1 (hx ▸ Finset.mem_singleton_self x)
  have huniq : ∀ i ∈ X, cycNext l i ∉ X → i = x := fun i hi hn ↦
    Finset.mem_singleton.1 (hx ▸ Finset.mem_filter.2 ⟨hi, hn⟩)
  obtain ⟨p, hp, hpx⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 (hX hxm.1))
  -- the rotation in which `x` is the last label
  have hl' : (l.rotate (p + 1)).Nodup := List.nodup_rotate.2 hl
  have hlen : (l.rotate (p + 1)).length = l.length := List.length_rotate ..
  have hnext : ∀ i ∈ X, cycNext (l.rotate (p + 1)) i = cycNext l i := fun i hi ↦
    cycNext_rotate hl _ (List.mem_toFinset.1 (hX hi))
  have hlast : ∀ h : l.length - 1 < (l.rotate (p + 1)).length,
      (l.rotate (p + 1))[l.length - 1] = x := by
    intro _
    rw [List.getElem_rotate, ← hpx, hl.getElem_inj_iff,
      show l.length - 1 + (p + 1) = p + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  have hts : (l.rotate (p + 1)).toFinset = l.toFinset := by ext; simp
  rw [← Strip.isCycArc_rotate (p + 1)]
  rw [← hts] at hX hne
  generalize l.rotate (p + 1) = l' at *
  have hstep : ∀ k (hk : k + 1 < l'.length), l'[k] ∈ X → l'[k + 1] ∈ X := by
    intro k hk hkX
    by_contra hn
    rw [← cycNext_getElem_succ hl' hk, hnext _ hkX] at hn
    have := huniq _ hkX hn
    rw [← hlast (by omega), hl'.getElem_inj_iff] at this
    omega
  have hex : ∃ m, ∃ hm : m < l'.length, l'[m] ∈ X :=
    ⟨l.length - 1, by omega, by rw [hlast (by omega)]; exact hxm.1⟩
  classical
  obtain ⟨hm, hmX⟩ := Nat.find_spec hex
  have hmin : ∀ k (hk : k < l'.length), k < Nat.find hex → l'[k] ∉ X := fun k hk hlt hkX ↦
    Nat.find_min hex hlt ⟨hk, hkX⟩
  generalize Nat.find hex = m at *
  have hmem : ∀ k (hk : k < l'.length), l'[k] ∈ X ↔ m ≤ k := by
    intro k hk
    refine ⟨fun hkX ↦ by_contra fun h' ↦ hmin k hk (by omega) hkX, fun hmk ↦ ?_⟩
    induction k, hmk using Nat.le_induction with
    | base => exact hmX
    | succ k hmk ih => exact hstep k hk (ih (by omega))
  have hcompl : l'.toFinset \ X = (l'.take m).toFinset := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hi1)
      rw [hmem] at hi2
      exact (mem_take_iff hl' hk).2 (by omega)
    · intro hi
      have hi1 : i ∈ l' := List.mem_of_mem_take (List.mem_toFinset.1 hi)
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi1
      have := (mem_take_iff hl' hk).1 hi
      refine Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hi1, ?_⟩
      rw [hmem]
      omega
  have hcard : (l'.toFinset \ X).card = m := by
    rw [hcompl, List.toFinset_card_of_nodup (hl'.sublist (List.take_sublist _ _)),
      List.length_take]
    omega
  have harc : Strip.IsCycArc l' (l'.toFinset \ X) := by
    refine ⟨?_, by omega, 0, ?_⟩
    · rw [Finset.sdiff_nonempty]
      exact fun h' ↦ hne (Finset.Subset.antisymm hX h')
    · rw [List.rotate_zero, hcard, hcompl]
  have := harc.compl hl'
  rwa [Finset.sdiff_sdiff_eq_self hX] at this

theorem s10CrossStatement : S10CrossStatement := by
  intro ι _ l X hl hX
  refine ⟨card_cross hl hX, runs_compl hl hX, fun h0 h1 ↦ ⟨runs_pos hl hX h0 h1,
    ⟨arc_of_runs hl hX h1, runs_of_arc hl⟩, fun h ↦ h.compl hl, fun h ↦ ?_⟩⟩
  have := h.compl hl
  rwa [Finset.sdiff_sdiff_eq_self hX] at this

end S10Lsa
end SignedPermutationSnarks
end GraphPuzzles
