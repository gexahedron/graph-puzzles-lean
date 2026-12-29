module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: transitions (Section 10, proof of Proposition 10.3)

* `exists_posRun`: an arc of `C_B` without a break inside lies in a positive run.
* `eq_card_le`: the labels `i` such that the `B`-edge from `i` to the next label is a break.
* `runs_add_le`: the number of `B`-runs of `X` and `W` in terms of transitions.
* `s10TransStatement`: the alternative (A), (B).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Trn

open Strip

variable {ι : Type} [DecidableEq ι]

theorem len_beta (T : Strip ι) : T.β.length = T.len := T.perm.length_eq.symm

theorem nodup_beta (T : Strip ι) : T.β.Nodup := T.perm.nodup_iff.mp T.nodup

theorem labels_eq (T : Strip ι) : T.labels = T.β.toFinset := by
  ext i
  simp only [Strip.labels, List.mem_toFinset, T.perm.mem_iff]

theorem cycNext_getElem {l : List ι} (hl : l.Nodup) {k : ℕ} (hk : k < l.length) :
    cycNext l l[k] = l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  have h : (k + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  unfold cycNext
  rw [hl.idxOf_getElem k hk]
  simp [List.getD, h]

/-- A break at the position `k` gives equal bits at the positions `k` and `k + 1`. -/
theorem break_iff (hB : S9BreakBitStatement) {T : Strip ι} (hodd : Odd T.len) {k : ℕ}
    (hk : k < T.β.length) :
    T.IsBreakAt k ↔ T.bitR T.β[k] =
      T.bitR (T.β[(k + 1) % T.β.length]'(Nat.mod_lt _ (by omega))) := by
  have h := (hB ι T hodd).1 T.β[k] (T.perm.mem_iff.mpr (List.getElem_mem hk))
  rw [cycNext_getElem (nodup_beta T) hk] at h
  unfold Strip.rkB at h
  rwa [(nodup_beta T).idxOf_getElem k hk] at h

theorem bAdj_getElem {T : Strip ι} (h2 : 2 ≤ T.β.length) {k : ℕ} (hk : k < T.β.length) :
    T.BAdj T.β[k] (T.β[(k + 1) % T.β.length]'(Nat.mod_lt _ (by omega))) := by
  have hn := nodup_beta T
  have h : (k + 1) % T.β.length < T.β.length := Nat.mod_lt _ (by omega)
  refine ⟨List.getElem_mem _, List.getElem_mem _, ?_, Or.inl ?_⟩
  · intro he
    have := (hn.getElem_inj_iff).mp he
    rcases Nat.lt_or_ge (k + 1) T.β.length with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this; omega
    · have h'' : k + 1 = T.β.length := by omega
      rw [h'', Nat.mod_self] at this; omega
  · rw [hn.idxOf_getElem k hk, hn.idxOf_getElem _ h]

theorem mem_take_rotate {l : List ι} {s m : ℕ} (hm : m ≤ l.length) {i : ι} :
    i ∈ ((l.rotate s).take m).toFinset ↔
      ∃ j, ∃ h : j < m, l[(j + s) % l.length]'(Nat.mod_lt _ (by omega)) = i := by
  rw [List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, he⟩
    have hj' : j < m := by
      rw [List.length_take] at hj; omega
    refine ⟨j, hj', ?_⟩
    rw [List.getElem_take, List.getElem_rotate] at he
    exact he
  · rintro ⟨j, hj, he⟩
    refine ⟨j, by rw [List.length_take, List.length_rotate]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_rotate]
    exact he

/-- An arc of `C_B` that contains no break is contained in a positive run. -/
theorem exists_posRun (hB : S9BreakBitStatement) {T : Strip ι} (hodd : Odd T.len)
    (h2 : 2 ≤ T.len) (hbr : 0 < T.breaks) {Y : Finset ι} (hY : IsCycArc T.β Y)
    (hin : ∀ i ∈ Y, ∀ j ∈ Y, T.BAdj i j → T.bitR i ≠ T.bitR j) :
    ∃ P, T.IsPosRun P ∧ Y ⊆ P := by
  classical
  have hL := len_beta T
  obtain ⟨hne, hlt, s₀, hs₀⟩ := hY
  have hn : 0 < T.len := by omega
  -- a break exists
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hbr
  rw [Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨hkn, hkb⟩ := hk
  -- the last break before the arc
  have hex : ∃ m, 1 ≤ m ∧ m ≤ T.len ∧ T.IsBreakAt ((s₀ % T.len + T.len - m) % T.len) := by
    have h0 : s₀ % T.len < T.len := Nat.mod_lt _ hn
    rcases Nat.lt_or_ge k (s₀ % T.len) with h | h
    · refine ⟨s₀ % T.len - k, by omega, by omega, ?_⟩
      have : s₀ % T.len + T.len - (s₀ % T.len - k) = k + T.len := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkn]
      exact hkb
    · refine ⟨s₀ % T.len + T.len - k, by omega, by omega, ?_⟩
      have : s₀ % T.len + T.len - (s₀ % T.len + T.len - k) = k := by omega
      rw [this, Nat.mod_eq_of_lt hkn]
      exact hkb
  set c := s₀ % T.len with hc
  have hcn : c < T.len := Nat.mod_lt _ hn
  let m' := Nat.find hex
  obtain ⟨hm1, hmn, hmb⟩ : 1 ≤ m' ∧ m' ≤ T.len ∧ T.IsBreakAt ((c + T.len - m') % T.len) :=
    Nat.find_spec hex
  have hmin' : ∀ a, 1 ≤ a → a < m' → ¬ T.IsBreakAt ((c + T.len - a) % T.len) := by
    intro a ha hlt' hb
    exact Nat.find_min hex hlt' ⟨ha, by omega, hb⟩
  -- the first break after the first label of the arc
  have hex2 : ∃ m, T.IsBreakAt ((c + m) % T.len) :=
    ⟨T.len - m', by rw [show c + (T.len - m') = c + T.len - m' by omega]; exact hmb⟩
  let m := Nat.find hex2
  have hb2 : T.IsBreakAt ((c + m) % T.len) := Nat.find_spec hex2
  have hmin : ∀ a, a < m → ¬ T.IsBreakAt ((c + a) % T.len) := fun a ha ↦ Nat.find_min hex2 ha
  have hmle : m ≤ T.len - m' :=
    Nat.find_min' hex2 (by rw [show c + (T.len - m') = c + T.len - m' by omega]; exact hmb)
  have hmem : ∀ i, i ∈ Y ↔ ∃ j, ∃ h : j < Y.card,
      T.β[(j + s₀) % T.β.length]'(Nat.mod_lt _ (by omega)) = i := by
    intro i
    conv_lhs => rw [← hs₀]
    exact mem_take_rotate (by omega)
  have hmY : Y.card ≤ m + 1 := by
    by_contra hcon
    have hp : (c + m) % T.len < T.β.length := by rw [hL]; exact Nat.mod_lt _ hn
    have h1 := (break_iff hB hodd hp).mp hb2
    refine hin _ ((hmem _).mpr ⟨m, by omega, ?_⟩) _ ((hmem _).mpr ⟨m + 1, by omega, ?_⟩)
      (bAdj_getElem (by omega) hp) h1
    · congr 1
      rw [hL, hc, Nat.mod_add_mod, Nat.add_comm]
    · congr 1
      rw [hL, hc, Nat.mod_add_mod, Nat.add_assoc (s₀ % T.len),
        Nat.mod_add_mod]
      congr 1
      omega
  let s := (c + T.len - m' + 1) % T.len
  have hs : s = (c + T.len - m' + 1) % T.len := rfl
  have key : ∀ a, (s + a) % T.len = (c + T.len - m' + 1 + a) % T.len := fun a ↦ by
    rw [hs, Nat.mod_add_mod]
  refine ⟨((T.β.rotate s).take (m + m')).toFinset, ⟨s, m + m', Nat.mod_lt _ hn, by omega,
    by omega, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [key]
    rcases Nat.lt_or_ge (j + 1) m' with h | h
    · have := hmin' (m' - 1 - j) (by omega) (by omega)
      rwa [show c + T.len - (m' - 1 - j) = c + T.len - m' + 1 + j by omega] at this
    · have := hmin (j + 1 - m') (by omega)
      rwa [← Nat.add_mod_right,
        show c + (j + 1 - m') + T.len = c + T.len - m' + 1 + j by omega] at this
  · rw [show s + (m + m') - 1 = s + (m + m' - 1) by omega, key,
      show c + T.len - m' + 1 + (m + m' - 1) = c + m + T.len by omega, Nat.add_mod_right]
    exact hb2
  · rw [show s + T.len - 1 = s + (T.len - 1) by omega, key,
      show c + T.len - m' + 1 + (T.len - 1) = c + T.len - m' + T.len by omega,
      Nat.add_mod_right]
    exact hmb
  · intro i hi
    obtain ⟨j, hj, he⟩ := (hmem i).mp hi
    refine (mem_take_rotate (by omega)).mpr ⟨j + m' - 1, by omega, ?_⟩
    rw [← he]
    congr 1
    rw [hL, Nat.add_comm _ s, key,
      show c + T.len - m' + 1 + (j + m' - 1) = c + j + T.len by omega, Nat.add_mod_right, hc,
      Nat.mod_add_mod, Nat.add_comm]

/-- An arc of both circuits without a break inside, with at least two labels and at least two
labels outside, is a positive run of even size (for `D = 3`). -/
theorem posRun_of_arc (hA : S9ThreeAStatement) (hB : S9BreakBitStatement) {T : Strip ι}
    (h1 : T.H1) (h3 : T.H3) (h4 : T.H4) (hD : T.breaks = 3) {Y : Finset ι}
    (hYA : IsCycArc T.α Y) (hYB : IsCycArc T.β Y) (hc : 2 ≤ Y.card) (hc' : Y.card + 2 ≤ T.len)
    (hin : ∀ i ∈ Y, ∀ j ∈ Y, T.BAdj i j → T.bitR i ≠ T.bitR j) :
    T.IsPosRun Y ∧ Even Y.card := by
  have h5 := h1.five
  obtain ⟨P, hP, hsub⟩ := exists_posRun hB h1.odd (by omega) (by omega) hYB hin
  obtain ⟨he, hev⟩ := hA ι T Y P h1 h3 h4 hD ⟨⟨hYA, hYB⟩, hc, hc'⟩ hP hsub
  exact ⟨he ▸ hP, hev⟩

/-- There are at most `D` labels whose bit equals the bit of the next label of `C_B`. -/
theorem eq_card_le (hB : S9BreakBitStatement) {T : Strip ι} (hodd : Odd T.len) :
    (T.labels.filter fun i ↦ T.bitR i = T.bitR (cycNext T.β i)).card ≤ T.breaks := by
  classical
  unfold Strip.breaks
  refine Finset.card_le_card_of_injOn T.rkB ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    have hiA : i ∈ T.α := List.mem_toFinset.mp hi.1
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ((hB ι T hodd).1 i hiA).mpr hi.2⟩
    rw [← len_beta T]
    exact List.idxOf_lt_length_iff.mpr (T.perm.mem_iff.mp hiA)
  · intro i hi j _ he
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    have hiB : i ∈ T.β := T.perm.mem_iff.mp (List.mem_toFinset.mp hi.1)
    exact (List.idxOf_inj hiB).mp he

/-- The numbers of runs of two disjoint sets `X` and `W` add up to at most the number of runs of
`X ∪ W` plus the number of transitions. -/
theorem runs_add_le {l : List ι} {X W : Finset ι} (hXW : Disjoint X W) :
    S10runs l X + S10runs l W ≤ S10runs l (X ∪ W) +
      ((X ∪ W).filter fun i ↦ cycNext l i ∈ X ∪ W ∧ ¬ (i ∈ W ↔ cycNext l i ∈ W)).card := by
  unfold S10runs
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hXW)]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  have hdis : ∀ a, a ∈ X → a ∉ W := fun _ ha ↦ Finset.disjoint_left.mp hXW ha
  have h1 := hdis i
  simp only [Finset.mem_union, Finset.mem_filter] at hi ⊢
  tauto

/-- **Transitions**: the alternative (A), (B) in the proof of Proposition 10.3. -/
theorem s10TransStatement (hA : S9ThreeAStatement) (hB : S9BreakBitStatement)
    (hC : S10CrossStatement) (hR : S10RevStatement) : S10TransStatement := by
  classical
  intro ι _ T X W I r s h1 h3 h4 hD hrs hr1 hs1 hV hXW hXI hWI hrX hsW hIB hI2 hXA hXev hWA hWodd
    hrn hrp hbreak hWI'
  have h5 := h1.five
  have hn := nodup_beta T
  have hL := labels_eq T
  obtain ⟨hR1, -, -, hR4⟩ := hR ι T.β hn
  have dXW : ∀ a, a ∈ X → a ∉ W := fun _ ha ↦ Finset.disjoint_left.mp hXW ha
  have dXI : ∀ a, a ∈ X → a ∉ I := fun _ ha ↦ Finset.disjoint_left.mp hXI ha
  have dWI : ∀ a, a ∈ W → a ∉ I := fun _ ha ↦ Finset.disjoint_left.mp hWI ha
  have hmem : ∀ a, a ∈ T.β ↔ a ∈ X ∨ a ∈ W ∨ a ∈ I := by
    intro a
    rw [← List.mem_toFinset, ← hL, hV, Finset.mem_union, Finset.mem_union, or_assoc]
  have hcard : X.card + W.card + I.card = T.len := by
    have h : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
    rw [← h, hV, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXI, hWI⟩),
      Finset.card_union_of_disjoint hXW]
  have hXpos : 0 < X.card := Finset.card_pos.mpr ⟨r, hrX⟩
  have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨s, hsW⟩
  have hX2 : 2 ≤ X.card := by obtain ⟨k, hk⟩ := hXev; omega
  have hsB : s ∈ T.β := (hmem s).mpr (Or.inr (Or.inl hsW))
  -- the labels outside `I` form an arc
  have hO : T.β.toFinset \ I = X ∪ W := by
    ext a
    rw [Finset.mem_sdiff, List.mem_toFinset, hmem, Finset.mem_union]
    have := dXI a
    have := dWI a
    tauto
  have hIsub : I ⊆ T.β.toFinset := fun a ha ↦
    List.mem_toFinset.mpr ((hmem a).mpr (Or.inr (Or.inr ha)))
  have hXsub : X ⊆ T.β.toFinset := fun a ha ↦ List.mem_toFinset.mpr ((hmem a).mpr (Or.inl ha))
  have hWsub : W ⊆ T.β.toFinset := fun a ha ↦
    List.mem_toFinset.mpr ((hmem a).mpr (Or.inr (Or.inl ha)))
  have hrB := hXsub hrX
  have hrunO : S10runs T.β (X ∪ W) = 1 := by
    obtain ⟨-, h, h'⟩ := hC ι T.β I hn hIsub
    rw [← hO, h]
    exact ((h' hIB.1 (fun he ↦ dXI r hrX (he ▸ hrB))).2.1).mpr hIB
  obtain ⟨-, -, hCX⟩ := hC ι T.β X hn hXsub
  obtain ⟨hX1, hXarc, -⟩ := hCX ⟨r, hrX⟩ fun he ↦ dXW s (he ▸ List.mem_toFinset.mpr hsB) hsW
  obtain ⟨-, -, hCW⟩ := hC ι T.β W hn hWsub
  obtain ⟨hW1, hWarc, -⟩ := hCW ⟨s, hsW⟩ fun he ↦ dXW r hrX (he ▸ hrB)
  -- a transition is a break
  have hadj : ∀ i ∈ T.β, i ≠ cycNext T.β i → T.BAdj i (cycNext T.β i) := fun i hi hne ↦
    (hR4 _ _).mpr ⟨hi, hne, Or.inl rfl⟩
  -- there are at most two transitions
  have htr : ((X ∪ W).filter fun i ↦
      cycNext T.β i ∈ X ∪ W ∧ ¬ (i ∈ W ↔ cycNext T.β i ∈ W)).card ≤ 2 := by
    rcases hWI' with hWs | ⟨i, hi, j, hj, hij, hb⟩
    · refine le_trans (Finset.card_le_card (t := {s, cycPrev T.β s}) ?_) Finset.card_le_two
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨ha1, -, ha2⟩ := ha
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases has : a = s
      · exact Or.inl has
      · right
        have haB : a ∈ T.β := List.mem_toFinset.mp (Finset.union_subset hXsub hWsub ha1)
        have : cycNext T.β a = s := by
          rw [hWs, Finset.mem_singleton, Finset.mem_singleton] at ha2
          tauto
        rw [← this]
        exact (hR1 a haB).2.2.2.2.1.symm
    · obtain ⟨i₀, hi₀, hb₀⟩ : ∃ i₀ ∈ I, T.bitR i₀ = T.bitR (cycNext T.β i₀) := by
        obtain ⟨hiB, -, h | h⟩ := (hR4 i j).mp hij
        · exact ⟨i, hi, h ▸ hb⟩
        · refine ⟨j, hj, ?_⟩
          rw [h, (hR1 i hiB).2.2.2.2.2, ← h]
          exact hb.symm
      have hle := eq_card_le hB h1.odd
      rw [hD] at hle
      have hnot : i₀ ∉ (X ∪ W).filter fun i ↦
          cycNext T.β i ∈ X ∪ W ∧ ¬ (i ∈ W ↔ cycNext T.β i ∈ W) := by
        rw [Finset.mem_filter, Finset.mem_union]
        rintro ⟨h | h, -⟩
        · exact dXI _ h hi₀
        · exact dWI _ h hi₀
      have hsub := Finset.card_le_card (s := insert i₀ ((X ∪ W).filter fun i ↦
          cycNext T.β i ∈ X ∪ W ∧ ¬ (i ∈ W ↔ cycNext T.β i ∈ W)))
          (t := T.labels.filter fun i ↦ T.bitR i = T.bitR (cycNext T.β i)) ?_
      · rw [Finset.card_insert_of_notMem hnot] at hsub
        omega
      · intro a ha
        rw [Finset.mem_filter, hL]
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact ⟨hIsub hi₀, hb₀⟩
        · rw [Finset.mem_filter] at ha
          obtain ⟨ha1, ha2, ha3⟩ := ha
          have haB := Finset.union_subset hXsub hWsub ha1
          have hout : ∀ b, b ∈ X ∪ W → b ∉ I := fun b hb ↦
            (Finset.mem_union.mp hb).elim (dXI b) (dWI b)
          refine ⟨haB, (hbreak _ _ (hadj a (List.mem_toFinset.mp haB) ?_) (hout _ ha1)
            (hout _ ha2)).mpr ha3⟩
          intro he
          rw [← he] at ha3
          exact ha3 Iff.rfl
  have hsum := runs_add_le (l := T.β) hXW
  rw [hrunO] at hsum
  by_cases hXr : S10runs T.β X = 1
  · -- `X` is an arc of `C_B`
    refine Or.inl (posRun_of_arc hA hB h1 h3 h4 hD hXA (hXarc.mp hXr) hX2 (by omega) ?_).1
    intro i hi j hj hij he
    have h := (hbreak i j hij (dXI i hi) (dXI j hj)).mp he
    have := dXW i hi
    have := dXW j hj
    tauto
  · -- `W` is an arc of `C_B`
    right
    have hWr : S10runs T.β W = 1 := by omega
    have hWs : W = {s} := by
      by_contra hne
      have hW2 : 2 ≤ W.card := by
        by_contra hlt
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
        rw [ha, Finset.mem_singleton] at hsW
        exact hne (hsW ▸ ha)
      refine Nat.not_even_iff_odd.mpr hWodd
        (posRun_of_arc hA hB h1 h3 h4 hD hWA (hWarc.mp hWr) hW2 (by omega) ?_).2
      intro i hi j hj hij he
      exact (hbreak i j hij (dWI i hi) (dWI j hj)).mp he ⟨fun _ ↦ hj, fun _ ↦ hi⟩
    -- the label of `X ∪ W` whose next label is in `I` is unique
    have huniq : ∀ a b, a ∈ X ∪ W → b ∈ X ∪ W → cycNext T.β a ∉ X ∪ W →
        cycNext T.β b ∉ X ∪ W → a = b := by
      intro a b ha hb ha' hb'
      exact Finset.card_le_one.mp hrunO.le a (Finset.mem_filter.mpr ⟨ha, ha'⟩) b
        (Finset.mem_filter.mpr ⟨hb, hb'⟩)
    have hXO : ∀ a, a ∈ X → a ∈ X ∪ W := fun _ ↦ Finset.mem_union_left _
    have hnot : ∀ a, a ∈ X ∪ W ↔ a ∈ X ∨ a = s := by
      intro a
      rw [Finset.mem_union, hWs, Finset.mem_singleton]
    -- both neighbours of `s` are outside `I`
    have hnb : ∀ q, T.BAdj s q → q ∉ I := by
      intro q hq hqI
      have hqO : q ∉ X ∪ W := fun h ↦ (Finset.mem_union.mp h).elim (fun h ↦ dXI q h hqI)
        fun h ↦ dWI q h hqI
      apply hXr
      refine le_antisymm (Finset.card_le_one.mpr ?_) hX1
      obtain ⟨-, -, h | h⟩ := (hR4 s q).mp hq
      · -- the only label with the next label `s`
        have hstep : ∀ a ∈ X, cycNext T.β a ∉ X → a = cycPrev T.β s := by
          intro a ha ha'
          have haB := List.mem_toFinset.mp (hXsub ha)
          have hs' : cycNext T.β a = s := by
            by_contra hne
            have := huniq a s (hXO a ha) (Finset.mem_union_right _ hsW)
              (fun h' ↦ ((hnot _).mp h').elim ha' hne) (h ▸ hqO)
            exact dXW a ha (this ▸ hsW)
          rw [← hs', (hR1 a haB).2.2.2.2.1]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        rw [hstep a ha.1 ha.2, hstep b hb.1 hb.2]
      · have hstep : ∀ a ∈ X, cycNext T.β a ∉ X → cycNext T.β a ∉ X ∪ W := by
          intro a ha ha' h'
          have haB := List.mem_toFinset.mp (hXsub ha)
          have hs' : cycNext T.β a = s := ((hnot _).mp h').resolve_left ha'
          have : a = q := by rw [h, ← hs', (hR1 a haB).2.2.2.2.1]
          exact dXI a ha (this ▸ hqI)
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact huniq a b (hXO a ha.1) (hXO b hb.1) (hstep a ha.1 ha.2) (hstep b hb.1 hb.2)
    constructor
    · intro q hq
      have hqW : q ∉ W := by
        rw [hWs, Finset.mem_singleton]
        exact fun h ↦ hq.2.2.1 h.symm
      rw [← hs1]
      exact ((hbreak s q hq (dWI s hsW) (hnb q hq)).mpr fun h ↦ hqW (h.mp hsW)).symm
    · intro q hq hqs
      have hqI : q ∉ I := by
        obtain ⟨-, -, h | h⟩ := (hR4 r q).mp hq
        · exact h ▸ hrn
        · exact h ▸ hrp
      have hqW : q ∉ W := by rwa [hWs, Finset.mem_singleton]
      have h := (hbreak r q hq (dXI r hrX) hqI).not.mpr
        (not_not.mpr ⟨fun h ↦ absurd h (dXW r hrX), fun h ↦ absurd h hqW⟩)
      rw [hr1] at h
      exact Bool.eq_false_iff.mpr fun h' ↦ h h'.symm

end S10Trn
end SignedPermutationSnarks
end GraphPuzzles
