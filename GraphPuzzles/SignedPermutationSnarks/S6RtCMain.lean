module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Two positive rims: the test on the whole display

Lemma 6.11 of *Graph Puzzles V.8* (`S6RootStatement`) from its two halves `S6RootMatchStatement`
and `S6RootObsStatement`, and Proposition 2.5 for displays without a nontrivial common interval
(`S6NoCIStatement`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6RtC

open Strip

variable {ι : Type} [DecidableEq ι]

/-- In a cyclic row that begins with `r`, the other label of an arc `{r, r'}` stands at the second
or at the last place. -/
theorem rank_of_arc_two {l : List ι} (hl : l.Nodup) {P : Finset ι} (h : IsCycArc l P)
    (hP : P.card = 2) {r r' : ι} (hr : r ∈ P) (hr' : r' ∈ P) (h0 : l.idxOf r = 0)
    (h1 : 1 ≤ l.idxOf r') : l.idxOf r' = 1 ∨ l.idxOf r' + 1 = l.length := by
  obtain ⟨q, hq, H⟩ := h.exists_rank hl
  have hlt : l.idxOf r' < l.length := List.idxOf_lt_length_iff.mpr ((H r').mp hr').1
  have e1 := ((H r).mp hr).2
  have e2 := ((H r').mp hr').2
  rw [hP] at e1 e2
  rw [h0] at e1
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · rw [show l.idxOf r' + l.length - 0 = l.idxOf r' + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt] at e2
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at e1
    by_cases hc : l.idxOf r' + 1 = l.length
    · exact Or.inr hc
    · rw [Nat.mod_eq_of_lt (by omega)] at e2
      omega

/-- The case `|P| = 2`. The label `r'` is the first label of the first row of `T.erase {r}` and
stands at an end of the second row, so its values are given by (O3). They contradict (O4). -/
theorem no_obstruction_two (T : Strip ι) {r r' : ι} {t : ι → Bool} {P : Finset ι}
    (hodd : Odd T.len) (hB : T.IsBlockAt {r} 0 0) (hP : T.IsCommonInterval P) (hc : P.card = 2)
    (hr : r ∈ P) (hr' : r' ∈ P) (hne : r' ≠ r) (a1 : T.rkA r' = 1) (hρ : T.ρ r' = 1)
    (ht : (T.erase {r}).HasMult t 1) {𝒥 : Finset (Finset ι)} {sα sβ : ι → Bool}
    (hO : (T.erase {r}).IsObstruction t true false true false 𝒥 sα sβ) : False := by
  have hrα : r ∈ T.α := hB.mem_α (Finset.mem_singleton_self r)
  have hrα' : r' ∈ T.α := T.mem_labels.mp (hP.subset hr')
  have hnot : r' ∉ ({r} : Finset ι) := by simpa using hne
  have b0 : T.rkB r = 0 := by
    have := hB.rkB_lt (Finset.mem_singleton_self r); simp at this; exact this
  have b1 : 1 ≤ T.rkB r' := by
    have := hB.rkB_of_notMem hrα' hnot; simp at this; omega
  have eA := hB.rkA_erase_of_le hrα' (by simp [a1])
  have eB := hB.rkB_erase_of_le hrα' (by simpa using b1)
  have eL := hB.len_erase
  rw [Finset.card_singleton] at eA eB eL
  have hS : r' ∈ (T.erase {r}).α := T.mem_erase_α.mpr ⟨hrα', hnot⟩
  have hSβ : r' ∈ (T.erase {r}).β := (T.erase {r}).perm.mem_iff.mp hS
  have lβ : T.β.length = T.len := T.perm.length_eq.symm
  have lSβ : (T.erase {r}).β.length = (T.erase {r}).len := (T.erase {r}).perm.length_eq.symm
  have gA := getElem?_idxOf_of_mem hS
  have gB := getElem?_idxOf_of_mem hSβ
  have nβ : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have cB := rank_of_arc_two nβ hP.2 hc hr hr' b0 b1
  rw [lβ] at cB
  change T.rkB r' = 1 ∨ T.rkB r' + 1 = T.len at cB
  change (T.erase {r}).α[(T.erase {r}).rkA r']? = some r' at gA
  change (T.erase {r}).β[(T.erase {r}).rkB r']? = some r' at gB
  -- the values of the two functions at `r'`
  have vA : sα r' = true := by
    refine hO.O3A.1 r' ?_
    rw [List.head?_eq_getElem?, ← gA, eA, a1]
  have vB : sβ r' = true ∧ Even ((T.erase {r}).rkB r') ∨
      sβ r' = false ∧ Odd ((T.erase {r}).rkB r') := by
    rcases cB with h | h
    · refine Or.inl ⟨hO.O3B.1 r' ?_, ?_⟩
      · rw [List.head?_eq_getElem?, ← gB, eB, h]
      · rw [eB, h]; exact Even.zero
    · refine Or.inr ⟨hO.O3B.2 r' ?_, ?_⟩
      · rw [List.getLast?_eq_getElem?, ← gB, lSβ]
        congr 1
        omega
      · rw [eB]; obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
  have hbl : ∀ J ∈ 𝒥, r' ∉ J := fun J hJ hmem ↦ by
    have := ((hO.O1 J hJ).2 r' hmem).1
    rw [vA] at this
    exact Bool.noConfusion this
  have o4 := hO.O4 r' hS hbl
  have m := ht r' hS
  simp only [erase_ρ, hρ, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, eA, a1, Nat.sub_self,
    zero_add] at m
  rcases vB with ⟨h, he⟩ | ⟨h, ho⟩
  · rw [vA, h] at o4
    have : t r' = true := by simpa using o4
    exact (Nat.not_odd_iff_even.mpr he) (m.mp this)
  · rw [vA, h, m.mpr ho] at o4
    exact Bool.noConfusion o4

/-- The case `|P| = 3` does not occur: some two of three consecutive labels are neighbours in both
rows. -/
theorem card_ne_three (T : Strip ι) {P : Finset ι} (hB : T.IsBlockAt P 0 0) (hP : T.S6PrimCI P) :
    P.card ≠ 3 := by
  intro hc
  have hlt : P.card < T.len := hP.1.1.2.1
  obtain ⟨a, haP, ha⟩ := hB.exists_rkA (j := 1) (by omega)
  -- a second label that is a neighbour of the middle one in both rows
  obtain ⟨c, hcP, hca, hB'⟩ : ∃ c ∈ P, c ≠ a ∧
      (T.rkB a = 1 ∨ T.rkB c = 1) := by
    by_cases h : T.rkB a = 1
    · obtain ⟨c, hcP, h0⟩ := hB.exists_rkA (j := 0) (by omega)
      exact ⟨c, hcP, fun e ↦ by rw [e] at h0; omega, Or.inl h⟩
    · obtain ⟨c, hcP, h0⟩ := hB.exists_rkB (j := 1) (by omega)
      exact ⟨c, hcP, fun e ↦ by rw [e] at h0; omega, Or.inr (by omega)⟩
  have haα := hB.mem_α haP
  have hcα := hB.mem_α hcP
  have la := hB.rkB_lt haP
  have lc := hB.rkB_lt hcP
  have lc' := hB.rkA_lt hcP
  have nA : T.rkA c ≠ T.rkA a := fun h ↦
    hca (T.rkA_injOn (T.mem_labels.mpr hcα) (T.mem_labels.mpr haα) h)
  have nB : T.rkB c ≠ T.rkB a := fun h ↦
    hca (T.rkB_injOn (T.mem_labels.mpr hcα) (T.mem_labels.mpr haα) h)
  have card2 : ({a, c} : Finset ι).card = 2 := Finset.card_pair (Ne.symm hca)
  have hsub : ({a, c} : Finset ι) ⊆ P := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact haP
    · rw [Finset.mem_singleton.mp hi]; exact hcP
  have hb : T.IsBlockAt {a, c} (min (T.rkA a) (T.rkA c)) (min (T.rkB a) (T.rkB c)) := by
    refine isBlockAt_of_bounds ⟨a, Finset.mem_insert_self _ _⟩ (hsub.trans hB.subset) ?_ ?_ <;>
    · intro i hi
      rw [card2]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · omega
      · rw [Finset.mem_singleton.mp hi]; omega
  rcases hP.2 _ hsub (hb.isCommonInterval (by omega)) with h | h
  · omega
  · rw [h] at card2; omega

/-- The common part of Lemma 6.11: a closed current system exists unless there is an
obstruction. The label `r` of ratio `1` is the first label of both rows. -/
theorem closed_of_no_obstruction (hMatch : S6RootMatchStatement) (hFour : FourBStatement)
    (hSum : BlockSumStatement) (T : Strip ι) {r : ι} (hodd : Odd T.len) (h3 : 3 ≤ T.len)
    (hO : Odd (T.ratioClass 1).card) (hB : T.IsBlockAt {r} 0 0) (hρ : T.ρ r = 1)
    (hno : ∀ t : ι → Bool, (T.erase {r}).HasMult t 1 →
      ¬ ∃ 𝒥 sα sβ, (T.erase {r}).IsObstruction t true false true false 𝒥 sα sβ) :
    T.Closed 1 1 := by
  have hrα : r ∈ T.α := hB.mem_α (Finset.mem_singleton_self r)
  have eL := hB.len_erase
  rw [Finset.card_singleton] at eL
  have gA := getElem?_idxOf_of_mem hrα
  have gB := getElem?_idxOf_of_mem (T.perm.mem_iff.mp hrα)
  have a0 : T.α.idxOf r = 0 := by
    have := hB.rkA_lt (Finset.mem_singleton_self r); simp at this; exact this
  have b0 : T.β.idxOf r = 0 := by
    have := hB.rkB_lt (Finset.mem_singleton_self r); simp at this; exact this
  rw [a0] at gA
  rw [b0] at gB
  let t : ι → Bool := fun i ↦ decide (Odd ((T.erase {r}).rkA i + (T.erase {r}).rkB i +
    if (T.erase {r}).ρ i ≠ 1 then 1 else 0))
  have ht : (T.erase {r}).HasMult t 1 := fun i _ ↦ by simp only [t, decide_eq_true_eq]
  refine hMatch ι T r t hodd h3 gA gB hρ ht ?_
  by_contra hPM
  refine hno t ht (hFour ι _ t true false true false (by omega) rfl ?_ hPM)
  -- the sum of all bits is even
  rw [hSum ι _ t 1 _ 0 0 ht ((T.erase {r}).isBlockAt_labels (by omega))]
  have hset : ((T.erase {r}).labels.filter fun i ↦ (T.erase {r}).ρ i ≠ 1) =
      T.labels \ T.ratioClass 1 := by
    ext i
    simp only [labels_erase, erase_ρ, ratioClass, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, fun g ↦ h' g.2⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨h, fun e ↦ h' ⟨h, by rw [e]; exact hρ⟩⟩, fun g ↦ h' ⟨h, g⟩⟩
  rw [hset, card_compl (T.ratioClass_subset 1), Nat.add_zero, Nat.mul_zero, Nat.zero_add,
    Nat.not_odd_iff_even]
  exact Nat.Odd.sub_odd hodd hO

/-- `S6PrimCI` does not depend on the closing edges. -/
theorem primCI_rot (hRot : S6RotStatement) {T : Strip ι} {P : Finset ι} (h : T.S6PrimCI P)
    (a b : ℕ) : (T.S6rot a b).S6PrimCI P := by
  have H := ((hRot ι T).1 a b).2.2.2
  exact ⟨(H P).mpr h.1, fun L hL hCI ↦ h.2 L hL ((H L).mp hCI)⟩

theorem ratioClass_rot (hRot : S6RotStatement) (T : Strip ι) (a b : ℕ) (τ : ℤˣ) :
    (T.S6rot a b).ratioClass τ = T.ratioClass τ := by
  unfold ratioClass
  rw [((hRot ι T).1 a b).2.2.1]
  rfl

theorem len_rot (T : Strip ι) (a b : ℕ) : (T.S6rot a b).len = T.len :=
  List.length_rotate ..

/-- **Lemma 6.11.** -/
theorem s6RootStatement (hRot : S6RotStatement) (hInt : S6IntervalStatement)
    (hMatch : S6RootMatchStatement) (hObs : S6RootObsStatement) (hFour : FourBStatement)
    (hSum : BlockSumStatement) : S6RootStatement := by
  intro ι _ T P hodd h3 hO hP h2 hPO
  obtain ⟨a, b, hB⟩ := (hRot ι T).2.2.2.2.2.2.2.1 P hP.1
  have hPα : P ⊆ T.labels := hP.1.subset
  by_cases hc2 : P.card = 2
  · -- both labels of `P` have ratio `1`; start the rows with `r`, `r'` and with `r`
    have hsub : P ⊆ T.ratioClass 1 := by
      have : P ∩ T.ratioClass 1 = P :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact Finset.inter_eq_left.mp this
    obtain ⟨r, hr, ar⟩ := hB.exists_rkA (j := 0) (by omega)
    obtain ⟨r', hr', ar'⟩ := hB.exists_rkA (j := 1) (by omega)
    set U := T.S6rot a b with hU
    have hrβ : r ∈ U.β := U.perm.mem_iff.mp (hB.mem_α hr)
    have nβ : U.β.Nodup := U.perm.nodup_iff.mp U.nodup
    have hlt : U.β.idxOf r < U.β.length := List.idxOf_lt_length_iff.mpr hrβ
    set W := U.S6rot 0 (U.β.idxOf r) with hW
    have hWα : W.α = U.α := List.rotate_zero _
    have wr : W.rkA r = 0 := by rw [rkA_def, hWα]; exact ar
    have wr' : W.rkA r' = 1 := by rw [rkA_def, hWα]; exact ar'
    have wb : W.rkB r = 0 := by
      rw [rkB_def]
      change (U.β.rotate _).idxOf r = 0
      rw [idxOf_rotate nβ hrβ hlt.le, Nat.add_sub_cancel_left, Nat.mod_self]
    have hWB : W.IsBlockAt {r} 0 0 := by
      have := W.isBlockAt_singleton (i := r) (by rw [hWα]; exact hB.mem_α hr)
      rwa [wr, wb] at this
    have hWP : W.S6PrimCI P := primCI_rot hRot (primCI_rot hRot hP a b) _ _
    have hWlen : W.len = T.len := by rw [hW, len_rot, hU, len_rot]
    have hWO : W.ratioClass 1 = T.ratioClass 1 := by
      rw [hW, ratioClass_rot hRot, hU, ratioClass_rot hRot]
    rw [← ((hRot ι T).1 a b).1, ← ((hRot ι U).1 0 (U.β.idxOf r)).1]
    refine closed_of_no_obstruction hMatch hFour hSum W (hWlen ▸ hodd) (hWlen ▸ h3) (hWO ▸ hO) hWB
      (Finset.mem_filter.mp (hsub hr)).2 fun t ht ⟨𝒥, sα, sβ, h⟩ ↦ ?_
    exact no_obstruction_two W (hWlen ▸ hodd) hWB hWP.1 hc2 hr hr'
      (fun e ↦ by rw [e] at ar'; omega) wr' (Finset.mem_filter.mp (hsub hr')).2 ht h
  · have hc3 : P.card ≠ 3 := card_ne_three _ hB (primCI_rot hRot hP a b)
    obtain ⟨r, hr, i, hi, hne⟩ := Finset.one_lt_card.mp (show 1 < _ from hPO)
    obtain ⟨hrP, hrO⟩ := Finset.mem_inter.mp hr
    obtain ⟨hiP, hiO⟩ := Finset.mem_inter.mp hi
    have hrα : r ∈ T.α := T.mem_labels.mp (hPα hrP)
    obtain ⟨a', b', hB'⟩ := (hRot ι T).2.2.2.2.2.2.2.1 {r}
      ((hInt ι T).2.2.2.2.1 r hrα (by omega))
    set W := T.S6rot a' b' with hW
    have hWlen : W.len = T.len := len_rot ..
    have hWO : W.ratioClass 1 = T.ratioClass 1 := ratioClass_rot hRot ..
    have hWα : r ∈ W.α := hB'.mem_α (Finset.mem_singleton_self r)
    have gA := getElem?_idxOf_of_mem hWα
    have gB := getElem?_idxOf_of_mem (W.perm.mem_iff.mp hWα)
    have a0 : W.α.idxOf r = 0 := by
      have := hB'.rkA_lt (Finset.mem_singleton_self r); simp at this; exact this
    have b0 : W.β.idxOf r = 0 := by
      have := hB'.rkB_lt (Finset.mem_singleton_self r); simp at this; exact this
    rw [a0] at gA
    rw [b0] at gB
    rw [← ((hRot ι T).1 a' b').1]
    exact closed_of_no_obstruction hMatch hFour hSum W (hWlen ▸ hodd) (hWlen ▸ h3) (hWO ▸ hO) hB'
      (Finset.mem_filter.mp hrO).2 fun t ht ↦
        hObs ι W r t P (hWlen ▸ hodd) gA gB (primCI_rot hRot hP a' b') (by omega) hrP
          ⟨i, hiP, hne.symm, (Finset.mem_filter.mp hiO).2⟩ ht

/-- Proposition 2.5 for positive displays without a nontrivial common interval: Lemma 6.11 for
`P = V \ {x}`. -/
theorem s6NoCIStatement (hRot : S6RotStatement) (hInt : S6IntervalStatement)
    (hMatch : S6RootMatchStatement) (hObs : S6RootObsStatement) (hFour : FourBStatement)
    (hSum : BlockSumStatement) : S6NoCIStatement := by
  intro ι _ T hodd h5 hO hO3 hno
  obtain ⟨x, hx⟩ := T.labels_nonempty_iff.mpr (by omega)
  have hxs : ({x} : Finset ι) ⊆ T.labels := Finset.singleton_subset_iff.mpr hx
  have hcard : (T.labels \ {x}).card = T.len - 1 := by
    rw [card_compl hxs, Finset.card_singleton]
  refine s6RootStatement hRot hInt hMatch hObs hFour hSum ι T (T.labels \ {x}) hodd (by omega) hO
    ⟨(hInt ι T).2.2.2.1 _ ((hInt ι T).2.2.2.2.1 x (T.mem_labels.mp hx) (by omega)),
      fun L hL hCI ↦ ?_⟩ (by omega) ?_
  · by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    have := Finset.card_lt_card (lt_of_le_of_ne hL h2)
    exact hno ⟨L, hCI, by omega, by omega⟩
  · have : (T.ratioClass 1).erase x ⊆ (T.labels \ {x}) ∩ T.ratioClass 1 := by
      intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨T.ratioClass_subset 1 h2, by simpa using h1⟩, h2⟩
    have h1 := Finset.card_le_card this
    have h2 := Finset.pred_card_le_card_erase (s := T.ratioClass 1) (a := x)
    omega

end S6RtC
end SignedPermutationSnarks
end GraphPuzzles
