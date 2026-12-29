module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The conclusions of the two tests in the proof of Lemma 6.7

`s6OddFirstStatement` and `s6OddSecondStatement`: in a strip with the properties `S6OddCtx`, a
function `ζ` within the budget of the first or the second test gives a block without the label `s`
of ratio `1`, or a smaller block of odd size with `s`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Oda

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- If nothing is paid for labels, all ordinary labels agree and `ζ = 0` at `s`. -/
theorem agree_of_pay {om : Finset ι} {s : ι} {ζA ζB : ι → Bool} (h : T.S6pay om s ζA ζB = 0) :
    (∀ i ∈ T.α, i ∉ om → ζA i = ζB i) ∧ ζA s = false ∧ ζB s = false := by
  unfold Strip.S6pay at h
  have h1 : (ζA s).toNat = 0 := by omega
  have h2 : (ζB s).toNat = 0 := by omega
  have hA : ζA s = false := by simpa using h1
  have hB : ζB s = false := by simpa using h2
  have h3 : ((T.labels \ om).filter fun i ↦ i ≠ s ∧ ζA i ≠ ζB i).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h3
  refine ⟨fun i hi ho ↦ ?_, hA, hB⟩
  by_cases his : i = s
  · rw [his, hA, hB]
  · by_contra hne
    exact h3 (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi, ho⟩) ⟨his, hne⟩

omit [DecidableEq ι] in
/-- A row of type C is a portion with the preferred values `1`, `1`; together with `s` it costs at
least `2`. -/
theorem two_le_of_typeC {l : List ι} {m : ℕ} {ζ : ι → Bool} {c j : ℕ} {s : ι}
    (h : S6SegOK l 0 m true true ζ c) (hj : j < m) (hs : l[j]? = some s) :
    2 ≤ c + 2 * (ζ s).toNat := by
  obtain ⟨-, h2⟩ := h (by omega)
  obtain ⟨h0, h2, -⟩ := h2 rfl
  by_cases hc : c = 0
  · rw [h0 hc j s (Nat.zero_le _) hj hs]
    simp
  · have := h2 hc
    omega

/-- The symmetry that exchanges the rows. -/
theorem oddCtx_swap {s : ι} (h : T.S6OddCtx s) : T.swap.S6OddCtx s where
  isOne := ⟨(Strip.mem_swap_α T).mpr h.isOne.mem, h.isOne.one,
    fun i hi ↦ h.isOne.neg i ((Strip.mem_swap_α T).mp hi)⟩
  odd := by simpa using h.odd
  five := by simpa using h.five
  noneg := fun J hJ ↦ h.noneg J (Strip.isBlock_swap_iff.mp hJ)
  least := fun J hJ ↦ by simpa using h.least J (Strip.isBlock_swap_iff.mp hJ)

/-- The conclusion drawn from the first test. -/
theorem s6OddFirstStatement (hF : S6FirstTestStatement) : S6OddFirstStatement := by
  intro ι _ T s nA nB h
  have h5 := h.five
  rcases hF ι T s nA nB h.isOne h.odd (by omega) with hE | ⟨ζA, ζB, c₁, c₂, hA, hB, hK, zA, zB⟩
  · exact Or.inl hE
  have hs := h.isOne.mem
  have sA := T.getElem?_rkA hs
  have sB := T.getElem?_rkB hs
  have lA := T.rkA_lt hs
  have lB := T.rkB_lt hs
  have hpay : 2 * (ζA s).toNat + 2 * (ζB s).toNat ≤ T.S6pay ∅ s ζA ζB := by
    unfold Strip.S6pay; omega
  have one : ∀ {l : List ι} {ζ : ι → Bool} {c : ℕ}, S6SegOK l 0 T.len true false ζ c → 1 ≤ c :=
    fun H ↦ ((H (by omega)).1 (by decide)).1
  cases nA
  · exfalso
    have := two_le_of_typeC hA lA sA
    cases nB
    · simp at hK; omega
    · have := one hB
      simp at hK; omega
  cases nB
  · exfalso
    have := two_le_of_typeC hB lB sB
    have := one hA
    simp at hK; omega
  have a1 := one hA
  have b1 := one hB
  simp only [Bool.toNat_true] at hK
  obtain ⟨hag, sA0, sB0⟩ := agree_of_pay (T := T) (om := ∅) (s := s) (ζA := ζA) (ζB := ζB)
    (by omega)
  obtain ⟨k, -, hk, HA⟩ := ((hA (by omega)).1 (by decide)).2 (by omega)
  obtain ⟨k', -, hk', HB⟩ := ((hB (by omega)).1 (by decide)).2 (by omega)
  have HA' : ∀ i ∈ T.α, (ζA i = true ↔ T.rkA i < k) := fun i hi ↦ by
    rw [HA _ i (Nat.zero_le _) (T.rkA_lt hi) (T.getElem?_rkA hi)]
    split_ifs with hh <;> simp [hh]
  have HB' : ∀ i ∈ T.α, (ζA i = true ↔ T.rkB i < k') := fun i hi ↦ by
    rw [hag i hi (by simp), HB _ i (Nat.zero_le _) (T.rkB_lt hi) (T.getElem?_rkB hi)]
    split_ifs with hh <;> simp [hh]
  obtain ⟨t, ht, ht0⟩ := T.exists_rkA_eq (j := 0) (by omega)
  obtain ⟨t', ht', ht0'⟩ := T.exists_rkB_eq (k := 0) (by omega)
  have gt : T.α[0]? = some t := (Strip.getElem?_α_iff T).mpr ⟨ht, ht0⟩
  have gt' : T.β[0]? = some t' := (Strip.getElem?_β_iff T).mpr ⟨ht', ht0'⟩
  have zt := zA rfl t gt
  have zt' : ζA t' = true := by rw [hag t' ht' (by simp)]; exact zB rfl t' gt'
  have hts : t ≠ s := by rintro rfl; simp [zt] at sA0
  have htt : t = t' := by
    by_contra hne
    let J := T.labels.filter fun i ↦ ζA i = true
    have mJ : ∀ i, i ∈ J ↔ i ∈ T.α ∧ ζA i = true := fun i ↦ by
      simp [J, Strip.labels]
    have hb : T.IsBlockAt J 0 0 := Strip.isBlockAt_of_intervals ⟨t, (mJ t).mpr ⟨ht, zt⟩⟩ hk hk'
      (fun i ↦ by
        rw [mJ]
        exact and_congr_right fun hi ↦ by rw [HA' i hi]; simp)
      (fun i ↦ by
        rw [mJ]
        exact and_congr_right fun hi ↦ by rw [HB' i hi]; simp)
    have hc : 1 < J.card :=
      Finset.one_lt_card.mpr ⟨t, (mJ t).mpr ⟨ht, zt⟩, t', (mJ t').mpr ⟨ht', zt'⟩, hne⟩
    have := ((mJ s).mp (h.noneg J hb.isBlock hc)).2
    simp [sA0] at this
  exact Or.inr ⟨rfl, rfl, t, hts, gt, htt ▸ gt'⟩

/-- The second test when the label `q` before `t` in the second row is not `s`. -/
theorem second_aux (hS : S6SecondTestStatement) {s t q : ι} (h : T.S6OddCtx s) (hts : t ≠ s)
    (hA : T.α[T.len - 1]? = some t) (hB : T.β[T.len - 1]? = some t)
    (hq : T.β[T.len - 2]? = some q) (hqs : q ≠ s) : T.Extends 3 4 3 4 := by
  have h5 := h.five
  obtain ⟨ht, tA⟩ := (Strip.getElem?_α_iff T).mp hA
  obtain ⟨-, tB⟩ := (Strip.getElem?_β_iff T).mp hB
  obtain ⟨hqm, qB⟩ := (Strip.getElem?_β_iff T).mp hq
  have hs := h.isOne.mem
  have hqt : q ≠ t := by rintro rfl; omega
  have injA : ∀ {i j}, i ∈ T.α → j ∈ T.α → i ≠ j → T.rkA i ≠ T.rkA j :=
    fun hi hj hne e ↦ hne ((T.rkA_inj hi hj).mp e)
  have injB : ∀ {i j}, i ∈ T.α → j ∈ T.α → i ≠ j → T.rkB i ≠ T.rkB j :=
    fun hi hj hne e ↦ hne ((T.rkB_inj hi hj).mp e)
  have qA := T.rkA_lt hqm
  have qtA := injA hqm ht hqt
  -- the labels other than `t` and `q` do not form a block
  have hno : ∀ a, (∀ i ∈ T.α, i ≠ t → i ≠ q → a ≤ T.rkA i ∧ T.rkA i < a + (T.len - 2)) →
      False := by
    intro a ha
    let J := T.labels \ {t, q}
    have mJ : ∀ i, i ∈ J ↔ i ∈ T.α ∧ i ≠ t ∧ i ≠ q := fun i ↦ by
      simp [J, Strip.labels]
    have hc : J.card = T.len - 2 := by
      have hsub : ({t, q} : Finset ι) ⊆ T.labels := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact List.mem_toFinset.mpr ht
        · rw [Finset.mem_singleton.mp hi]; exact List.mem_toFinset.mpr hqm
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (Ne.symm hqt), Strip.card_labels]
    have hsJ : s ∈ J := (mJ s).mpr ⟨hs, hts.symm, hqs.symm⟩
    have hb : T.IsBlockAt J a 0 := Strip.isBlockAt_of_bounds ⟨s, hsJ⟩ Finset.sdiff_subset
      (fun i hi ↦ by
        obtain ⟨h1, h2, h3⟩ := (mJ i).mp hi
        rw [hc]; exact ha i h1 h2 h3)
      (fun i hi ↦ by
        obtain ⟨h1, h2, h3⟩ := (mJ i).mp hi
        have := injB h1 ht h2
        have := injB h1 hqm h3
        have := T.rkB_lt h1
        omega)
    obtain ⟨m, hm⟩ := h.odd
    have := h.least J hb.isBlock hsJ ⟨m - 1, by omega⟩ (by omega)
    omega
  have hp0 : 0 < T.rkA q := by
    by_contra h0
    refine hno 1 fun i hi h1 h2 ↦ ?_
    have := injA hi ht h1
    have := injA hi hqm h2
    have := T.rkA_lt hi
    omega
  have hp1 : T.rkA q + 2 < T.len := by
    by_contra h0
    refine hno 0 fun i hi h1 h2 ↦ ?_
    have := injA hi ht h1
    have := injA hi hqm h2
    have := T.rkA_lt hi
    omega
  rcases hS ι T s t q (T.rkA q) h.isOne h.odd h5 hts hqs hA hB hq (T.getElem?_rkA hqm) hp0 hp1 with
    hE | ⟨ζA, ζB, c₁, c₂, c₃, H1, H2, H3, hK, hlast⟩
  · exact hE
  exfalso
  have l1 : 0 < T.len - 2 := by omega
  have l2 : T.rkA q + 1 < T.len - 1 := by omega
  obtain ⟨e1, G1⟩ := (H1 hp0).1 (by decide)
  obtain ⟨e2, G2⟩ := (H2 l2).1 (by decide)
  obtain ⟨e3, G3⟩ := (H3 l1).1 (by decide)
  have hc : c₁ = 1 ∧ c₂ = 1 ∧ c₃ = 1 ∧ T.S6pay {t, q} s ζA ζB = 0 := by
    clear G1 G2 G3
    omega
  clear H1 H2 H3
  obtain ⟨k₁, -, hk₁, H1⟩ := G1 hc.1
  obtain ⟨k₂, hk₂, hk₂', H2⟩ := G2 hc.2.1
  obtain ⟨k₃, -, hk₃, H3⟩ := G3 hc.2.2.1
  clear G1 G2 G3
  obtain ⟨hag, sA0, -⟩ := agree_of_pay (T := T) (om := {t, q}) (s := s) (ζA := ζA) (ζB := ζB)
    hc.2.2.2
  let J := T.labels.filter fun i ↦ i = q ∨ (i ≠ t ∧ ζA i = true)
  have mJ : ∀ i, i ∈ J ↔ i ∈ T.α ∧ (i = q ∨ (i ≠ t ∧ ζA i = true)) := fun i ↦ by
    simp [J, Strip.labels]
  have JA : ∀ i, i ∈ J ↔ i ∈ T.α ∧ k₁ ≤ T.rkA i ∧ T.rkA i < k₂ := fun i ↦ by
    rw [mJ]
    refine and_congr_right fun hi ↦ ?_
    by_cases h1 : i = q
    · subst h1; simp only [true_or, true_iff]; omega
    by_cases h2 : i = t
    · subst h2; simp only [h1, ne_eq, not_true_eq_false, false_and, or_self, false_iff]; omega
    have r1 := injA hi ht h2
    have r2 := injA hi hqm h1
    have r3 := T.rkA_lt hi
    simp only [h1, h2, ne_eq, not_false_eq_true, true_and, false_or]
    rcases Nat.lt_or_gt_of_ne r2 with r | r
    · rw [H1 _ i (Nat.zero_le _) r (T.getElem?_rkA hi)]
      split_ifs with hh
      · simp only [false_iff]; omega
      · simp only [true_iff]; omega
    · rw [H2 _ i r (by omega) (T.getElem?_rkA hi)]
      split_ifs with hh
      · simp only [true_iff]; omega
      · simp only [false_iff]; omega
  have JB : ∀ i, i ∈ J ↔ i ∈ T.α ∧ k₃ ≤ T.rkB i ∧ T.rkB i < T.len - 1 := fun i ↦ by
    rw [mJ]
    refine and_congr_right fun hi ↦ ?_
    by_cases h1 : i = q
    · subst h1; simp only [true_or, true_iff]; omega
    by_cases h2 : i = t
    · subst h2; simp only [h1, ne_eq, not_true_eq_false, false_and, or_self, false_iff]; omega
    have r1 := injB hi ht h2
    have r2 := injB hi hqm h1
    have r3 := T.rkB_lt hi
    simp only [h1, h2, ne_eq, not_false_eq_true, true_and, false_or]
    rw [hag i hi (by simp [h1, h2]), H3 _ i (Nat.zero_le _) (by omega) (T.getElem?_rkB hi)]
    split_ifs with hh
    · simp only [false_iff]; omega
    · simp only [true_iff]; omega
  have hqJ : q ∈ J := (mJ q).mpr ⟨hqm, Or.inl rfl⟩
  have hb : T.IsBlockAt J k₁ k₃ :=
    Strip.isBlockAt_of_intervals ⟨q, hqJ⟩ (by omega) (by omega) JA JB
  -- the last label of the portion in the second row
  obtain ⟨z, hz, zB⟩ := T.exists_rkB_eq (k := T.len - 3) (by omega)
  have hzq : z ≠ q := by rintro rfl; omega
  have hzt : z ≠ t := by rintro rfl; omega
  have hzJ : z ∈ J := (mJ z).mpr ⟨hz, Or.inr ⟨hzt, by
    rw [hag z hz (by simp [hzq, hzt])]
    exact hlast z ((Strip.getElem?_β_iff T).mpr ⟨hz, zB⟩)⟩⟩
  have hsJ := h.noneg J hb.isBlock (Finset.one_lt_card.mpr ⟨z, hzJ, q, hqJ, hzq⟩)
  rcases ((mJ s).mp hsJ).2 with h1 | ⟨-, h1⟩
  · exact hqs h1.symm
  · simp [sA0] at h1

/-- The conclusion drawn from the second test. -/
theorem s6OddSecondStatement (hS : S6SecondTestStatement) : S6OddSecondStatement := by
  intro ι _ T s t h hts hA hB
  have h5 := h.five
  obtain ⟨q, hq, qB⟩ := T.exists_rkB_eq (k := T.len - 2) (by omega)
  by_cases hqs : q = s
  swap
  · exact second_aux hS h hts hA hB ((Strip.getElem?_β_iff T).mpr ⟨hq, qB⟩) hqs
  obtain ⟨r, hr, rA⟩ := T.exists_rkA_eq (j := T.len - 2) (by omega)
  by_cases hrs : r = s
  swap
  · refine Strip.extends_swap_iff.mp
      (second_aux hS (oddCtx_swap h) hts ?_ ?_ (q := r) ?_ hrs)
    · simpa using hB
    · simpa using hA
    · simpa using (Strip.getElem?_α_iff T).mpr ⟨hr, rA⟩
  -- `s` is at the last place but one in both rows
  exfalso
  subst hqs hrs
  obtain ⟨ht, tA⟩ := (Strip.getElem?_α_iff T).mp hA
  obtain ⟨-, tB⟩ := (Strip.getElem?_β_iff T).mp hB
  let J := T.labels.filter fun i ↦ T.rkA i < T.len - 2
  have JA : ∀ i, i ∈ J ↔ i ∈ T.α ∧ 0 ≤ T.rkA i ∧ T.rkA i < T.len - 2 := fun i ↦ by
    simp [J, Strip.labels]
  have JB : ∀ i, i ∈ J ↔ i ∈ T.α ∧ 0 ≤ T.rkB i ∧ T.rkB i < T.len - 2 := fun i ↦ by
    rw [JA]
    refine and_congr_right fun hi ↦ ?_
    have a1 := T.rkA_inj hi ht
    have a2 := T.rkA_inj hi hr
    have b1 := T.rkB_inj hi ht
    have b2 := T.rkB_inj hi hr
    have := T.rkA_lt hi
    have := T.rkB_lt hi
    rw [tA] at a1
    rw [rA] at a2
    rw [tB] at b1
    rw [qB] at b2
    have e1 := a1.trans b1.symm
    have e2 := a2.trans b2.symm
    omega
  obtain ⟨x, hx, xA⟩ := T.exists_rkA_eq (j := 0) (by omega)
  obtain ⟨y, hy, yA⟩ := T.exists_rkA_eq (j := 1) (by omega)
  have hxJ : x ∈ J := (JA x).mpr ⟨hx, by omega⟩
  have hyJ : y ∈ J := (JA y).mpr ⟨hy, by omega⟩
  have hb : T.IsBlockAt J 0 0 :=
    Strip.isBlockAt_of_intervals ⟨x, hxJ⟩ (by omega) (by omega) JA JB
  have hsJ := h.noneg J hb.isBlock
    (Finset.one_lt_card.mpr ⟨x, hxJ, y, hyJ, by rintro rfl; omega⟩)
  have := ((JA _).mp hsJ).2.2
  omega

end S6Oda
end SignedPermutationSnarks
end GraphPuzzles
