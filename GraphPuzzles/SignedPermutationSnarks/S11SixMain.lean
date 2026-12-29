module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# Section 11, Step 6 of Lemma 11.4

A maximal set that contains an `A`-edge consists of three labels `v₁, v₂, h`, where `v₁v₂` is an
`A`-edge and `v₁h`, `v₂h` are `B`-edges.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Six

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

theorem mem_nbrs {M : Finset ι} {v j : ι} : j ∈ T.S11nbrs M v ↔ j ∈ M ∧ T.S11HAdj v j := by
  classical
  unfold Strip.S11nbrs
  exact Finset.mem_filter

/-- The cyclic neighbours of a label of `M`, in the form used below. -/
structure Nbr (T : Strip ι) (M : Finset ι) : Prop where
  prv_nxt : ∀ b, ∀ i ∈ M, T.S11prv b (T.S11nxt b i) = i
  nxt_prv : ∀ b, ∀ i ∈ M, T.S11nxt b (T.S11prv b i) = i
  adjA : ∀ i ∈ M, ∀ j, T.AAdj i j ↔ j = T.S11nxt false i ∨ j = T.S11prv false i
  adjB : ∀ i ∈ M, ∀ j, T.BAdj i j ↔ j = T.S11nxt true i ∨ j = T.S11prv true i
  disj : ∀ i ∈ M, ∀ j, T.AAdj i j → ¬ T.BAdj i j

theorem nbr_of (hN : S11NeighbourStatement) (hG : T.S11Geo) {M : Finset ι}
    (hM : M ⊆ T.labels) : Nbr T M := by
  have h : ∀ i ∈ M, i ∈ T.α := fun i hi ↦ List.mem_toFinset.mp (hM hi)
  have k := fun i hi ↦ hN ι T hG.five hG.simple i (h i hi)
  exact ⟨fun b i hi ↦ ((k i hi).1 b).2.2.2.1, fun b i hi ↦ ((k i hi).1 b).2.2.1,
    fun i hi ↦ ((k i hi).1 false).2.2.2.2.2.2.2, fun i hi ↦ ((k i hi).1 true).2.2.2.2.2.2.2,
    fun i hi ↦ (k i hi).2.1⟩

/-- As many labels of `M` have their previous label outside `M` as have their next label
outside `M`. -/
theorem card_prv {M : Finset ι} (hN : Nbr T M) (b : Bool) :
    (M.filter fun i ↦ T.S11prv b i ∉ M).card = T.S11numRuns b M := by
  have h1 := Finset.card_filter_add_card_filter_not (s := M) (fun i ↦ T.S11prv b i ∈ M)
  have h2 := Finset.card_filter_add_card_filter_not (s := M) (fun i ↦ T.S11nxt b i ∈ M)
  have h3 : (M.filter fun i ↦ T.S11nxt b i ∈ M).card =
      (M.filter fun i ↦ T.S11prv b i ∈ M).card := by
    refine Finset.card_bij' (fun i _ ↦ T.S11nxt b i) (fun i _ ↦ T.S11prv b i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi.2, by rw [hN.prv_nxt b i hi.1]; exact hi.1⟩
    · intro i hi
      have hi := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi.2, by rw [hN.nxt_prv b i hi.1]; exact hi.1⟩
    · intro i hi
      exact hN.prv_nxt b i (Finset.mem_filter.mp hi).1
    · intro i hi
      exact hN.nxt_prv b i (Finset.mem_filter.mp hi).1
  unfold Strip.S11numRuns
  omega

/-- The indicator of a label without neighbours in `M` along the rim `b` does not change along
the edges of this rim inside `M`. -/
theorem indicator_compat {M : Finset ι} (hN : Nbr T M) (b : Bool) {h : ι}
    (hn : T.S11nxt b h ∉ M) (hp : T.S11prv b h ∉ M) :
    ∀ i ∈ M, T.S11nxt b i ∈ M → decide (i = h) = decide (T.S11nxt b i = h) := by
  intro i hi hi'
  have h1 : i ≠ h := by rintro rfl; exact hn hi'
  have h2 : T.S11nxt b i ≠ h := by
    rintro rfl
    rw [hN.prv_nxt b i hi] at hp
    exact hp hi
  simp [h1, h2]

/-- A function that does not change along the edges inside a single run is constant. -/
theorem const_one (hR : S11RunsStatement) (h3 : 3 ≤ T.len) {M : Finset ι} (hM : M ⊆ T.labels)
    (hne : M.Nonempty) (hn : M ≠ T.labels) {b : Bool} (h1 : T.S11numRuns b M = 1)
    (f : ι → Bool) (hf : ∀ i ∈ M, T.S11nxt b i ∈ M → f i = f (T.S11nxt b i)) :
    ∀ i ∈ M, ∀ j ∈ M, f i = f j := by
  obtain ⟨-, H⟩ := hR ι T h3 M hM hne hn
  obtain ⟨-, H1, -, H3⟩ := H b
  obtain ⟨s, l, hr, he⟩ := H1 h1
  have := (H3 s l hr).2 f
  rw [he] at this
  exact this hf

/-- If `M` has two runs and one of them is the single label `h`, then a function that does not
change along the edges inside `M` is constant on the other labels. -/
theorem const_two (hR : S11RunsStatement) (h3 : 3 ≤ T.len) {M : Finset ι} (hM : M ⊆ T.labels)
    (hne : M.Nonempty) (hn : M ≠ T.labels) (hN : Nbr T M) {b : Bool}
    (h2 : T.S11numRuns b M = 2) {h : ι} (hh : h ∈ M)
    (hnx : T.S11nxt b h ∉ M) (hpv : T.S11prv b h ∉ M)
    (f : ι → Bool) (hf : ∀ i ∈ M, T.S11nxt b i ∈ M → f i = f (T.S11nxt b i)) :
    ∀ i ∈ M, i ≠ h → ∀ j ∈ M, j ≠ h → f i = f j := by
  obtain ⟨-, H⟩ := hR ι T h3 M hM hne hn
  obtain ⟨-, -, H2, H3⟩ := H b
  obtain ⟨s, l, s', l', hr, hr', -, he⟩ := H2 h2
  have key : ∀ s l s' l', T.S11RunAt b M s l → T.S11RunAt b M s' l' →
      T.S11arc b s l ∪ T.S11arc b s' l' = M → h ∈ T.S11arc b s l →
      ∀ i ∈ M, i ≠ h → ∀ j ∈ M, j ≠ h → f i = f j := by
    intro s l s' l' hr hr' he hs
    have hc := (H3 s l hr).2 (fun i ↦ decide (i = h))
      (fun i hi ↦ indicator_compat hN b hnx hpv i (hr.2.2.2.1 hi))
    have hm : ∀ i ∈ M, i ≠ h → i ∈ T.S11arc b s' l' := by
      intro i hi hih
      rw [← he] at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · have := hc i hi h hs
        simp [hih] at this
      · exact hi
    intro i hi hih j hj hjh
    exact (H3 s' l' hr').2 f (fun i hi ↦ hf i (hr'.2.2.2.1 hi)) i (hm i hi hih) j (hm j hj hjh)
  have hh' := hh
  rw [← he] at hh'
  rcases Finset.mem_union.mp hh' with hs | hs
  · exact key s l s' l' hr hr' he hs
  · exact key s' l' s l hr' hr (by rw [Finset.union_comm]; exact he) hs

/-- Step 6 of Lemma 11.4. -/
theorem s11StepSixStatement (hR : S11RunsStatement) (hNb : S11NeighbourStatement) :
    S11StepSixStatement := by
  intro ι _ T x M hG hT hB hcard hx hx' hend
  obtain ⟨hM, -, hlen, -⟩ := id hT
  have hN := nbr_of hNb hG hM
  have h3 : 3 ≤ T.len := le_trans (by norm_num) hG.five
  have hne : M.Nonempty := ⟨x, hx⟩
  have hn : M ≠ T.labels := by
    rintro rfl
    have : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
    omega
  obtain ⟨κ, hκ⟩ := hB
  -- the bits are constant along `A`-edges
  have hκA : ∀ i ∈ M, T.S11nxt false i ∈ M → κ i = κ (T.S11nxt false i) := by
    intro i hi hi'
    have := hκ (false, i) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hM hi⟩) ⟨hi, hi'⟩
    by_contra hc
    simpa [Strip.S11neg] using this.mpr hc
  -- and differ along a `B`-edge whose ends have bit `0`
  have hκn : ∀ i ∈ M, T.S11nxt true i ∈ M → T.bitR i = false →
      T.bitR (T.S11nxt true i) = false → κ i ≠ κ (T.S11nxt true i) := by
    intro i hi hi' h1 h2
    have := hκ (true, i) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hM hi⟩) ⟨hi, hi'⟩
    exact this.mp (by simp [Strip.S11neg, h1, h2])
  -- the facts at an end of an `A`-run with at least two labels
  have hE : ∀ v ∈ M, ∀ p ∈ M, ∀ w ∉ M, T.AAdj v p → T.AAdj v w →
      ∃ r ∈ M, T.BAdj v r ∧ κ v ≠ κ r ∧ ∀ j ∈ M, T.BAdj v j → j = r := by
    intro v hv p hp w hw hvp hvw
    obtain ⟨r, hvr, hnb, h1, h2⟩ := hend v hv p hp w hw hvp hvw
    have hr : r ∈ M := by
      have : r ∈ T.S11nbrs M v := by rw [hnb]; simp
      exact (mem_nbrs.mp this).1
    refine ⟨r, hr, hvr, ?_, ?_⟩
    · rcases (hN.adjB v hv r).mp hvr with h | h
      · subst h; exact hκn v hv hr h1 h2
      · have hrv : T.S11nxt true r = v := by rw [h]; exact hN.nxt_prv true v hv
        have := hκn r hr (by rw [hrv]; exact hv) h2 (by rw [hrv]; exact h1)
        rw [hrv] at this
        exact this.symm
    · intro j hj hvj
      have : j ∈ T.S11nbrs M v := mem_nbrs.mpr ⟨hj, Or.inr hvj⟩
      rw [hnb] at this
      rcases Finset.mem_insert.mp this with h | h
      · subst h; exact absurd hvj (hN.disj v hv j hvp)
      · exact Finset.mem_singleton.mp h
  have hEn : ∀ v ∈ M, T.S11nxt false v ∉ M → T.S11prv false v ∈ M →
      ∃ r ∈ M, T.BAdj v r ∧ κ v ≠ κ r ∧ ∀ j ∈ M, T.BAdj v j → j = r := fun v hv h1 h2 ↦
    hE v hv _ h2 _ h1 ((hN.adjA v hv _).mpr (Or.inr rfl)) ((hN.adjA v hv _).mpr (Or.inl rfl))
  have hEp : ∀ v ∈ M, T.S11prv false v ∉ M → T.S11nxt false v ∈ M →
      ∃ r ∈ M, T.BAdj v r ∧ κ v ≠ κ r ∧ ∀ j ∈ M, T.BAdj v j → j = r := fun v hv h1 h2 ↦
    hE v hv _ h2 _ h1 ((hN.adjA v hv _).mpr (Or.inl rfl)) ((hN.adjA v hv _).mpr (Or.inr rfl))
  rcases hG.S2runs M hT with ⟨hA, -⟩ | ⟨hA, hB1⟩
  · -- one `A`-run
    exfalso
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (M.filter fun i ↦ T.S11nxt false i ∉ M).card by
      have : (M.filter fun i ↦ T.S11nxt false i ∉ M).card = 1 := hA
      omega)
    obtain ⟨hv, hvn⟩ := Finset.mem_filter.mp hv
    by_cases hp : T.S11prv false v ∈ M
    · obtain ⟨r, hr, -, hk, -⟩ := hEn v hv hvn hp
      exact hk (const_one hR h3 hM hne hn hA κ hκA v hv r hr)
    · have := const_one hR h3 hM hne hn hA _ (indicator_compat hN false hvn hp) x hx v hv
      have hxv : x = v := by simpa using this
      subst hxv
      exact hvn hx'
  -- two `A`-runs and one `B`-run
  have hBn : (M.filter fun i ↦ T.S11nxt true i ∉ M).card = 1 := hB1
  have hBp := (card_prv hN true).trans hB1
  have hAn : (M.filter fun i ↦ T.S11nxt false i ∉ M).card = 2 := hA
  have hAp := (card_prv hN false).trans hA
  -- an end of the `A`-run is an end of the `B`-run
  have hEB : ∀ v ∈ M, (∃ r ∈ M, T.BAdj v r ∧ κ v ≠ κ r ∧ ∀ j ∈ M, T.BAdj v j → j = r) →
      v ∈ (M.filter fun i ↦ T.S11nxt true i ∉ M) ∪ (M.filter fun i ↦ T.S11prv true i ∉ M) := by
    rintro v hv ⟨r, -, -, -, hu⟩
    by_contra hc
    simp only [Finset.mem_union, Finset.mem_filter, hv, true_and, not_or, not_not] at hc
    have h1 := hu _ hc.1 ((hN.adjB v hv _).mpr (Or.inl rfl))
    have h2 := hu _ hc.2 ((hN.adjB v hv _).mpr (Or.inr rfl))
    have hva : v ∈ T.α := List.mem_toFinset.mp (hM hv)
    exact ((hNb ι T hG.five hG.simple v hva).1 true).2.2.2.2.2.2.1 (h1.trans h2.symm)
  -- the single label `h`
  have hex : ∃ h ∈ M, T.S11nxt false h ∉ M ∧ T.S11prv false h ∉ M := by
    by_contra hc
    push Not at hc
    have hd : Disjoint (M.filter fun i ↦ T.S11nxt false i ∉ M)
        (M.filter fun i ↦ T.S11prv false i ∉ M) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      have hi := Finset.mem_filter.mp hi
      exact (Finset.mem_filter.mp hi').2 (hc i hi.1 hi.2)
    have hs : (M.filter fun i ↦ T.S11nxt false i ∉ M) ∪ (M.filter fun i ↦ T.S11prv false i ∉ M) ⊆
        (M.filter fun i ↦ T.S11nxt true i ∉ M) ∪ (M.filter fun i ↦ T.S11prv true i ∉ M) := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
        exact hEB v h1 (hEn v h1 h2 (hc v h1 h2))
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
        exact hEB v h1 (hEp v h1 h2 (by by_contra h4; exact h2 (hc v h1 h4)))
    have h1 := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd] at h1
    have h2 := Finset.card_union_le (M.filter fun i ↦ T.S11nxt true i ∉ M)
      (M.filter fun i ↦ T.S11prv true i ∉ M)
    omega
  obtain ⟨h, hh, hhn, hhp⟩ := hex
  have hconst := const_two hR h3 hM hne hn hN hA hh hhn hhp
  have hxh : x ≠ h := by rintro rfl; exact hhn hx'
  -- no other label is an `A`-run
  have huniq : ∀ v ∈ M, v ≠ h → T.S11nxt false v ∉ M → T.S11prv false v ∉ M → False := by
    intro v hv hvh h1 h2
    have := hconst _ (indicator_compat hN false h1 h2) x hx hxh v hv hvh
    have hxv : x = v := by simpa using this
    subst hxv
    exact h1 hx'
  obtain ⟨v₁, hv₁, h1h⟩ := Finset.exists_mem_ne (by omega : 1 < _) h (s :=
    M.filter fun i ↦ T.S11nxt false i ∉ M)
  obtain ⟨v₂, hv₂, h2h⟩ := Finset.exists_mem_ne (by omega : 1 < _) h (s :=
    M.filter fun i ↦ T.S11prv false i ∉ M)
  obtain ⟨hv₁, h1n⟩ := Finset.mem_filter.mp hv₁
  obtain ⟨hv₂, h2p⟩ := Finset.mem_filter.mp hv₂
  have h1p : T.S11prv false v₁ ∈ M := by
    by_contra hc; exact huniq v₁ hv₁ h1h h1n hc
  have h2n : T.S11nxt false v₂ ∈ M := by
    by_contra hc; exact huniq v₂ hv₂ h2h hc h2p
  have h12 : v₁ ≠ v₂ := by rintro rfl; exact h2p h1p
  -- both are joined to `h`
  have hjoin : ∀ v ∈ M, v ≠ h →
      (∃ r ∈ M, T.BAdj v r ∧ κ v ≠ κ r ∧ ∀ j ∈ M, T.BAdj v j → j = r) →
      T.BAdj v h ∧ ∀ j ∈ M, T.BAdj v j → j = h := by
    rintro v hv hvh ⟨r, hr, hvr, hk, hu⟩
    have : r = h := by
      by_contra hrh
      exact hk (hconst κ hκA v hv hvh r hr hrh)
    subst this
    exact ⟨hvr, hu⟩
  obtain ⟨hb1, hu1⟩ := hjoin v₁ hv₁ h1h (hEn v₁ hv₁ h1n h1p)
  obtain ⟨hb2, hu2⟩ := hjoin v₂ hv₂ h2h (hEp v₂ hv₂ h2p h2n)
  have huh : ∀ j, T.BAdj h j → j = v₁ ∨ j = v₂ := by
    intro j hj
    have a1 := (hN.adjB h hh _).mp hb1.symm
    have a2 := (hN.adjB h hh _).mp hb2.symm
    have a3 := (hN.adjB h hh _).mp hj
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3
    · exact Or.inl (a3.trans a1.symm)
    · exact absurd (a1.trans a2.symm) h12
    · exact Or.inl (a3.trans a1.symm)
    · exact Or.inr (a3.trans a2.symm)
    · exact Or.inr (a3.trans a2.symm)
    · exact Or.inl (a3.trans a1.symm)
    · exact absurd (a1.trans a2.symm) h12
    · exact Or.inl (a3.trans a1.symm)
  -- the three labels are closed under adjacency along `C_B` in `M`
  have hcl : ∀ i ∈ M, ∀ j ∈ M, T.BAdj i j → i ∈ ({v₁, v₂, h} : Finset ι) →
      j ∈ ({v₁, v₂, h} : Finset ι) := by
    intro i _ j hj hij hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl | rfl
    · exact Or.inr (Or.inr (hu1 j hj hij))
    · exact Or.inr (Or.inr (hu2 j hj hij))
    · rcases huh j hij with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hMeq : M = {v₁, v₂, h} := by
    apply Finset.Subset.antisymm
    · intro i hi
      have := const_one hR h3 hM hne hn hB1 (fun i ↦ decide (i ∈ ({v₁, v₂, h} : Finset ι)))
        (fun i hi hi' ↦ by
          have ha : T.BAdj i (T.S11nxt true i) := (hN.adjB i hi _).mpr (Or.inl rfl)
          exact decide_eq_decide.mpr ⟨hcl i hi _ hi' ha, hcl _ hi' i hi ha.symm⟩) i hi h hh
      have h0 : h ∈ ({v₁, v₂, h} : Finset ι) := by simp
      exact (decide_eq_decide.mp this).mpr h0
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
  refine ⟨v₁, v₂, h, hMeq, ?_, hb1, hb2⟩
  have ha : T.AAdj v₁ (T.S11prv false v₁) := (hN.adjA v₁ hv₁ _).mpr (Or.inr rfl)
  have hm := h1p
  rw [hMeq] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with e | e | e
  · exact absurd e.symm ha.ne
  · rwa [e] at ha
  · exfalso
    rw [e] at ha
    rcases (hN.adjA h hh _).mp ha.symm with k | k
    · exact hhn (k ▸ hv₁)
    · exact hhp (k ▸ hv₁)

end S11Six
end SignedPermutationSnarks
end GraphPuzzles
