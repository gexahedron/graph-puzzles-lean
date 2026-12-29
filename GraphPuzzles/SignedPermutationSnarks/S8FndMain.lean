module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: finding a configuration

Case 1 of the proof of Proposition 8.1 (`s8FindOneStatement`), and the last two even parts in
Case 2 (`s8LastTwoStatement`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Fnd

variable {ι : Type} [DecidableEq ι]

/-! ## Case 1 -/

/-- A set of labels that is not constant has at least two elements. -/
theorem two_le_of_not_constOn {T : Strip ι} {L : Finset ι} (h : ¬ T.ConstOn L) : 2 ≤ L.card := by
  by_contra hc
  refine h ?_
  rcases L.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨1, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  · exact ⟨T.ρ a, fun i hi ↦
      congrArg T.ρ (Finset.card_le_one.mp (show L.card ≤ 1 by omega) i hi a ha)⟩

/-- An interval at the first places of both rows with two ratio classes of odd size is doubly
odd. -/
theorem doublyOdd_of_front {U : Strip ι} {R : Finset ι} (hb : U.IsBlockAt R 0 0)
    (h2 : 2 ≤ R.card) (hle : R.card + 2 ≤ U.len) (h1 : Odd (R.filter fun i ↦ U.ρ i = 1).card)
    (hm : Odd (R.filter fun i ↦ U.ρ i = -1).card) : U.DoublyOdd R := by
  have key : ∀ τ : ℤˣ, (U.restrict R).ratioClass τ = R.filter fun i ↦ U.ρ i = τ := by
    intro τ
    ext i
    rw [Strip.ratioClass_restrict, Finset.mem_inter, Strip.mem_ratioClass, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hb.mem_α h.1, h.2⟩, h.1⟩⟩
  refine ⟨⟨hb.isCommonInterval (by omega), h2, hle⟩, U, ⟨0, 0, rfl, hb⟩, ?_, ?_⟩
  · rwa [key]
  · rwa [key]

/-- If an odd part that is not constant is preceded by no even part, the first such part gives a
configuration. -/
theorem config_of_none_before (hAd : S8AdaptedStatement) (hPos : S8PosStatement) {T : Strip ι}
    {E L : Finset ι} {𝓛 : Finset (Finset ι)} (hn : Odd T.len) (hE : T.DoublyOdd E)
    (hTE : T.AdaptedTo E) (hF : (T.erase E).IsFirst ((T.erase E).multBits 1) 𝓛) (hL : L ∈ 𝓛)
    (hodd : Odd L.card) (hc : ¬ T.ConstOn L)
    (hno : ∀ M ∈ 𝓛, Even M.card → ¬ (T.erase E).posA 𝓛 M < (T.erase E).posA 𝓛 L) :
    ∃ K, T.IsConfig E E 𝓛 K := by
  classical
  obtain ⟨hreg, hfst⟩ := hF
  obtain ⟨-, -, -, -, -, -, -, -, -, hrk, -, -⟩ := (hAd ι T E hn hE).2 hTE
  obtain ⟨⟨himA, -⟩, hlt, -, -⟩ := hPos ι _ 𝓛 hreg.part
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image
    (𝓛.filter fun M ↦ Odd M.card ∧ ¬ T.ConstOn M) ((T.erase E).posA 𝓛)
    ⟨L, Finset.mem_filter.mpr ⟨hL, hodd, hc⟩⟩
  obtain ⟨hK𝓛, hKodd, hKc⟩ := Finset.mem_filter.mp hK
  have hKL := hmin L (Finset.mem_filter.mpr ⟨hL, hodd, hc⟩)
  obtain ⟨-, hKA, hKB⟩ := hfst K hK𝓛 (two_le_of_not_constOn hKc)
  refine ⟨K, hE, hTE, hreg, hK𝓛, Or.inl rfl, ?_, ⟨hKodd, hKc, hKA, hKB⟩, ?_, ?_⟩
  · intro M hM
    by_cases h2 : 2 ≤ M.card
    · exact Or.inr (hfst M hM h2).1
    · have h1 := (hreg.part.block M hM).nonempty.card_pos
      refine Or.inl ⟨?_, ?_⟩
      · by_contra h
        exact h2 (two_le_of_not_constOn h)
      · rw [show M.card = 1 by omega]
        exact odd_one
  · intro M hM hMK
    have hMo : Odd M.card := by
      rw [← Nat.not_even_iff_odd]
      exact fun h ↦ hno M hM h (by omega)
    refine ⟨?_, hMo⟩
    by_contra h
    have := hmin M (Finset.mem_filter.mpr ⟨hM, hMo, h⟩)
    omega
  · -- some part follows `K`
    have hKN : (T.erase E).posA 𝓛 K < 𝓛.card :=
      Finset.mem_range.mp (himA ▸ Finset.mem_image_of_mem _ hK𝓛)
    have hN := hreg.odd
    have hs : (T.erase E).posA 𝓛 K + 1 ∈ 𝓛.image ((T.erase E).posA 𝓛) := by
      rw [himA, Finset.mem_range]
      rw [Nat.odd_iff] at hN hKA
      omega
    obtain ⟨M, hM, hMp⟩ := Finset.mem_image.mp hs
    obtain ⟨i, hi⟩ := (hreg.part.block M hM).nonempty
    have hKM := (hlt K hK𝓛 M hM).1.mp (by omega)
    have hiα := (hreg.part.block M hM).subset hi
    rw [Strip.mem_labels] at hiα
    obtain ⟨hiT, hiE⟩ := (Strip.mem_erase_α T).mp hiα
    refine Finset.ssubset_iff_of_subset Finset.subset_union_left |>.mpr ⟨i, ?_, hiE⟩
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Strip.mem_labels T).mpr hiT, ?_⟩)
    intro a ha
    have haα := (hreg.part.block K hK𝓛).subset ha
    rw [Strip.mem_labels] at haα
    have := hKM a ha i hi
    rw [(hrk a haα).1, (hrk i hiα).1]
    omega

/-- Case 1 of the proof of Proposition 8.1. -/
theorem s8FindOneStatement (hAd : S8AdaptedStatement) (hRev : S8ReverseStatement)
    (hPos : S8PosStatement) : S8FindOneStatement := by
  intro ι _ T E L 𝓛 hn hE hTE hF hL hodd hc hcase
  rcases hcase with hno | hno
  · obtain ⟨K, hK⟩ := config_of_none_before hAd hPos hn hE.1 hTE hF hL hodd hc hno
    exact ⟨T, K, .refl, hK⟩
  · obtain ⟨-, h2, -, hlen, -, h3, -, ho1, ho2, -, -, -⟩ := (hAd ι T E hn hE.1).2 hTE
    obtain ⟨hsd, hUE, hα, -, -, hbits, -, hregs⟩ := (hRev ι T E hn hE.1 hTE).1
    obtain ⟨hUreg, hpos⟩ := hregs 𝓛 hF.1
    have hUlen : (T.flipA E.card).len = T.len := by
      simp only [Strip.len, Strip.flipA, List.length_append, List.length_reverse,
        List.length_take, List.length_drop]
      omega
    have hUD : (T.flipA E.card).DoublyOdd E :=
      doublyOdd_of_front hUE.1 h2 (by omega) ho1 ho2
    have hN := hF.1.odd
    have hUF : ((T.flipA E.card).erase E).IsFirst
        (((T.flipA E.card).erase E).multBits 1) 𝓛 := by
      refine ⟨hUreg, fun M hM hM2 ↦ ?_⟩
      obtain ⟨ht, hA, hB⟩ := hF.2 M hM hM2
      obtain ⟨hA', hB'⟩ := hpos M hM
      refine ⟨?_, ?_, hB' ▸ hB⟩
      · have : (M.filter fun i ↦ ((T.flipA E.card).erase E).multBits 1 i = true) =
            M.filter fun i ↦ (T.erase E).multBits 1 i = true := by
          refine Finset.filter_congr fun i hi ↦ ?_
          rw [hbits i ((Strip.mem_labels _).mp ((hF.1.part.block M hM).subset hi))]
        unfold Strip.tOdd
        rw [this]
        exact ht
      · rw [Nat.odd_iff] at hA hN ⊢
        omega
    obtain ⟨K, hK⟩ := config_of_none_before hAd hPos (hUlen ▸ hn) hUD hUE hUF hL hodd hc
      (fun M hM hMe h ↦ hno M hM hMe (by
        have h1 := (hpos M hM).1
        have h2 := (hpos L hL).1
        omega))
    exact ⟨_, K, hsd, hK⟩

/-! ## Case 2 -/

omit [DecidableEq ι] in
/-- The number of labels in a family of sets has the parity of the number of its members of odd
size. -/
theorem even_sum_card (𝒲 : Finset (Finset ι)) :
    Even (∑ L ∈ 𝒲, L.card + 𝒲.card + (𝒲.filter fun L ↦ Even L.card).card) := by
  rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.even_sum _ fun L _ ↦ ?_
  by_cases h : Even L.card
  · simp only [h, ↓reduceIte]
    rw [Nat.even_iff] at h ⊢
    omega
  · simp only [h, ↓reduceIte]
    rw [Nat.even_iff] at h ⊢
    omega

/-- Ranks and positions in the first row: `r(L) ≡ c(L) + f(L)`, where `f(L)` is the number of
parts of even size that precede `L`. -/
theorem rank_parity (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)}
    (hS : S.IsPartition 𝓛) {L : Finset ι} (hL : L ∈ 𝓛) {p q : ℕ} (hb : S.IsBlockAt L p q) :
    Even (p + S.posA 𝓛 L +
      (𝓛.filter fun M ↦ Even M.card ∧ S.posA 𝓛 M < S.posA 𝓛 L).card) := by
  obtain ⟨_, hlt, hrk, _⟩ := hPos ι S 𝓛 hS
  have hA : S.posA 𝓛 L = (𝓛.filter fun M ↦ S.posA 𝓛 M < S.posA 𝓛 L).card :=
    congrArg Finset.card (Finset.filter_congr fun M hM ↦ ((hlt M hM L hL).1).symm)
  have eA := even_sum_card (𝓛.filter fun M ↦ S.posA 𝓛 M < S.posA 𝓛 L)
  rw [← (hrk L hL p q hb).1, ← hA, Finset.filter_filter] at eA
  simp only [and_comm (b := Even _)] at eA
  exact eA

/-- In Case 2 some part has even size. -/
theorem exists_even (hNC : S7NoConstantStatement) (hAd : S8AdaptedStatement)
    (hSign : S8SignStatement) {T : Strip ι} {E : Finset ι} {𝓛 : Finset (Finset ι)}
    (h1 : T.H1) (h3 : T.H3) (hE : T.DoublyOdd E) (hTE : T.AdaptedTo E)
    (hF : (T.erase E).IsFirst ((T.erase E).multBits 1) 𝓛)
    (hc : ∀ L ∈ 𝓛, Odd L.card → ¬ T.ConstOn L → ∃ M ∈ 𝓛, Even M.card) :
    ∃ M ∈ 𝓛, Even M.card := by
  by_contra hno
  have hodd : ∀ L ∈ 𝓛, Odd L.card := fun L hL ↦
    Nat.not_even_iff_odd.mp fun h ↦ hno ⟨L, hL, h⟩
  obtain ⟨-, h2, -, hlen, hOodd, hO3, -, -, -, -, hblk, -⟩ := (hAd ι T E h1.odd hE).2 hTE
  have hB := hblk _ 0 0 (Strip.isBlockAt_labels (T := T.erase E) (by omega))
  have hcard : (T.erase E).labels.card = (T.erase E).len := Strip.card_labels _
  refine hNC ι T T _ h1 h3 .refl hB.isBlock (hcard ▸ hOodd) (by omega) (by omega) ⟨-1, ?_⟩
  intro i hi
  have hi' := hB.mem_restrict.mp hi
  rw [← hF.1.part.cover, s8Union, Finset.mem_biUnion] at hi'
  obtain ⟨L, hL, hiL⟩ := hi'
  have hLc : T.ConstOn L := by
    by_contra h
    exact hno (hc L hL (hodd L hL) h)
  have key := hSign ι _ 𝓛 L hF.1 hL (hodd L hL) hLc i hiL
  have e : ∀ P : Finset ι → Prop, ∀ _ : DecidablePred P,
      (𝓛.filter fun M ↦ Even M.card ∧ P M).card = 0 := by
    intro P _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun M hM h ↦ hno ⟨M, hM, h.1⟩
  rw [e, e] at key
  exact key

/-- Case 2 of the proof of Proposition 8.1: the last two even parts. -/
theorem s8LastTwoStatement (hNC : S7NoConstantStatement) (hAd : S8AdaptedStatement)
    (hFst : S8FirstStatement) (hSign : S8SignStatement) (hPos : S8PosStatement) :
    S8LastTwoStatement := by
  intro ι _ T E 𝓛 h1 h3 hE hTE hF hc
  obtain ⟨-, hevn, hb⟩ := hFst ι T E 𝓛 h1.odd hE hTE hF
  obtain ⟨M, hM, hMe⟩ := exists_even hNC hAd hSign h1 h3 hE.1 hTE hF
    fun L hL ho hn ↦ by
      obtain ⟨M, hM, hMe, -⟩ := (hc L hL ho hn).1
      exact ⟨M, hM, hMe⟩
  obtain ⟨-, hlt, -, -⟩ := hPos ι _ 𝓛 hF.1.part
  set f := (T.erase E).posA 𝓛 with hf
  set ev := 𝓛.filter fun L ↦ Even L.card with hev
  have hmem : ∀ L, L ∈ ev ↔ L ∈ 𝓛 ∧ Even L.card := fun L ↦ Finset.mem_filter
  have hevpos : 0 < ev.card := Finset.card_pos.mpr ⟨M, (hmem M).mpr ⟨hM, hMe⟩⟩
  obtain ⟨Z, hZ, hZmax⟩ := Finset.exists_max_image ev f (Finset.card_pos.mp hevpos)
  have hcZ : (ev.erase Z).card = ev.card - 1 := Finset.card_erase_of_mem hZ
  rw [Nat.even_iff] at hevn
  obtain ⟨F, hFZ, hFmax⟩ := Finset.exists_max_image (ev.erase Z) f
    (Finset.card_pos.mp (by omega))
  have hcF : ((ev.erase Z).erase F).card = ev.card - 1 - 1 := by
    rw [Finset.card_erase_of_mem hFZ, hcZ]
  obtain ⟨hFne, hFev⟩ := Finset.mem_erase.mp hFZ
  obtain ⟨hZ𝓛, hZe⟩ := (hmem Z).mp hZ
  obtain ⟨hF𝓛, hFe⟩ := (hmem F).mp hFev
  have hinj : ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, f L = f L' → L = L' := fun L hL L' hL' ↦
    (hlt L hL L' hL').2.2.1
  have hltFZ : f F < f Z :=
    lt_of_le_of_ne (hZmax F hFev) fun h ↦ hFne (hinj F hF𝓛 Z hZ𝓛 h)
  refine ⟨F, hF𝓛, Z, hZ𝓛, hFe, hZe, hltFZ, ?_, ?_⟩
  · intro p q hbl
    have hp := rank_parity hPos hF.1.part hF𝓛 hbl
    have hset : (𝓛.filter fun M ↦ Even M.card ∧ f M < f F) = (ev.erase Z).erase F := by
      ext L
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, hmem]
      constructor
      · rintro ⟨hL, he, hl⟩
        exact ⟨fun h ↦ (h ▸ hl).false, fun h ↦ (h ▸ hl).not_gt hltFZ, hL, he⟩
      · rintro ⟨hLF, hLZ, hL, he⟩
        exact ⟨hL, he, lt_of_le_of_ne
          (hFmax L (Finset.mem_erase.mpr ⟨hLZ, (hmem L).mpr ⟨hL, he⟩⟩))
          fun h ↦ hLF (hinj L hL F hF𝓛 h)⟩
    rw [← hf, hset, hcF] at hp
    have h2 : 2 ≤ F.card := by
      have := hbl.card_pos
      rw [Nat.even_iff] at hFe
      omega
    have hA := (hF.2 F hF𝓛 h2).2.1
    rw [← hf] at hA
    rw [Nat.even_iff] at hp
    rw [Nat.odd_iff] at hA ⊢
    omega
  · intro L hL hFL hLZ
    have hLo : Odd L.card := by
      rw [← Nat.not_even_iff_odd]
      intro h
      have := hFmax L (Finset.mem_erase.mpr ⟨hLZ, (hmem L).mpr ⟨hL, h⟩⟩)
      omega
    refine ⟨?_, hLo⟩
    by_contra hn
    obtain ⟨N, hN, hNe, hLN⟩ := (hc L hL hLo hn).2
    have hNZ : f N ≤ f Z := hZmax N ((hmem N).mpr ⟨hN, hNe⟩)
    have hset : (𝓛.filter fun M ↦ Even M.card ∧ f M < f L) = ev.erase Z := by
      ext K
      rw [Finset.mem_filter, Finset.mem_erase, hmem]
      constructor
      · rintro ⟨hK, he, hl⟩
        refine ⟨fun h ↦ ?_, hK, he⟩
        rw [h] at hl
        omega
      · rintro ⟨hKZ, hK, he⟩
        have := hFmax K (Finset.mem_erase.mpr ⟨hKZ, (hmem K).mpr ⟨hK, he⟩⟩)
        exact ⟨hK, he, by omega⟩
    have h := (hb L hL hLo (two_le_of_not_constOn hn)).2
    rw [hset, hcZ, Nat.even_iff] at h
    omega

end S8Fnd
end SignedPermutationSnarks
end GraphPuzzles
