module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: Lemma 8.5 and the sign formula

First partitions of a strip adapted to a largest doubly odd interval (`s8FirstStatement`), and the
ratios of a constant part of odd size of a regular partition (`s8SignStatement`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Fst

variable {ι : Type} [DecidableEq ι]

/-! ## Parities -/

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

/-- The function `multBits lam` has multiplier `lam`. -/
theorem hasMult_multBits (S : Strip ι) (lam : ℤˣ) : S.HasMult (S.multBits lam) lam :=
  fun _ _ ↦ decide_eq_true_iff

omit [DecidableEq ι] in
/-- The two ratio classes of a set of labels. -/
theorem card_plus_minus (ρ : ι → ℤˣ) (J : Finset ι) :
    (J.filter fun i ↦ ρ i = 1).card + (J.filter fun i ↦ ρ i ≠ 1).card = J.card :=
  Finset.card_filter_add_card_filter_not _

omit [DecidableEq ι] in
theorem minus_eq (ρ : ι → ℤˣ) (J : Finset ι) :
    (J.filter fun i ↦ ρ i = -1) = J.filter fun i ↦ ρ i ≠ 1 := by
  refine Finset.filter_congr fun i _ ↦ ?_
  rcases Int.units_eq_one_or (ρ i) with h | h <;> rw [h] <;> decide

/-- The ratio classes of a set of labels, written as filters. -/
theorem ratioClass_restrict_eq {T : Strip ι} {J : Finset ι} (hJ : J ⊆ T.labels) (τ : ℤˣ) :
    (T.restrict J).ratioClass τ = J.filter fun i ↦ T.ρ i = τ := by
  ext i
  rw [Strip.ratioClass_restrict, Finset.mem_inter, Strip.mem_ratioClass, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩
    exact ⟨h', h⟩
  · rintro ⟨h', h⟩
    exact ⟨⟨(Strip.mem_labels T).mp (hJ h'), h⟩, h'⟩

/-- Ranks and positions: `r(L) ≡ c(L) + f(L)`, where `f(L)` is the number of parts of even size that
precede `L`. -/
theorem rank_parity (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)}
    (hS : S.IsPartition 𝓛) {L : Finset ι} (hL : L ∈ 𝓛) {p q : ℕ} (hb : S.IsBlockAt L p q) :
    Even (p + S.posA 𝓛 L +
      (𝓛.filter fun M ↦ Even M.card ∧ S.posA 𝓛 M < S.posA 𝓛 L).card) ∧
    Even (q + S.posB 𝓛 L +
      (𝓛.filter fun M ↦ Even M.card ∧ S.posB 𝓛 M < S.posB 𝓛 L).card) := by
  obtain ⟨_, hlt, hrk, _⟩ := hPos ι S 𝓛 hS
  obtain ⟨hp, hq⟩ := hrk L hL p q hb
  have hA : S.posA 𝓛 L = (𝓛.filter fun M ↦ S.posA 𝓛 M < S.posA 𝓛 L).card :=
    congrArg Finset.card (Finset.filter_congr fun M hM ↦ ((hlt M hM L hL).1).symm)
  have hB : S.posB 𝓛 L = (𝓛.filter fun M ↦ S.posB 𝓛 M < S.posB 𝓛 L).card :=
    congrArg Finset.card (Finset.filter_congr fun M hM ↦ ((hlt M hM L hL).2.1).symm)
  have eA := even_sum_card (𝓛.filter fun M ↦ S.posA 𝓛 M < S.posA 𝓛 L)
  have eB := even_sum_card (𝓛.filter fun M ↦ S.posB 𝓛 M < S.posB 𝓛 L)
  rw [← hp, ← hA, Finset.filter_filter] at eA
  rw [← hq, ← hB, Finset.filter_filter] at eB
  simp only [and_comm (b := Even _)] at eA eB
  exact ⟨eA, eB⟩

/-! ## The sign formula -/

/-- Equation (51) (`eq:blk:sign`). -/
theorem s8SignStatement (hPos : S8PosStatement) (hSum : BlockSumStatement) :
    S8SignStatement := by
  intro ι _ S 𝓛 L hreg hL hodd hconst i hi
  obtain ⟨p, q, hb⟩ := hreg.part.block L hL
  obtain ⟨hA, hB⟩ := rank_parity hPos hreg.part hL hb
  have h1 := hreg.bits L hL
  rw [hSum ι S _ 1 L p q (hasMult_multBits S 1) hb] at h1
  generalize (𝓛.filter fun M ↦ Even M.card ∧ S.posA 𝓛 M < S.posA 𝓛 L).card = fA at *
  generalize (𝓛.filter fun M ↦ Even M.card ∧ S.posB 𝓛 M < S.posB 𝓛 L).card = fB at *
  have h2 : Odd (L.card * (p + q) + (L.filter fun i ↦ S.ρ i ≠ 1).card) ↔
      Odd (p + q + (L.filter fun i ↦ S.ρ i ≠ 1).card) := by
    simp only [Nat.odd_add, Nat.odd_mul, hodd, true_and]
  rw [h2] at h1
  obtain ⟨τ, hτ⟩ := hconst
  rw [hτ i hi]
  rcases Int.units_eq_one_or τ with rfl | rfl
  · have h0 : (L.filter fun i ↦ S.ρ i ≠ 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j hj h ↦ h (hτ j hj)
    rw [h0] at h1
    have : Odd (fA + fB) := by
      simp only [Nat.odd_iff, Nat.even_iff] at *
      omega
    rw [this.neg_one_pow, neg_neg]
  · have h0 : (L.filter fun i ↦ S.ρ i ≠ 1) = L := by
      rw [Finset.filter_eq_self]
      intro j hj
      rw [hτ j hj]
      decide
    rw [h0] at h1
    have : Even (fA + fB) := by
      simp only [Nat.odd_iff, Nat.even_iff] at *
      omega
    rw [this.neg_one_pow]

/-! ## First partitions -/

/-- **Lemma 8.5** (`lem:blk:first`). -/
theorem s8FirstStatement (hDO : S7DoublyOddStatement) (hMax : S8MaxStatement)
    (hAd : S8AdaptedStatement) (hCut : S8CutStatement) (hPos : S8PosStatement)
    (hSum : BlockSumStatement) : S8FirstStatement := by
  intro ι _ T E 𝓛 hn hE hTE hF
  obtain ⟨hreg, hfst⟩ := hF
  obtain ⟨-, h2E, hEl, hlen, hOodd, -, hOl, -, -, -, hblk, -⟩ := (hAd ι T E hn hE.1).2 hTE
  obtain ⟨-, -, hrk, hcover⟩ := hPos ι _ 𝓛 hreg.part
  refine ⟨?_, ?_, ?_⟩
  · -- (a), even parts are doubly odd
    intro L hL hev
    obtain ⟨p, q, hb⟩ := hreg.part.block L hL
    have hbT := hblk L p q hb
    have hpos := hb.card_pos
    have hle := hb.card_le
    have h2 : 2 ≤ L.card := by
      rw [Nat.even_iff] at hev
      omega
    have ht := (hfst L hL h2).1
    rw [hSum ι _ _ 1 L p q (hasMult_multBits _ 1) hb] at ht
    have hm : Odd (L.filter fun i ↦ T.ρ i ≠ 1).card :=
      (Nat.odd_add'.mp ht).mpr (hev.mul_right _)
    have hc := card_plus_minus T.ρ L
    have hp : Odd (L.filter fun i ↦ T.ρ i = 1).card := by
      rw [Nat.odd_iff] at hm ⊢
      rw [Nat.even_iff] at hev
      omega
    have hm' : Odd (L.filter fun i ↦ T.ρ i = -1).card := by rwa [minus_eq]
    refine ⟨?_, hp, hm'⟩
    rw [hDO ι T T L .refl hbT.isBlock h2 (by omega), ratioClass_restrict_eq hbT.subset,
      ratioClass_restrict_eq hbT.subset]
    exact ⟨hp, hm'⟩
  · -- (a), the number of even parts
    have h := even_sum_card 𝓛
    have hodd := hreg.odd
    rw [← hcover] at h
    simp only [Nat.odd_iff, Nat.even_iff] at *
    omega
  · -- (b)
    intro L hL hodd h2
    obtain ⟨ht, hpA, -⟩ := hfst L hL h2
    have key : ∀ p q, (T.erase E).IsBlockAt L p q → Odd p := by
      intro p q hb
      -- `L` is not the only part
      have hp1 : 1 ≤ p := by
        obtain ⟨M, hM⟩ := Finset.card_pos.mp hpA.pos
        have hM𝓛 := (Finset.mem_filter.mp hM).1
        have hlt := ((hPos ι _ 𝓛 hreg.part).2.1 M hM𝓛 L hL).1.mpr (Finset.mem_filter.mp hM).2
        rw [(hrk L hL p q hb).1]
        refine le_trans ?_ (Finset.single_le_sum (f := fun L' : Finset ι ↦ L'.card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hM𝓛, hlt⟩))
        exact (hreg.part.block M hM𝓛).nonempty.card_pos
      have hltL : L.card < (T.erase E).len := by
        have := hb.leA
        omega
      have hLsub : L ⊆ T.labels \ E := hOl ▸ hb.subset
      obtain ⟨hsd, hU0, -, -, -, hcount, -⟩ := hCut ι T E L p q hn hE.1 hTE hb hltL
      have hUl : (T.cutOff E p q).labels = T.labels := by
        ext i
        rw [Strip.mem_labels, Strip.mem_labels]
        exact List.mem_rotate
      have hUlen : (T.cutOff E p q).len = T.len := by
        rw [← Strip.card_labels, hUl, Strip.card_labels]
      have hcard : (T.labels \ L).card = T.len - L.card :=
        Strip.card_compl (hLsub.trans Finset.sdiff_subset)
      have hLodd := Nat.odd_iff.mp hodd
      have hnodd := Nat.odd_iff.mp hn
      -- the complement of `L`
      have hX : (T.cutOff E p q).IsBlock (T.labels \ L) := by
        have hmem : ∀ i, i ∈ T.labels \ L ↔ i ∈ (T.cutOff E p q).α ∧ i ∉ L := by
          intro i
          rw [Finset.mem_sdiff, ← hUl, Strip.mem_labels]
        refine ⟨L.card, L.card, Strip.isBlockAt_of_bounds ?_ ?_ ?_ ?_⟩
        · rw [← Finset.card_pos]
          omega
        · rw [hUl]
          exact Finset.sdiff_subset
        · intro i hi
          obtain ⟨h1, h2⟩ := (hmem i).mp hi
          have h3 := hU0.rkA_of_notMem h1 h2
          have h4 := Strip.rkA_lt h1
          omega
        · intro i hi
          obtain ⟨h1, h2⟩ := (hmem i).mp hi
          have h3 := hU0.rkB_of_notMem h1 h2
          have h4 := Strip.rkB_lt h1
          omega
      have hEX : E ⊂ T.labels \ L := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun h ↦ ?_⟩
        · exact Finset.mem_sdiff.mpr ⟨hEl hi, fun h ↦ (Finset.mem_sdiff.mp (hLsub h)).2 hi⟩
        · have := congrArg Finset.card h
          omega
      have hev := ((hMax ι _ E ((hMax ι T E hE).1 _ hsd)).2 _ hX
        (by rw [Nat.even_iff]; omega) (by omega) hEX).1
      have hcl : ((T.cutOff E p q).erase L).ratioClass 1 =
          (T.labels \ L).filter fun i ↦ (T.cutOff E p q).ρ i = 1 := by
        ext i
        rw [Strip.mem_ratioClass, Strip.mem_erase_α, Finset.mem_filter, Finset.mem_sdiff, ← hUl,
          Strip.mem_labels]
        rfl
      rw [hcl, ← Nat.not_even_iff_odd] at hcount
      have h1 : ¬ Odd ((L.filter fun i ↦ T.ρ i = 1).card + (q + 1)) :=
        fun h ↦ hcount.mpr h hev
      rw [hSum ι _ _ 1 L p q (hasMult_multBits _ 1) hb] at ht
      have h2 : Odd (p + q + (L.filter fun i ↦ T.ρ i ≠ 1).card) := by
        have h3 : Odd (L.card * (p + q) + (L.filter fun i ↦ T.ρ i ≠ 1).card) := ht
        simpa only [Nat.odd_add, Nat.odd_mul, hodd, true_and] using h3
      have hc := card_plus_minus T.ρ L
      rw [Nat.odd_iff] at h1 h2 ⊢
      omega
    refine ⟨key, ?_⟩
    obtain ⟨p, q, hb⟩ := hreg.part.block L hL
    have h1 := (rank_parity hPos hreg.part hL hb).1
    have h2 := key p q hb
    rw [Nat.odd_iff] at h2 hpA
    rw [Nat.even_iff] at h1 ⊢
    omega

end S8Fst
end SignedPermutationSnarks
end GraphPuzzles
