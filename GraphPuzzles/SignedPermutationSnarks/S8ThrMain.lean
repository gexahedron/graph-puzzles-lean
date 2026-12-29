module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import Mathlib.Algebra.BigOperators.Ring.Nat

@[expose] public section

/-!
# Lemma 8.8: every through quadruple extends over `S`

Equation (42) (`eq:blk:cross`) and Lemma 8.8 (`lem:blk:through`) for a strip with the data
`Strip.IsRotated`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Thr

variable {ι : Type} [DecidableEq ι] {S : Strip ι} {lam : ℤˣ} {𝓔 𝓛 𝒲 : Finset (Finset ι)}
  {R : Finset ι}

/-- The bits of a union of entries that is a block, equation (41) (`eq:blk:W`). -/
theorem block_bits (hJoin : S8JoinStatement) (hSum : S8SumStatement)
    (h : S.IsRotated lam 𝓔 R) (hW : 𝒲 ⊆ 𝓔) (hB : S.IsBlock (s8Union 𝒲)) :
    ∃ j₀ k₀, 𝒲.image (S.posA 𝓔) = Finset.Ico j₀ (j₀ + 𝒲.card) ∧
      𝒲.image (S.posB 𝓔) = Finset.Ico k₀ (k₀ + 𝒲.card) ∧
      (Strip.tOdd (S.multBits lam) (s8Union 𝒲) ↔ Odd (𝒲.card * (1 + j₀ + k₀) +
        (𝒲.filter fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e).card)) := by
  obtain ⟨-, -, -, hI⟩ := hJoin ι S 𝓔 𝒲 (S.multBits lam) h.part hW
  obtain ⟨j₀, k₀, hj, hk⟩ := hI hB
  refine ⟨j₀, k₀, hj, hk, ?_⟩
  have := hSum ι S 𝓔 𝒲 (S.multBits lam) (fun e ↦ decide (S.posA 𝓔 R < S.posA 𝓔 e)) j₀ k₀
    h.part hW (fun e he ↦ by
      rw [h.bits e he]
      by_cases hd : S.posA 𝓔 R < S.posA 𝓔 e <;> simp [hd]) hj hk
  simpa using this

/-- If an interval of entries contains an entry not after `R` and an entry after `R`, it contains
`R` and the entry that follows `R`. -/
theorem mem_of_cross (hPos : S8PosStatement) (h : S.IsRotated lam 𝓔 R) (hW : 𝒲 ⊆ 𝓔) {j₀ : ℕ}
    (hj : 𝒲.image (S.posA 𝓔) = Finset.Ico j₀ (j₀ + 𝒲.card)) {e e' : Finset ι}
    (he : e ∈ 𝒲) (he' : e' ∈ 𝒲) (h1 : S.posA 𝓔 e ≤ S.posA 𝓔 R)
    (h2 : S.posA 𝓔 R < S.posA 𝓔 e') :
    R ∈ 𝒲 ∧ ∃ e ∈ 𝒲, S.posA 𝓔 e = S.posA 𝓔 R + 1 := by
  have a1 := hj ▸ Finset.mem_image_of_mem (S.posA 𝓔) he
  have a2 := hj ▸ Finset.mem_image_of_mem (S.posA 𝓔) he'
  rw [Finset.mem_Ico] at a1 a2
  have b1 : S.posA 𝓔 R ∈ 𝒲.image (S.posA 𝓔) := by rw [hj, Finset.mem_Ico]; omega
  have b2 : S.posA 𝓔 R + 1 ∈ 𝒲.image (S.posA 𝓔) := by rw [hj, Finset.mem_Ico]; omega
  obtain ⟨f, hf, hfR⟩ := Finset.mem_image.mp b1
  have : f = R := ((hPos ι S 𝓔 h.part).2.1 f (hW hf) R h.mem).2.2.1 hfR
  exact ⟨this ▸ hf, Finset.mem_image.mp b2⟩

/-- Equation (42) (`eq:blk:cross`). -/
theorem s8CrossStatement (hPos : S8PosStatement) (hJoin : S8JoinStatement)
    (hSum : S8SumStatement) : S8CrossStatement := by
  intro ι _ S lam 𝓔 𝒲 R h hW hB hev ht
  obtain ⟨j₀, k₀, hj, -, hb⟩ := block_bits hJoin hSum h hW hB
  have hodd := (Nat.odd_add.mp (hb.mp ht))
  have hδ : Odd (𝒲.filter fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e).card := by
    rcases Nat.even_or_odd (𝒲.filter fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e).card with h' | h'
    · exact absurd (hodd.mpr h') (Nat.not_odd_iff_even.mpr (hev.mul_right _))
    · exact h'
  obtain ⟨e', he'⟩ := Finset.card_pos.mp hδ.pos
  rw [Finset.mem_filter] at he'
  have : ∃ e ∈ 𝒲, S.posA 𝓔 e ≤ S.posA 𝓔 R := by
    by_contra hno
    push Not at hno
    rw [Finset.filter_true_of_mem hno] at hδ
    exact Nat.not_odd_iff_even.mpr hev hδ
  obtain ⟨e, he, hle⟩ := this
  exact mem_of_cross hPos h hW hj he he'.1 hle he'.2

/-! ## Sizes -/

theorem len_even (h : S.IsRotated lam 𝓔 R) : Even S.len := by
  rw [← S.card_ratioClass_add]; exact h.even1.add h.even2

theorem two_le_len (h : S.IsRotated lam 𝓔 R) : 2 ≤ S.len := by
  have h1 := (h.part.block R h.mem).nonempty.card_pos
  have h2 := (h.part.block R h.mem).card_le
  have := h.evenR.two_dvd
  omega

theorem even_ratioClass (h : S.IsRotated lam 𝓔 R) (τ : ℤˣ) : Even (S.ratioClass τ).card := by
  rcases unit_cases τ with rfl | rfl
  · exact h.even1
  · exact h.even2

theorem hasMult_multBits (S : Strip ι) (μ : ℤˣ) : S.HasMult (S.multBits μ) μ := by
  intro i _
  simp only [Strip.multBits, decide_eq_true_eq]

/-- The sum of all values of a function with a multiplier is even. -/
theorem not_tOdd_labels (hBlock : BlockSumStatement) (h : S.IsRotated lam 𝓔 R) (μ : ℤˣ) :
    ¬ Strip.tOdd (S.multBits μ) S.labels := by
  have h2 := two_le_len h
  rw [hBlock ι S _ μ S.labels 0 0 (hasMult_multBits S μ) (S.isBlockAt_labels (by omega))]
  have : (S.labels.filter fun i ↦ S.ρ i ≠ μ) = S.ratioClass (-μ) :=
    Finset.filter_congr fun i _ ↦ unit_ne_iff _ _
  rw [this, Nat.not_odd_iff_even]
  simpa using even_ratioClass h (-μ)

/-- The number of labels in the entries before `R` is odd. -/
theorem odd_sum_before (hPos : S8PosStatement) (hJoin : S8JoinStatement)
    (h : S.IsRotated lam 𝓔 R) :
    Odd (∑ e ∈ 𝓔.filter (fun e ↦ S.posA 𝓔 e < S.posA 𝓔 R), e.card) := by
  obtain ⟨-, hord, -, -⟩ := hPos ι S 𝓔 h.part
  rw [← (hJoin ι S 𝓔 _ (S.multBits lam) h.part (Finset.filter_subset _ 𝓔)).2.1]
  convert h.oddV using 2
  ext i
  simp only [s8Union, Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · rintro ⟨e, ⟨he, hlt⟩, hi⟩
    exact ⟨(h.part.block e he).subset hi, fun a ha ↦ (hord e he R h.mem).1.mp hlt i hi a ha⟩
  · rintro ⟨hi, hlt⟩
    rw [← h.part.cover] at hi
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi
    refine ⟨e, ⟨he, ?_⟩, hie⟩
    by_contra hge
    rcases Nat.lt_or_eq_of_le (not_lt.mp hge) with h' | h'
    · obtain ⟨a, ha⟩ := (h.part.block R h.mem).nonempty
      have := (hord R h.mem e he).1.mp h' a ha i hie
      have := hlt a ha
      omega
    · have : R = e := (hord R h.mem e he).2.2.1 h'
      exact lt_irrefl _ (hlt i (this ▸ hie))

/-! ## Positions in a coarser partition all of whose parts have an odd number of entries -/

theorem posA_eq_card (hPos : S8PosStatement) (h : S.IsPartition 𝓛) {L : Finset ι} (hL : L ∈ 𝓛) :
    (𝓛.filter fun L' ↦ S.posA 𝓛 L' < S.posA 𝓛 L).card = S.posA 𝓛 L := by
  conv_rhs => rw [Strip.posA]
  exact congrArg _ (Finset.filter_congr fun L' hL' ↦ ((hPos ι S 𝓛 h).2.1 L' hL' L hL).1)

theorem posB_eq_card (hPos : S8PosStatement) (h : S.IsPartition 𝓛) {L : Finset ι} (hL : L ∈ 𝓛) :
    (𝓛.filter fun L' ↦ S.posB 𝓛 L' < S.posB 𝓛 L).card = S.posB 𝓛 L := by
  conv_rhs => rw [Strip.posB]
  exact congrArg _ (Finset.filter_congr fun L' hL' ↦ ((hPos ι S 𝓛 h).2.1 L' hL' L hL).2.1)

/-- A sum of odd numbers has the parity of the number of its terms. -/
theorem odd_sum_of_odd {κ : Type} (s : Finset κ) (f : κ → ℕ) (hf : ∀ a ∈ s, Odd (f a)) :
    Odd (∑ a ∈ s, f a) ↔ Odd s.card := by
  rw [Finset.odd_sum_iff_odd_card_odd, Finset.filter_true_of_mem hf]

theorem parity_posA (hPos : S8PosStatement) (hCoarse : S8CoarsePosStatement)
    (hE : S.IsPartition 𝓔) (hL : S.IsPartition 𝓛)
    (hparts : ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L) (hodd : ∀ L ∈ 𝓛, Odd (s8Mult 𝓔 L))
    {L e : Finset ι} (hLm : L ∈ 𝓛) (he : e ∈ 𝓔) (heL : e ⊆ L)
    (hmin : ∀ e' ∈ 𝓔, e' ⊆ L → S.posA 𝓔 e ≤ S.posA 𝓔 e') :
    Odd (S.posA 𝓔 e) ↔ Odd (S.posA 𝓛 L) := by
  have h1 := ((hCoarse ι S 𝓔 𝓛 hE hL hparts).2.2.1 L hLm e he heL).1
  have h0 : (𝓔.filter fun e' ↦ e' ⊆ L ∧ S.posA 𝓔 e' < S.posA 𝓔 e) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e' he' hc ↦ absurd hc.2 (not_lt.mpr (hmin e' he' hc.1))
  rw [h1, h0, Finset.card_empty, Nat.add_zero,
    odd_sum_of_odd _ _ fun a ha ↦ hodd a (Finset.mem_filter.mp ha).1, posA_eq_card hPos hL hLm]

theorem parity_posB (hPos : S8PosStatement) (hCoarse : S8CoarsePosStatement)
    (hE : S.IsPartition 𝓔) (hL : S.IsPartition 𝓛)
    (hparts : ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L) (hodd : ∀ L ∈ 𝓛, Odd (s8Mult 𝓔 L))
    {L e : Finset ι} (hLm : L ∈ 𝓛) (he : e ∈ 𝓔) (heL : e ⊆ L)
    (hmin : ∀ e' ∈ 𝓔, e' ⊆ L → S.posB 𝓔 e ≤ S.posB 𝓔 e') :
    Odd (S.posB 𝓔 e) ↔ Odd (S.posB 𝓛 L) := by
  have h1 := ((hCoarse ι S 𝓔 𝓛 hE hL hparts).2.2.1 L hLm e he heL).2
  have h0 : (𝓔.filter fun e' ↦ e' ⊆ L ∧ S.posB 𝓔 e' < S.posB 𝓔 e) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e' he' hc ↦ absurd hc.2 (not_lt.mpr (hmin e' he' hc.1))
  rw [h1, h0, Finset.card_empty, Nat.add_zero,
    odd_sum_of_odd _ _ fun a ha ↦ hodd a (Finset.mem_filter.mp ha).1, posB_eq_card hPos hL hLm]

/-- The number of entries of a union of entries. -/
theorem mult_union (hJoin : S8JoinStatement) (hE : S.IsPartition 𝓔) (hW : 𝒲 ⊆ 𝓔) :
    s8Mult 𝓔 (s8Union 𝒲) = 𝒲.card := by
  have h1 := (hJoin ι S 𝓔 𝒲 (fun _ ↦ false) hE hW).1
  rw [s8Mult, Finset.filter_congr h1, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hW]

/-- If the number of parts of the obstruction is odd, every part has an odd number of entries. -/
theorem odd_mult (hJoin : S8JoinStatement) (hCoarse : S8CoarsePosStatement)
    (hCross : S8CrossStatement) (h : S.IsRotated lam 𝓔 R) (hL : S.IsPartition 𝓛)
    (hparts : ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L)
    (hcomp : ∀ L ∈ 𝓛, S8Compound 𝓔 L → Strip.tOdd (S.multBits lam) L) (hN : Odd 𝓛.card) :
    ∀ L ∈ 𝓛, Odd (s8Mult 𝓔 L) := by
  obtain ⟨hm, -, -, hcard⟩ := hCoarse ι S 𝓔 𝓛 h.part hL hparts
  have hR : ∀ L ∈ 𝓛, ¬ Odd (s8Mult 𝓔 L) → R ⊆ L := by
    intro L hLm hev
    rcases hparts L hLm with hLE | ⟨𝒲, hW, h2, rfl⟩
    · exact absurd (by rw [(hm L hLm).1 hLE]; exact odd_one) hev
    · rw [mult_union hJoin h.part hW, Nat.not_odd_iff_even] at hev
      exact ((hJoin ι S 𝓔 𝒲 (S.multBits lam) h.part hW).1 R h.mem).mpr
        (hCross ι S lam 𝓔 𝒲 R h hW (hL.block _ hLm) hev (hcomp _ hLm ⟨𝒲, hW, h2, rfl⟩)).1
  have h1 : (𝓛.filter fun L ↦ ¬ Odd (s8Mult 𝓔 L)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun L hLm L' hLm' ↦ ?_
    rw [Finset.mem_filter] at hLm hLm'
    by_contra hne
    obtain ⟨a, ha⟩ := (h.part.block R h.mem).nonempty
    exact Finset.disjoint_left.mp (hL.disj L hLm.1 L' hLm'.1 hne) (hR L hLm.1 hLm.2 ha)
      (hR L' hLm'.1 hLm'.2 ha)
  have h2 := h.oddN
  rw [hcard, Finset.odd_sum_iff_odd_card_odd] at h2
  have h3 := Finset.card_filter_add_card_filter_not (s := 𝓛) (fun L ↦ Odd (s8Mult 𝓔 L))
  have h0 : (𝓛.filter fun L ↦ ¬ Odd (s8Mult 𝓔 L)).card = 0 := by
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := hN
    omega
  intro L hLm
  by_contra hno
  exact Finset.notMem_empty L (Finset.card_eq_zero.mp h0 ▸ Finset.mem_filter.mpr ⟨hLm, hno⟩)

/-! ## The perfect matching -/

/-- `H(S, t') - Q` has a perfect matching for `Q = {v_1, v_m}` and for `Q = {u_1, u_m}`. -/
theorem hasPM (hBlock : BlockSumStatement) (hPos : S8PosStatement) (hJoin : S8JoinStatement)
    (hSum : S8SumStatement) (hCoarse : S8CoarsePosStatement) (hQuot : S8QuotBStatement)
    (h : S.IsRotated lam 𝓔 R) (c : Bool) :
    S.HasPM (S.multBits lam) (S.endSet c c (!c) (!c)) := by
  by_contra hno
  obtain ⟨hordI, hord, -, -⟩ := hPos ι S 𝓔 h.part
  have hN2 : 2 ≤ 𝓔.card := by
    have := hordI.1 ▸ Finset.mem_image_of_mem (S.posA 𝓔) h.mem
    rw [Finset.mem_range] at this
    have := h.posR.pos
    omega
  obtain ⟨𝓛, hC⟩ := hQuot ι S (S.multBits lam) 𝓔 c c (!c) (!c) h.part hN2 h.cprop
    (by cases c <;> rfl) (not_tOdd_labels hBlock h lam) hno
  have hodd := odd_mult hJoin hCoarse (s8CrossStatement hPos hJoin hSum) h hC.part hC.parts
    (fun L hL hc ↦ (hC.compound L hL hc).1) (hC.endA.mpr rfl)
  -- entries that are parts lie after `R`
  have hsingle : ∀ e ∈ 𝓛, e ∈ 𝓔 → S.posA 𝓔 R < S.posA 𝓔 e := by
    intro e heL he
    have hself : ∀ e' ∈ 𝓔, e' ⊆ e → e' = e := by
      intro e' he' hsub
      by_contra hne
      obtain ⟨a, ha⟩ := (h.part.block e' he').nonempty
      exact Finset.disjoint_left.mp (h.part.disj e' he' e he hne) ha (hsub ha)
    have pA := parity_posA hPos hCoarse h.part hC.part hC.parts hodd heL he subset_rfl
      fun e' he' hs ↦ (hself e' he' hs) ▸ le_rfl
    have pB := parity_posB hPos hCoarse h.part hC.part hC.parts hodd heL he subset_rfl
      fun e' he' hs ↦ (hself e' he' hs) ▸ le_rfl
    have h1 := hC.single e heL he
    rw [h.bits e he] at h1
    by_contra hle
    simp only [hle, ↓reduceIte] at h1
    rw [Nat.odd_iff, Nat.odd_iff] at h1 pA pB
    cases c <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at h1 <;>
      omega
  -- unions of entries contain an odd number of entries after `R`
  have hcomp : ∀ 𝒲 ⊆ 𝓔, 2 ≤ 𝒲.card → s8Union 𝒲 ∈ 𝓛 →
      Odd (𝒲.filter fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e).card ∧
      ∃ j₀, 𝒲.image (S.posA 𝓔) = Finset.Ico j₀ (j₀ + 𝒲.card) := by
    intro 𝒲 hW h2 hWL
    obtain ⟨j₀, k₀, hj, hk, hb⟩ := block_bits hJoin hSum h hW (hC.part.block _ hWL)
    have hsub := (hJoin ι S 𝓔 𝒲 (S.multBits lam) h.part hW).1
    obtain ⟨ht, hA, hB⟩ := hC.compound _ hWL ⟨𝒲, hW, h2, rfl⟩
    have hj0 : j₀ ∈ 𝒲.image (S.posA 𝓔) := by rw [hj, Finset.mem_Ico]; omega
    have hk0 : k₀ ∈ 𝒲.image (S.posB 𝓔) := by rw [hk, Finset.mem_Ico]; omega
    obtain ⟨e, he, hej⟩ := Finset.mem_image.mp hj0
    obtain ⟨f, hf, hfk⟩ := Finset.mem_image.mp hk0
    have pA := parity_posA hPos hCoarse h.part hC.part hC.parts hodd hWL (hW he)
      ((hsub e (hW he)).mpr he) fun e' he' hs ↦ by
        have := hj ▸ Finset.mem_image_of_mem (S.posA 𝓔) ((hsub e' he').mp hs)
        rw [hej]; exact (Finset.mem_Ico.mp this).1
    have pB := parity_posB hPos hCoarse h.part hC.part hC.parts hodd hWL (hW hf)
      ((hsub f (hW hf)).mpr hf) fun e' he' hs ↦ by
        have := hk ▸ Finset.mem_image_of_mem (S.posB 𝓔) ((hsub e' he').mp hs)
        rw [hfk]; exact (Finset.mem_Ico.mp this).1
    rw [hej] at pA
    rw [hfk] at pB
    refine ⟨?_, j₀, hj⟩
    have hev : Even (1 + j₀ + k₀) := by
      rw [Nat.even_iff] at hA hB ⊢
      rw [Nat.odd_iff, Nat.odd_iff] at pA pB
      cases c <;>
        simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at hA hB <;>
        omega
    have h3 := hb.mp ht
    rw [Nat.odd_add'] at h3
    exact h3.mpr (hev.mul_left _)
  -- a part that contains an entry not after `R` contains `R`
  have hall : ∀ e ∈ 𝓔, S.posA 𝓔 e ≤ S.posA 𝓔 R → ∀ L ∈ 𝓛, e ⊆ L →
      ∃ 𝒲 ⊆ 𝓔, 2 ≤ 𝒲.card ∧ L = s8Union 𝒲 ∧ R ∈ 𝒲 := by
    intro e he hle L hL heL
    rcases hC.parts L hL with hLE | ⟨𝒲, hW, h2, rfl⟩
    · have hlt := hsingle L hL hLE
      obtain ⟨a, ha⟩ := (h.part.block e he).nonempty
      have : e = L := by
        by_contra hne
        exact Finset.disjoint_left.mp (h.part.disj e he L hLE hne) ha (heL ha)
      rw [this] at hle
      omega
    · obtain ⟨hδ, j₀, hj⟩ := hcomp 𝒲 hW h2 hL
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hδ.pos
      rw [Finset.mem_filter] at he'
      have heW := ((hJoin ι S 𝓔 𝒲 (S.multBits lam) h.part hW).1 e he).mp heL
      exact ⟨𝒲, hW, h2, rfl, (mem_of_cross hPos h hW hj heW he'.1 hle he'.2).1⟩
  have hin := (hCoarse ι S 𝓔 𝓛 h.part hC.part hC.parts).2.1
  obtain ⟨X, hX, hRX⟩ := hin R h.mem
  obtain ⟨𝒲, hW, h2, rfl, hRW⟩ := hall R h.mem le_rfl X hX hRX
  obtain ⟨hsub, hcard, -, -⟩ := hJoin ι S 𝓔 𝒲 (S.multBits lam) h.part hW
  have hbefore : ∀ e ∈ 𝓔, S.posA 𝓔 e ≤ S.posA 𝓔 R → e ⊆ s8Union 𝒲 := by
    intro e he hle
    obtain ⟨L, hL, heL⟩ := hin e he
    obtain ⟨𝒲', hW', -, rfl, hR'⟩ := hall e he hle L hL heL
    have hRL : R ⊆ s8Union 𝒲' :=
      ((hJoin ι S 𝓔 𝒲' (S.multBits lam) h.part hW').1 R h.mem).mpr hR'
    obtain ⟨a, ha⟩ := (h.part.block R h.mem).nonempty
    have : s8Union 𝒲' = s8Union 𝒲 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hC.part.disj _ hL _ hX hne) (hRL ha) (hRX ha)
    exact this ▸ heL
  -- the size of `X` is even
  have heven : Even (s8Union 𝒲).card := by
    rw [hcard, ← Finset.sum_filter_add_sum_filter_not 𝒲 (fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e)]
    have o1 : Odd (∑ e ∈ 𝒲.filter (fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e), e.card) :=
      (odd_sum_of_odd _ _ fun e he ↦
        h.oddU e (hW (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2).mpr
        (hcomp 𝒲 hW h2 hX).1
    have hset : 𝒲.filter (fun e ↦ ¬ S.posA 𝓔 R < S.posA 𝓔 e) =
        insert R (𝓔.filter fun e ↦ S.posA 𝓔 e < S.posA 𝓔 R) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
      constructor
      · rintro ⟨he, hle⟩
        rcases Nat.lt_or_eq_of_le hle with h' | h'
        · exact Or.inr ⟨hW he, h'⟩
        · exact Or.inl ((hord e (hW he) R h.mem).2.2.1 h')
      · rintro (rfl | ⟨he, hlt⟩)
        · exact ⟨hRW, le_rfl⟩
        · exact ⟨(hsub e he).mp (hbefore e he hlt.le), hlt.le⟩
    rw [hset, Finset.sum_insert (by simp)]
    exact o1.add_odd (h.evenR.add_odd (odd_sum_before hPos hJoin h))
  have hmax := h.max _ (hC.part.block _ hX) heven hbefore
  obtain ⟨p, q, hpq⟩ := hC.part.block _ hX
  have ht := (hC.compound _ hX ⟨𝒲, hW, h2, rfl⟩).1
  rw [hBlock ι S _ lam _ p q (hasMult_multBits S lam) hpq] at ht
  exact Nat.not_odd_iff_even.mpr ((heven.mul_right _).add hmax) ht

/-- **Lemma 8.8** (`lem:blk:through`). -/
theorem s8ThroughStatement (hEncode : EncodeStatement) (hFourA : FourAStatement)
    (hBlock : BlockSumStatement) (hPos : S8PosStatement) (hJoin : S8JoinStatement)
    (hSum : S8SumStatement) (hCoarse : S8CoarsePosStatement) (hQuot : S8QuotBStatement) :
    S8ThroughStatement := by
  intro ι _ S lam 𝓔 R h x y hx hy
  have h2 := two_le_len h
  have hlen := len_even h
  have h3 : 3 * x ≠ 0 := by clear * - hx; revert x; decide
  have hmod : S.len % 2 = 0 % 2 := Nat.even_iff.mp hlen
  -- `y = μ x`
  have hone : ∀ μ : ℤˣ, y = sg μ * x → S.Extends x x y y := by
    intro μ hyx
    have hpm := hFourA ι S (S.multBits μ) false false false false h2 (by decide)
      (iff_of_false (by decide) (not_tOdd_labels hBlock h μ))
    have hE := hEncode ι S (S.multBits μ) (3 * x) μ false false false false h2
      h3 (hasMult_multBits S μ) hpm
    rw [hh_even_false hlen, hh_zero_false] at hE
    have e1 : 3 * x * 2 = x := by clear * -; revert x; decide
    have e2 : sg μ * (3 * x) * 2 = y := by rw [mul_assoc, e1, hyx]
    rwa [e1, e2] at hE
  -- `y = 2 λ x` and `y = -2 λ x`
  have htwo : ∀ (c : Bool) (d : ZMod 5), d ≠ 0 → d * hh 0 c = x →
      sg lam * (d * hh 0 (!c)) = y → S.Extends x x y y := by
    intro c d hd e1 e2
    have hE := hEncode ι S (S.multBits lam) d lam c c (!c) (!c) h2 hd (hasMult_multBits S lam)
      (hasPM hBlock hPos hJoin hSum hCoarse hQuot h c)
    rw [hh_congr hmod c,
      hh_congr hmod (!c), mul_assoc, e1, e2] at hE
    exact hE
  have hcases : ∀ x z : ZMod 5, x ≠ 0 → z ≠ 0 → z = x ∨ z = -x ∨ z = 2 * x ∨ z = -(2 * x) := by
    decide
  rcases hcases x (sg lam * y) hx (sg_mul_ne_zero hy) with hz | hz | hz | hz
  · exact hone lam (by rw [← hz, sg_mul_sg_mul])
  · exact hone (-lam) (by rw [sg_neg, neg_mul, ← mul_neg, ← hz, sg_mul_sg_mul])
  · refine htwo false (3 * x) h3 ?_ ?_
    · rw [hh_zero_false]; clear * -; revert x; decide
    · rw [Bool.not_false, hh_zero_true,
        show 3 * x * 4 = 2 * x by clear * -; revert x; decide, ← hz, sg_mul_sg_mul]
  · refine htwo true (-x) (neg_ne_zero.mpr hx) ?_ ?_
    · rw [hh_zero_true]; clear * -; revert x; decide
    · rw [Bool.not_true, hh_zero_false,
        show -x * 2 = -(2 * x) by ring, ← hz, sg_mul_sg_mul]

end S8Thr
end SignedPermutationSnarks
end GraphPuzzles
