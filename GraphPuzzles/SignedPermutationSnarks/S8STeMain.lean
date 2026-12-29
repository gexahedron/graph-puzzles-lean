module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import Mathlib.Algebra.BigOperators.Ring.Nat

@[expose] public section

/-!
# The test at `F` and the configuration at `F`

The last step of Case 2 of the proof of Proposition 8.1: from the data `Strip.IsSecond` and the
absence of a flow, Lemma 8.4 gives a regular partition, and the part that contains `Z` is the
part `K` of a configuration at `F`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8STe

variable {ι : Type} [DecidableEq ι] {S U : Strip ι} {𝓔 𝓛 𝒲 : Finset (Finset ι)}
  {E F Z : Finset ι}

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

/-- Two parts with a common non-empty subset are equal. -/
theorem part_unique (hL : S.IsPartition 𝓛) {L L' e : Finset ι} (h1 : L ∈ 𝓛) (h2 : L' ∈ 𝓛)
    (hne : e.Nonempty) (he : e ⊆ L) (he' : e ⊆ L') : L = L' := by
  by_contra h
  obtain ⟨a, ha⟩ := hne
  exact Finset.disjoint_left.mp (hL.disj L h1 L' h2 h) (he ha) (he' ha)

/-- A set of entries whose positions form an interval contains `E`, if it contains an entry before
`E` and an entry not before `E`. -/
theorem mem_of_between (hPos : S8PosStatement) (hE : S.IsPartition 𝓔) (hW : 𝒲 ⊆ 𝓔)
    (hEm : E ∈ 𝓔) {j₀ : ℕ} (hj : 𝒲.image (S.posA 𝓔) = Finset.Ico j₀ (j₀ + 𝒲.card))
    {e e' : Finset ι} (he : e ∈ 𝒲) (he' : e' ∈ 𝒲) (h1 : S.posA 𝓔 e < S.posA 𝓔 E)
    (h2 : S.posA 𝓔 E ≤ S.posA 𝓔 e') : E ∈ 𝒲 := by
  have a1 := hj ▸ Finset.mem_image_of_mem (S.posA 𝓔) he
  have a2 := hj ▸ Finset.mem_image_of_mem (S.posA 𝓔) he'
  rw [Finset.mem_Ico] at a1 a2
  have b1 : S.posA 𝓔 E ∈ 𝒲.image (S.posA 𝓔) := by rw [hj, Finset.mem_Ico]; omega
  obtain ⟨f, hf, hfE⟩ := Finset.mem_image.mp b1
  have : f = E := ((hPos ι S 𝓔 hE).2.1 f (hW hf) E hEm).2.2.1 hfE
  exact this ▸ hf

/-- A compound part with an even number of entries contains `Z` or `E`. -/
theorem even_mem (hPos : S8PosStatement) (hJoin : S8JoinStatement) (hSum : S8SumStatement)
    (h : U.IsSecond E F Z 𝓔) (hW : 𝒲 ⊆ 𝓔) (hB : (U.erase F).IsBlock (s8Union 𝒲))
    (hev : Even 𝒲.card) (ht : Strip.tOdd ((U.erase F).multBits 1) (s8Union 𝒲)) :
    Z ∈ 𝒲 ∨ E ∈ 𝒲 := by
  obtain ⟨-, -, -, hI⟩ := hJoin ι (U.erase F) 𝓔 𝒲 ((U.erase F).multBits 1) h.part hW
  obtain ⟨j₀, k₀, hj, hk⟩ := hI hB
  have hs := (hSum ι (U.erase F) 𝓔 𝒲 ((U.erase F).multBits 1)
    (fun e ↦ decide ((U.erase F).posA 𝓔 e < (U.erase F).posA 𝓔 E ∧ e ≠ Z)) j₀ k₀
    h.part hW (fun e he ↦ by
      rw [h.bits e he]
      by_cases hd : (U.erase F).posA 𝓔 e < (U.erase F).posA 𝓔 E ∧ e ≠ Z <;> simp [hd])
    hj hk).mp ht
  simp only [decide_eq_true_eq] at hs
  by_contra hno
  push Not at hno
  have hδ := (Nat.odd_add'.mp hs).mpr (hev.mul_right _)
  obtain ⟨e, he⟩ := Finset.card_pos.mp hδ.pos
  rw [Finset.mem_filter] at he
  rw [Finset.filter_true_of_mem] at hδ
  · exact Nat.not_odd_iff_even.mpr hev hδ
  · intro e' he'
    refine ⟨?_, fun hc ↦ hno.1 (hc ▸ he')⟩
    by_contra hge
    exact hno.2 (mem_of_between hPos h.part hW h.memE hj he.1 he' he.2.1 (not_lt.mp hge))

/-- Not all parts have an odd number of entries: look at the first entry of the first row. -/
theorem exists_even (hPos : S8PosStatement) (hCoarse : S8CoarsePosStatement)
    (h : U.IsSecond E F Z 𝓔)
    (hreg : (U.erase F).IsRegular ((U.erase F).multBits 1) 𝓛)
    (hparts : ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L)
    (hcomp : ∀ L ∈ 𝓛, S8Compound 𝓔 L → Odd ((U.erase F).posA 𝓛 L)) :
    ∃ L ∈ 𝓛, Even (s8Mult 𝓔 L) := by
  by_contra hno
  push Not at hno
  have hodd : ∀ L ∈ 𝓛, Odd (s8Mult 𝓔 L) := hno
  have h0 : 0 ∈ 𝓔.image ((U.erase F).posA 𝓔) := by
    rw [(hPos ι _ 𝓔 h.part).1.1, Finset.mem_range]; exact h.oddN.pos
  obtain ⟨e, he, he0⟩ := Finset.mem_image.mp h0
  obtain ⟨L, hL, heL⟩ := (hCoarse ι _ 𝓔 𝓛 h.part hreg.part hparts).2.1 e he
  have pA := parity_posA hPos hCoarse h.part hreg.part hparts hodd hL he heL
    (fun e' _ _ ↦ by rw [he0]; exact Nat.zero_le _)
  have hLE : L ∈ 𝓔 := by
    refine (hparts L hL).resolve_right fun hc ↦ ?_
    have := pA.mpr (hcomp L hL hc)
    rw [he0] at this
    exact absurd this (by decide)
  have hne := (h.part.block e he).nonempty
  obtain rfl : e = L := part_unique h.part he hLE hne subset_rfl heL
  have pB := parity_posB hPos hCoarse h.part hreg.part hparts hodd hL he heL
    (fun e' he' hs ↦ by
      rw [part_unique h.part he' he (h.part.block e' he').nonempty subset_rfl hs])
  have b1 := h.bits e he
  have b2 := hreg.bits e hL
  have hZ := h.posZ
  have hlt := h.lt
  have hd : (U.erase F).posA 𝓔 e < (U.erase F).posA 𝓔 E ∧ e ≠ Z := by
    refine ⟨by omega, ?_⟩
    rintro rfl
    rw [he0] at hZ
    exact absurd hZ (by decide)
  simp only [hd, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at b1
  rw [b1] at b2
  simp only [Nat.odd_iff] at pA pB b2
  omega

/-- There is a part with an even number of entries that contains `Z` and not `E`. -/
theorem exists_K (hPos : S8PosStatement) (hJoin : S8JoinStatement) (hSum : S8SumStatement)
    (hCoarse : S8CoarsePosStatement) (h : U.IsSecond E F Z 𝓔)
    (hreg : (U.erase F).IsRegular ((U.erase F).multBits 1) 𝓛)
    (hparts : ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L)
    (hcomp : ∀ L ∈ 𝓛, S8Compound 𝓔 L → Strip.tOdd ((U.erase F).multBits 1) L ∧
      Odd ((U.erase F).posA 𝓛 L)) :
    ∃ 𝒲 ⊆ 𝓔, s8Union 𝒲 ∈ 𝓛 ∧ S8Compound 𝓔 (s8Union 𝒲) ∧ Even 𝒲.card ∧ Z ∈ 𝒲 ∧ E ∉ 𝒲 := by
  obtain ⟨hm, hex, -, hcard⟩ := hCoarse ι _ 𝓔 𝓛 h.part hreg.part hparts
  obtain ⟨LZ, hLZ, hZ⟩ := hex Z h.memZ
  obtain ⟨LE, hLE, hE⟩ := hex E h.memE
  have key : ∀ L ∈ 𝓛, Even (s8Mult 𝓔 L) → ∃ 𝒲 ⊆ 𝓔, L = s8Union 𝒲 ∧ S8Compound 𝓔 L ∧
      Even 𝒲.card ∧ (Z ∈ 𝒲 ∨ E ∈ 𝒲) := by
    intro L hL hev
    rcases hparts L hL with hLE' | hc
    · rw [(hm L hL).1 hLE'] at hev
      exact absurd hev (by decide)
    · obtain ⟨𝒲, hW, h2, rfl⟩ := hc
      rw [mult_union hJoin h.part hW] at hev
      exact ⟨𝒲, hW, rfl, ⟨𝒲, hW, h2, rfl⟩, hev, even_mem hPos hJoin hSum h hW
        (hreg.part.block _ hL) hev (hcomp _ hL ⟨𝒲, hW, h2, rfl⟩).1⟩
  have hsub : ∀ {𝒲 : Finset (Finset ι)} {e}, e ∈ 𝒲 → e ⊆ s8Union 𝒲 :=
    fun he ↦ Finset.subset_biUnion_of_mem id he
  have hZn := (h.part.block Z h.memZ).nonempty
  have hEn := (h.part.block E h.memE).nonempty
  have hEv : (𝓛.filter fun L ↦ ¬ Odd (s8Mult 𝓔 L)) ⊆ {LZ, LE} := by
    intro L hL
    rw [Finset.mem_filter, Nat.not_odd_iff_even] at hL
    obtain ⟨𝒲, -, rfl, -, -, hor⟩ := key L hL.1 hL.2
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hor.imp (fun hz ↦ part_unique hreg.part hL.1 hLZ hZn (hsub hz) hZ)
      (fun hz ↦ part_unique hreg.part hL.1 hLE hEn (hsub hz) hE)
  have hpos : 0 < (𝓛.filter fun L ↦ ¬ Odd (s8Mult 𝓔 L)).card := by
    obtain ⟨L, hL, hev⟩ := exists_even hPos hCoarse h hreg hparts fun L hL hc ↦ (hcomp L hL hc).2
    exact Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, Nat.not_odd_iff_even.mpr hev⟩⟩
  have h2 := h.oddN
  rw [hcard, Finset.odd_sum_iff_odd_card_odd] at h2
  have h3 := Finset.card_filter_add_card_filter_not (s := 𝓛) (fun L ↦ Odd (s8Mult 𝓔 L))
  have h4 := hreg.odd
  have h5 : 2 ≤ (𝓛.filter fun L ↦ ¬ Odd (s8Mult 𝓔 L)).card := by
    rw [Nat.odd_iff] at h2 h4
    omega
  have hle : ({LZ, LE} : Finset (Finset ι)).card ≤ 2 := Finset.card_le_two
  have heq := Finset.eq_of_subset_of_card_le hEv (hle.trans h5)
  have hneq : LZ ≠ LE := by
    rintro rfl
    rw [heq] at h5
    simp at h5
  have hZev : Even (s8Mult 𝓔 LZ) := by
    have : LZ ∈ 𝓛.filter fun L ↦ ¬ Odd (s8Mult 𝓔 L) := by rw [heq]; simp
    exact Nat.not_odd_iff_even.mp (Finset.mem_filter.mp this).2
  obtain ⟨𝒲, hW, rfl, hc, hev, -⟩ := key LZ hLZ hZev
  refine ⟨𝒲, hW, hLZ, hc, hev, ?_, fun hEW ↦ ?_⟩
  · exact ((hJoin ι _ 𝓔 𝒲 (fun _ ↦ false) h.part hW).1 Z h.memZ).mp hZ
  · exact hneq (part_unique hreg.part hLZ hLE hEn (hsub hEW) hE)

/-- The test at `F` and the configuration at `F` (paper, end of the proof of Proposition 8.1). -/
theorem s8SecondTestStatement (hPos : S8PosStatement) (hJoin : S8JoinStatement)
    (hSum : S8SumStatement) (hCoarse : S8CoarsePosStatement) (hConst : S8ConstCStatement)
    (hAdapted : S8AdaptedStatement) (hTest : S8TestStatement) : S8SecondTestStatement := by
  intro ι _ U E F Z 𝓔 hn _ hF hdisj h hno
  have hZE : Z ≠ E := fun hc ↦ absurd h.lt (by rw [hc]; exact lt_irrefl _)
  have h2 : 2 ≤ 𝓔.card := by
    have := Finset.card_le_card (Finset.insert_subset h.memZ (Finset.singleton_subset_iff.mpr h.memE))
    rwa [Finset.card_pair hZE] at this
  obtain ⟨𝓛, hreg, hL⟩ := hTest ι U F 𝓔 hn hF h.adapted h.part h2 (fun e he _ ↦ by
    rcases h.good e he with ⟨hc, ho⟩ | ht
    · exact (hConst ι (U.erase F) 1 e (h.part.block e he) hc).1 ho
    · exact Or.inl ht) hno
  have hparts : ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L := fun L hLm ↦ (hL L hLm).imp_right (·.1)
  have hcomp : ∀ L ∈ 𝓛, S8Compound 𝓔 L → Strip.tOdd ((U.erase F).multBits 1) L ∧
      Odd ((U.erase F).posA 𝓛 L) ∧ Odd ((U.erase F).posB 𝓛 L) := fun L hLm hc ↦
    ((hL L hLm).resolve_left
      (((hCoarse ι _ 𝓔 𝓛 h.part hreg.part hparts).1 L hLm).2 hc).2).2
  obtain ⟨𝒲, hW, hKm, hKc, hKev, hZW, hEW⟩ := exists_K hPos hJoin hSum hCoarse h hreg hparts
    fun L hLm hc ↦ ⟨(hcomp L hLm hc).1, (hcomp L hLm hc).2.1⟩
  have hordE := (hPos ι _ 𝓔 h.part).2.1
  have hordL := (hPos ι _ 𝓛 hreg.part).2.1
  have hsub : ∀ {𝒲 : Finset (Finset ι)} {e}, e ∈ 𝒲 → e ⊆ s8Union 𝒲 :=
    fun he ↦ Finset.subset_biUnion_of_mem id he
  -- the entries of `K` precede `E`
  have hbefore : ∀ e ∈ 𝒲, (U.erase F).posA 𝓔 e < (U.erase F).posA 𝓔 E := by
    obtain ⟨j₀, k₀, hj, -⟩ :=
      (hJoin ι _ 𝓔 𝒲 (fun _ ↦ false) h.part hW).2.2.2 (hreg.part.block _ hKm)
    intro e he
    by_contra hge
    exact hEW (mem_of_between hPos h.part hW h.memE hj hZW he h.lt (not_lt.mp hge))
  refine ⟨𝓛, s8Union 𝒲, hF, h.adapted, hreg, hKm, Or.inr hdisj, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro L hLm
    rcases hparts L hLm with he | hc
    · exact h.good L he
    · exact Or.inr (hcomp L hLm hc).1
  · -- `|K|` is odd
    rw [(hJoin ι _ 𝓔 𝒲 (fun _ ↦ false) h.part hW).2.1, ← Finset.add_sum_erase _ _ hZW,
      Nat.odd_add']
    refine iff_of_true ?_ h.evenZ
    rw [odd_sum_of_odd _ _ fun e he ↦ (h.before e (hW (Finset.mem_of_mem_erase he))
      (hbefore e (Finset.mem_of_mem_erase he)) (Finset.ne_of_mem_erase he)).2,
      Finset.card_erase_of_mem hZW]
    exact Nat.Even.sub_odd (Finset.card_pos.mpr ⟨Z, hZW⟩) hKev odd_one
  · -- `K` is not constant
    rintro ⟨τ, hτ⟩
    have hz := h.Z1
    have hτZ : ∀ i ∈ Z, U.ρ i = τ := fun i hi ↦ hτ i (hsub hZW hi)
    rcases unit_cases τ with rfl | rfl
    · rw [Finset.filter_true_of_mem hτZ] at hz
      exact Nat.not_odd_iff_even.mpr h.evenZ hz
    · rw [Finset.filter_false_of_mem fun i hi ↦ by rw [hτZ i hi]; decide] at hz
      simp at hz
  · exact (hcomp _ hKm hKc).2
  · -- the parts before `K`
    intro L hLm hlt
    have hlab := (hordL L hLm _ hKm).1.mp hlt
    have hlZ : ∀ e ∈ 𝓔, e ⊆ L → (U.erase F).posA 𝓔 e < (U.erase F).posA 𝓔 Z := fun e he hs ↦
      (hordE e he Z h.memZ).1.mpr fun a ha b hb ↦ hlab a (hs ha) b (hsub hZW hb)
    have hbef : ∀ e ∈ 𝓔, e ⊆ L → (U.erase F).posA 𝓔 e < (U.erase F).posA 𝓔 E ∧ e ≠ Z :=
      fun e he hs ↦ ⟨(hlZ e he hs).trans h.lt, fun hc ↦ absurd (hlZ e he hs) (by simp [hc])⟩
    rcases hparts L hLm with he | hc
    · exact h.before L he (hbef L he subset_rfl).1 (hbef L he subset_rfl).2
    · have ht := (hcomp L hLm hc).1
      obtain ⟨𝒱, hV, -, rfl⟩ := hc
      have hV' : ∀ e ∈ 𝒱, (U.erase F).posA 𝓔 e < (U.erase F).posA 𝓔 E ∧ e ≠ Z :=
        fun e he ↦ hbef e (hV he) (hsub he)
      refine ⟨h.runs 𝒱 hV hV' (hreg.part.block _ hLm), ?_⟩
      rw [(hJoin ι _ 𝓔 𝒱 (fun _ ↦ false) h.part hV).2.1,
        odd_sum_of_odd _ _ fun e he ↦ (h.before e (hV he) (hV' e he).1 (hV' e he).2).2]
      by_contra hodd
      rcases even_mem hPos hJoin hSum h hV (hreg.part.block _ hLm)
        (Nat.not_odd_iff_even.mp hodd) ht with hz | hz
      · exact (hV' Z hz).2 rfl
      · exact lt_irrefl _ (hV' E hz).1
  · -- `E` is properly contained in the union of `F` and the labels after `K`
    obtain ⟨-, -, -, -, -, -, hlabels, -, -, hrk, -⟩ := (hAdapted ι U F hn hF).2 h.adapted
    have hmem : ∀ i ∈ (U.erase F).labels, i ∈ (U.erase F).α := fun i hi ↦ by
      simpa using hi
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨a, ha⟩ := h.adapted.1.1
      exact ⟨a, Finset.mem_union_left _ ha, Finset.disjoint_left.mp hdisj ha⟩
    · intro i hi
      have hiS := (h.part.block E h.memE).subset hi
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, fun a ha ↦ ?_⟩)
      · rw [hlabels] at hiS
        exact (Finset.mem_sdiff.mp hiS).1
      · obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp ha
        have h1 := (hordE e (hW he) E h.memE).1.mp (hbefore e he) a hae i hi
        have haS := (h.part.block e (hW he)).subset hae
        rw [(hrk i (hmem i hiS)).1, (hrk a (hmem a haS)).1]
        omega

end S8STe
end SignedPermutationSnarks
end GraphPuzzles
