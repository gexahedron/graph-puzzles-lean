module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: the bits of a configuration (Lemma 8.7)

For a configuration `(R, T, 𝓛, K)` the strip `S = T^K | (V \ K)` with the entries
`insert R (𝓛.erase K)` carries the data `Strip.IsRotated`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Bit

variable {ι : Type} [DecidableEq ι]

/-! ## Parities -/

/-- A sum of odd numbers has the parity of the number of summands. -/
theorem odd_sum_iff {κ : Type} (s : Finset κ) (f : κ → ℕ) (h : ∀ a ∈ s, Odd (f a)) :
    Odd (∑ a ∈ s, f a) ↔ Odd s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    simp only [Nat.odd_iff] at *
    omega

omit [DecidableEq ι] in
/-- Changing all bits of a set of odd size changes the value of `t` on this set. -/
theorem tOdd_flip {t t' : ι → Bool} {J : Finset ι} (h : ∀ i ∈ J, t' i = !(t i))
    (hJ : Odd J.card) : Strip.tOdd t' J ↔ ¬ Strip.tOdd t J := by
  have h1 : (J.filter fun i ↦ t' i = true) = J.filter fun i ↦ ¬ t i = true :=
    Finset.filter_congr fun i hi ↦ by rw [h i hi]; simp
  have h2 := Finset.card_filter_add_card_filter_not (s := J) (fun i ↦ t i = true)
  unfold Strip.tOdd
  rw [h1]
  simp only [Nat.odd_iff] at *
  omega

theorem s8Lam_eq_neg_one_iff (q : ℕ) : s8Lam q = -1 ↔ Even q := by
  unfold s8Lam
  rcases Nat.even_or_odd q with h | h
  · simp [h.add_one.neg_one_pow, h]
  · simp only [h.add_one.neg_one_pow, Nat.not_even_iff_odd.mpr h, iff_false]
    decide

theorem hasMult_multBits (S : Strip ι) (lam : ℤˣ) : S.HasMult (S.multBits lam) lam := by
  intro i _
  simp only [Strip.multBits, decide_eq_true_eq]

/-! ## Partitions and blocks -/

/-- The number of parts before `K` is the position of `K`. -/
theorem card_before (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)}
    (h : S.IsPartition 𝓛) {K : Finset ι} (hK : K ∈ 𝓛) :
    (𝓛.filter fun L ↦ S.posA 𝓛 L < S.posA 𝓛 K).card = S.posA 𝓛 K := by
  obtain ⟨⟨h1, -⟩, h2, -⟩ := hPos ι S 𝓛 h
  have hlt : S.posA 𝓛 K < 𝓛.card :=
    Finset.mem_range.mp (h1 ▸ Finset.mem_image_of_mem (S.posA 𝓛) hK)
  have him : (𝓛.filter fun L ↦ S.posA 𝓛 L < S.posA 𝓛 K).image (S.posA 𝓛) =
      Finset.range (S.posA 𝓛 K) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨L, ⟨-, hL⟩, rfl⟩
      exact hL
    · intro hj
      have hj' : j ∈ 𝓛.image (S.posA 𝓛) := by
        rw [h1]
        exact Finset.mem_range.mpr (hj.trans hlt)
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hj'
      exact ⟨L, ⟨hL, hj⟩, rfl⟩
  have hinj : Set.InjOn (S.posA 𝓛) (𝓛.filter fun L ↦ S.posA 𝓛 L < S.posA 𝓛 K) := by
    intro L hL L' hL' hEq
    exact (h2 L (Finset.mem_filter.mp hL).1 L' (Finset.mem_filter.mp hL').1).2.2.1 hEq
  rw [← Finset.card_image_of_injOn hinj, him, Finset.card_range]

/-- A part before the block `K` in the first row, by ranks. -/
theorem before_A (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)}
    (h : S.IsPartition 𝓛) {K L : Finset ι} {p q : ℕ} (hK : K ∈ 𝓛) (hB : S.IsBlockAt K p q)
    (hL : L ∈ 𝓛) (hne : L ≠ K) {i : ι} (hi : i ∈ L) :
    S.rkA i < p ↔ S.posA 𝓛 L < S.posA 𝓛 K := by
  obtain ⟨-, h2, -⟩ := hPos ι S 𝓛 h
  obtain ⟨b, hb, hbp⟩ := hB.exists_rkA (j := 0) hB.card_pos
  constructor
  · intro hlt
    by_contra hcon
    have h3 : S.posA 𝓛 K < S.posA 𝓛 L :=
      lt_of_le_of_ne (not_lt.mp hcon) fun hEq ↦ hne ((h2 K hK L hL).2.2.1 hEq).symm
    have := (h2 K hK L hL).1.mp h3 b hb i hi
    omega
  · intro hlt
    have := (h2 L hL K hK).1.mp hlt i hi b hb
    omega

/-- The same for the second row. -/
theorem before_B (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)}
    (h : S.IsPartition 𝓛) {K L : Finset ι} {p q : ℕ} (hK : K ∈ 𝓛) (hB : S.IsBlockAt K p q)
    (hL : L ∈ 𝓛) (hne : L ≠ K) {i : ι} (hi : i ∈ L) :
    S.rkB i < q ↔ S.posB 𝓛 L < S.posB 𝓛 K := by
  obtain ⟨-, h2, -⟩ := hPos ι S 𝓛 h
  obtain ⟨b, hb, hbp⟩ := hB.exists_rkB (j := 0) hB.card_pos
  constructor
  · intro hlt
    by_contra hcon
    have h3 : S.posB 𝓛 K < S.posB 𝓛 L :=
      lt_of_le_of_ne (not_lt.mp hcon) fun hEq ↦ hne ((h2 K hK L hL).2.2.2 hEq).symm
    have := (h2 K hK L hL).2.1.mp h3 b hb i hi
    omega
  · intro hlt
    have := (h2 L hL K hK).2.1.mp hlt i hi b hb
    omega

/-- A block of `T - K`, where `K` occupies the first places of both rows, is a block of `T`. -/
theorem isBlock_of_erase_front {T : Strip ι} {K X : Finset ι} (hK : T.IsBlockAt K 0 0)
    (hX : (T.erase K).IsBlock X) : T.IsBlock X := by
  obtain ⟨a, b, h⟩ := hX
  have hm : ∀ i ∈ X, i ∈ T.α ∧ i ∉ K := fun i hi ↦ (Strip.mem_erase_α _).mp (h.mem_α hi)
  refine ⟨K.card + a, K.card + b, Strip.isBlockAt_of_bounds h.nonempty
    (fun i hi ↦ (Strip.mem_labels _).mpr (hm i hi).1) (fun i hi ↦ ?_) fun i hi ↦ ?_⟩
  · have h1 := (hK.rkA_of_notMem (hm i hi).1 (hm i hi).2).resolve_left (Nat.not_lt_zero _)
    have h2 := hK.rkA_erase_of_le (hm i hi).1 h1
    have h3 := h.le_rkA hi
    have h4 := h.rkA_lt hi
    omega
  · have h1 := (hK.rkB_of_notMem (hm i hi).1 (hm i hi).2).resolve_left (Nat.not_lt_zero _)
    have h2 := hK.rkB_erase_of_le (hm i hi).1 h1
    have h3 := h.le_rkB hi
    have h4 := h.rkB_lt hi
    omega

/-- A set of odd size that is not constant has at least three elements. -/
theorem three_le_card {T : Strip ι} {K : Finset ι} (h : Odd K.card) (hc : ¬ T.ConstOn K) :
    3 ≤ K.card := by
  by_contra hlt
  have h1 : K.card = 1 := by
    rw [Nat.odd_iff] at h
    omega
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
  exact hc ⟨T.ρ a, fun i hi ↦ by rw [Finset.mem_singleton.mp hi]⟩

omit [DecidableEq ι] in
/-- If both ratio classes of `X` have even size, so has the set of labels of ratio `≠ lam`. -/
theorem even_filter_ne {ρ : ι → ℤˣ} {X : Finset ι} (h1 : Even (X.filter fun i ↦ ρ i = 1).card)
    (h2 : Even (X.filter fun i ↦ ρ i = -1).card) (lam : ℤˣ) :
    Even (X.filter fun i ↦ ρ i ≠ lam).card := by
  rcases unit_cases lam with rfl | rfl
  · simpa only [unit_ne_one_iff] using h2
  · simpa only [ne_eq, unit_ne_neg_one_iff] using h1

/-! ## The size of the part before `R` -/

/-- The number of labels before the part `R` in the first row of `S`. -/
theorem card_labels_before (hPos : S8PosStatement) {S : Strip ι} {𝓔 : Finset (Finset ι)}
    (h : S.IsPartition 𝓔) {R : Finset ι} (hR : R ∈ 𝓔) :
    (S.labels.filter fun i ↦ ∀ a ∈ R, S.rkA i < S.rkA a).card + R.card +
      ∑ e ∈ 𝓔.filter (fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e), e.card = S.len := by
  obtain ⟨-, h2, h3, h4⟩ := hPos ι S 𝓔 h
  obtain ⟨p, q, hB⟩ := h.block R hR
  have hp := (h3 R hR p q hB).1
  have hcard : (S.labels.filter fun i ↦ ∀ a ∈ R, S.rkA i < S.rkA a).card = p - 0 := by
    refine Strip.card_eq_of_mem_iff_A (T := S) (by have := hB.leA; omega) fun i ↦ ?_
    rw [Finset.mem_filter, Strip.mem_labels]
    refine and_congr_right fun _ ↦ ⟨fun hi ↦ ⟨Nat.zero_le _, ?_⟩, fun hi a ha ↦ ?_⟩
    · obtain ⟨b, hb, hbp⟩ := hB.exists_rkA (j := 0) hB.card_pos
      have := hi b hb
      omega
    · have := hB.le_rkA ha
      omega
  have hsplit := Finset.sum_filter_add_sum_filter_not 𝓔 (fun e ↦ S.posA 𝓔 e < S.posA 𝓔 R)
    Finset.card
  have hrest : (𝓔.filter fun e ↦ ¬ S.posA 𝓔 e < S.posA 𝓔 R) =
      insert R (𝓔.filter fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
    constructor
    · rintro ⟨he, hle⟩
      rcases hle.lt_or_eq with hlt | hEq
      · exact Or.inr ⟨he, hlt⟩
      · exact Or.inl ((h2 R hR e he).2.2.1 hEq).symm
    · rintro (rfl | ⟨he, hlt⟩)
      · exact ⟨hR, le_rfl⟩
      · exact ⟨he, hlt.le⟩
  rw [hrest, Finset.sum_insert (by simp)] at hsplit
  omega

/-! ## Lemma 8.7 -/

/-- **Lemma 8.7** (`lem:blk:bits`). -/
theorem s8BitsStatement (hSame : S7SameStatement) (hMax : S8MaxStatement)
    (hAda : S8AdaptedStatement) (hCut : S8CutStatement) (hCP : S8CutPartStatement)
    (hPos : S8PosStatement) (hCC : S8ConstCStatement) (hBS : BlockSumStatement) :
    S8BitsStatement := by
  intro ι _ T E R K 𝓛 p q hodd hE hc hB
  obtain ⟨hRe, -, -, -, hPodd, -, hPlab, hR1, hRm, -, -, -⟩ :=
    (hAda ι T R hodd hc.dodd).2 hc.adapted
  have hpart := hc.regular.part
  obtain ⟨hKodd, hKnc, hKA, hKB⟩ := hc.K3
  have hK3 := three_le_card hKodd hKnc
  -- (a): `U_α` has an odd number of labels
  have hpsum := ((hPos ι _ 𝓛 hpart).2.2.1 K hc.mem p q hB).1
  have hp : Odd p := by
    rw [hpsum, odd_sum_iff _ _ fun L hL ↦
      (hc.K4 L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2).2,
      card_before hPos hpart hc.mem]
    exact hKA
  have hKlt : K.card < (T.erase R).len := by
    have h1 := hB.leA
    have h2 := hp.pos
    omega
  obtain ⟨hsd, hKfront, -, hρP, hρR, hcount, htog⟩ :=
    hCut ι T R K p q hodd hc.dodd hc.adapted hB hKlt
  obtain ⟨hSpart, hRn, hScard, hRA, hRB, hL⟩ :=
    hCP ι T R K p q 𝓛 hodd hc.dodd hc.adapted hB hpart hc.regular.odd hc.mem hKA hKB
  obtain ⟨-, -, hlen, hlab, -⟩ := hSame ι T _ hsd
  obtain ⟨hEU, hEmax⟩ := (hMax ι T E hE).1 _ hsd, (hMax ι _ E ((hMax ι T E hE).1 _ hsd)).2
  clear hEU
  have hSlen := hKfront.len_erase
  have hSlab := (T.cutOff R p q).labels_erase K
  have hSρ : ((T.cutOff R p q).erase K).ρ = (T.cutOff R p q).ρ := Strip.erase_ρ _ K
  have hblk : ∀ X, ((T.cutOff R p q).erase K).IsBlock X → (T.cutOff R p q).IsBlock X :=
    fun X hX ↦ isBlock_of_erase_front hKfront hX
  have hKP : ∀ i ∈ K, i ∈ T.labels ∧ i ∉ R := fun i hi ↦ by
    have := hB.subset hi
    rwa [hPlab, Finset.mem_sdiff] at this
  have hle := hKfront.card_le
  generalize hSdef : (T.cutOff R p q).erase K = S at *
  generalize h𝓔def : insert R (𝓛.erase K) = 𝓔 at *
  have hR𝓔 : R ∈ 𝓔 := h𝓔def ▸ Finset.mem_insert_self _ _
  have h𝓔 : ∀ e ∈ 𝓔, e = R ∨ (e ∈ 𝓛 ∧ e ≠ K) := fun e he ↦ by
    rw [← h𝓔def, Finset.mem_insert, Finset.mem_erase] at he
    exact he.imp_right And.symm
  have h𝓛 : ∀ L ∈ 𝓛, L ≠ K → L ∈ 𝓔 := fun L h1 h2 ↦ by
    rw [← h𝓔def]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, h1⟩)
  have hSeven : Even S.len := by
    rw [hSlen, hlen]
    rw [hlen] at hle
    exact Nat.Odd.sub_odd hodd hKodd
  -- the entries after `R`
  have hafter : (𝓔.filter fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e) =
      𝓛.filter fun L ↦ (T.erase R).posA 𝓛 L < (T.erase R).posA 𝓛 K := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hlt⟩
      rcases h𝓔 e he with rfl | ⟨h1, h2⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨h1, (hL e h1 h2).2.2.1.mp hlt⟩
    · rintro ⟨h1, hlt⟩
      have h2 : e ≠ K := by
        rintro rfl
        exact lt_irrefl _ hlt
      exact ⟨h𝓛 e h1 h2, (hL e h1 h2).2.2.1.mpr hlt⟩
  -- `E` is contained in `V_α ∪ R`
  have hEX : ∀ X : Finset ι, (∀ e ∈ 𝓔, S.posA 𝓔 e ≤ S.posA 𝓔 R → e ⊆ X) → E ⊂ X := by
    intro X hX
    refine lt_of_lt_of_le hc.K5 (Finset.union_subset (hX R hR𝓔 le_rfl) fun i hi ↦ ?_)
    obtain ⟨hiT, hiK⟩ := Finset.mem_filter.mp hi
    by_cases hiR : i ∈ R
    · exact hX R hR𝓔 le_rfl hiR
    have hiP : i ∈ s8Union 𝓛 := by
      rw [hpart.cover, hPlab]
      exact Finset.mem_sdiff.mpr ⟨hiT, hiR⟩
    obtain ⟨L, hL𝓛, hiL⟩ := Finset.mem_biUnion.mp hiP
    have hiL : i ∈ L := hiL
    have hLK : L ≠ K := by
      rintro rfl
      exact lt_irrefl _ (hiK i hiL)
    refine hX L (h𝓛 L hL𝓛 hLK) (not_lt.mp fun hlt ↦ ?_) hiL
    have hbef := (hL L hL𝓛 hLK).2.2.1.mp hlt
    obtain ⟨b, hb⟩ := hB.nonempty
    have h1 := ((hPos ι _ 𝓛 hpart).2.1 L hL𝓛 K hc.mem).1.mp hbef i hiL b hb
    have h2 := hiK b hb
    have h3 := (T.rkA_restrict_lt_iff (K := T.labels \ R) ((Strip.mem_labels _).mp hiT)
      ((Strip.mem_labels _).mp (hKP b hb).1) (Finset.mem_sdiff.mpr ⟨hiT, hiR⟩)
      (Finset.mem_sdiff.mpr (hKP b hb))).mp h1
    omega
  -- even ratio classes
  have hmax : ∀ X, S.IsBlock X → Even X.card →
      (∀ e ∈ 𝓔, S.posA 𝓔 e ≤ S.posA 𝓔 R → e ⊆ X) →
      Even (X.filter fun i ↦ S.ρ i = 1).card ∧ Even (X.filter fun i ↦ S.ρ i = -1).card := by
    intro X hX hXe hsub
    have h1 := hX.card_le
    rw [hSρ]
    exact hEmax X (hblk X hX) hXe (by omega) (hEX X hsub)
  have hSpos : 1 ≤ S.len := by
    obtain ⟨a, b, h⟩ := hSpart.block R hR𝓔
    exact h.len_pos
  have hall := hmax S.labels (Strip.isBlockAt_labels S hSpos).isBlock
    (by rw [Strip.card_labels]; exact hSeven) fun e he _ ↦ (hSpart.block e he).subset
  -- the bits
  have hbit : ∀ i ∈ (T.erase R).α, i ∉ K → (S.multBits (s8Lam q) i = true ↔
      Odd (((T.erase R).multBits 1 i).toNat + if (T.erase R).rkA i < p then 1 else 0)) := by
    intro i hi hiK
    rw [htog (s8Lam q) i hi hiK]
    simp only [s8Lam_eq_neg_one_iff]
    rw [Nat.odd_iff] at hp
    rcases Nat.even_or_odd q with h | h
    · simp only [h, ↓reduceIte]
      rw [Nat.even_iff] at h
      simp only [Nat.odd_iff]
      omega
    · simp only [Nat.not_even_iff_odd.mpr h, ↓reduceIte]
      rw [Nat.odd_iff] at h
      simp only [Nat.odd_iff]
      omega
  have hmem : ∀ L ∈ 𝓛, L ≠ K → ∀ i ∈ L, i ∈ (T.erase R).α ∧ i ∉ K := fun L h1 h2 i hi ↦
    ⟨(Strip.mem_labels _).mp ((hpart.block L h1).subset hi),
      Finset.disjoint_left.mp (hpart.disj L h1 K hc.mem h2) hi⟩
  have hbitV : ∀ L ∈ 𝓛, L ≠ K → ¬ (T.erase R).posA 𝓛 L < (T.erase R).posA 𝓛 K →
      (Strip.tOdd (S.multBits (s8Lam q)) L ↔ Strip.tOdd ((T.erase R).multBits 1) L) := by
    intro L h1 h2 h3
    refine Strip.tOdd_congr fun i hi ↦ ?_
    have h4 := hbit i (hmem L h1 h2 i hi).1 (hmem L h1 h2 i hi).2
    simp only [before_A hPos hpart hc.mem hB h1 h2 hi, h3, ↓reduceIte] at h4
    revert h4
    cases S.multBits (s8Lam q) i <;> cases (T.erase R).multBits 1 i <;> simp
  have hbitU : ∀ L ∈ 𝓛, L ≠ K → (T.erase R).posA 𝓛 L < (T.erase R).posA 𝓛 K →
      (Strip.tOdd (S.multBits (s8Lam q)) L ↔ ¬ Strip.tOdd ((T.erase R).multBits 1) L) := by
    intro L h1 h2 h3
    refine tOdd_flip (fun i hi ↦ ?_) (hc.K4 L h1 h3).2
    have h4 := hbit i (hmem L h1 h2 i hi).1 (hmem L h1 h2 i hi).2
    simp only [before_A hPos hpart hc.mem hB h1 h2 hi, h3, ↓reduceIte] at h4
    revert h4
    cases S.multBits (s8Lam q) i <;> cases (T.erase R).multBits 1 i <;> simp
  have hbitR : Strip.tOdd (S.multBits (s8Lam q)) R := by
    obtain ⟨a, b, h⟩ := hSpart.block R hR𝓔
    rw [hBS ι S _ (s8Lam q) R a b (hasMult_multBits S _) h]
    refine (hRe.mul_right _).add_odd ?_
    have h1 : (R.filter fun i ↦ S.ρ i ≠ s8Lam q) = R.filter fun i ↦ T.ρ i = s8Lam q := by
      refine Finset.filter_congr fun i hi ↦ ?_
      rw [hSρ, hρR i hi, unit_ne_iff, neg_inj]
    rw [h1]
    rcases unit_cases (s8Lam q) with h2 | h2 <;> rw [h2]
    · exact hR1
    · exact hRm
  refine ⟨hp, hK3, hKlt, ?_, ?_⟩
  · have h1 : ¬ Odd (S.ratioClass 1).card := Nat.not_odd_iff_even.mpr hall.1
    rw [hcount] at h1
    simp only [Nat.odd_iff] at *
    omega
  · refine ⟨hSpart, hScard ▸ hc.regular.odd, hR𝓔, hRA, hRe, ?_, ?_, hall.1, hall.2, ?_, ?_,
      fun X h1 h2 h3 ↦ even_filter_ne (hmax X h1 h2 h3).1 (hmax X h1 h2 h3).2 _⟩
    · have h1 := card_labels_before hPos hSpart hR𝓔
      rw [hafter, ← hpsum] at h1
      rw [Nat.even_iff] at hSeven hRe
      rw [Nat.odd_iff] at hp ⊢
      omega
    · intro e he hlt
      have h1 : e ∈ 𝓔.filter fun e ↦ S.posA 𝓔 R < S.posA 𝓔 e := Finset.mem_filter.mpr ⟨he, hlt⟩
      rw [hafter] at h1
      exact (hc.K4 e (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2).2
    · intro e he
      rcases h𝓔 e he with rfl | ⟨h1, h2⟩
      · simp only [hbitR, lt_irrefl, ↓reduceIte, true_iff]
        rw [Nat.odd_iff] at *
        omega
      · obtain ⟨h3, h4, h5, -, -⟩ := hL e h1 h2
        have h6 := hc.regular.bits e h1
        by_cases h7 : (T.erase R).posA 𝓛 e < (T.erase R).posA 𝓛 K
        · rw [hbitU e h1 h2 h7, h6]
          simp only [h5.mpr h7, ↓reduceIte]
          simp only [Nat.odd_iff] at h3 h4 ⊢
          omega
        · rw [hbitV e h1 h2 h7, h6]
          simp only [mt h5.mp h7, ↓reduceIte]
          simp only [Nat.odd_iff] at h3 h4 ⊢
          omega
    · intro e he _
      rcases h𝓔 e he with rfl | ⟨h1, h2⟩
      · exact Or.inl hbitR
      by_cases ht : Strip.tOdd (S.multBits (s8Lam q)) e
      · exact Or.inl ht
      have hconst : T.ConstOn e ∧ Odd e.card := by
        by_cases h7 : (T.erase R).posA 𝓛 e < (T.erase R).posA 𝓛 K
        · exact hc.K4 e h1 h7
        · exact (hc.K2 e h1).resolve_right fun h8 ↦ ht ((hbitV e h1 h2 h7).mpr h8)
      refine (hCC ι S (s8Lam q) e (hSpart.block e he) ?_).1 hconst.2
      obtain ⟨τ, hτ⟩ := hconst.1
      refine ⟨if (T.erase R).posB 𝓛 e < (T.erase R).posB 𝓛 K then -τ else τ, fun i hi ↦ ?_⟩
      rw [hSρ, hρP i (hmem e h1 h2 i hi).1, hτ i hi]
      simp only [before_B hPos hpart hc.mem hB h1 h2 hi]

end S8Bit
end SignedPermutationSnarks
end GraphPuzzles
