module

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S8Statements

@[expose] public section

/-!
# Positions of the parts of a partition

The tools of Section 8 of *Graph Puzzles V.8* on partitions of a strip into blocks: positions
and least ranks (`S8PosStatement`), the partition into single labels (`S8SinglesStatement`),
unions of parts (`S8JoinStatement`) and equation (41), `eq:blk:W` (`S8SumStatement`).

A part `L` is described by its least ranks `f L`, `g L`. The position of `L` in the first row is
the number of parts `L'` with `f L' < f L`. Statements on the second row are those on the first
row of `S.swap`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Pos

/-! ## Counting smaller elements -/

/-- The number of elements of `s` with a smaller value of `f`. -/
def below {κ : Type} (s : Finset κ) (f : κ → ℕ) (x : κ) : ℕ := (s.filter fun y ↦ f y < f x).card

theorem below_lt_iff {κ : Type} {s : Finset κ} {f : κ → ℕ} {x y : κ} (hx : x ∈ s) :
    below s f x < below s f y ↔ f x < f y := by
  constructor
  · intro h
    by_contra hle
    refine absurd h (not_lt.mpr (Finset.card_le_card fun z hz ↦ ?_))
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, by omega⟩
  · intro h
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun z hz ↦ ?_) |>.mpr ⟨x, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, by omega⟩
    · exact Finset.mem_filter.mpr ⟨hx, h⟩
    · simp

theorem below_inj {κ : Type} {s : Finset κ} {f : κ → ℕ} (hf : Set.InjOn f s) {x y : κ}
    (hx : x ∈ s) (hy : y ∈ s) (h : below s f x = below s f y) : x = y := by
  have h1 := below_lt_iff (f := f) (y := y) hx
  have h2 := below_lt_iff (f := f) (y := x) hy
  exact hf hx hy (by omega)

theorem image_below {κ : Type} {s : Finset κ} {f : κ → ℕ} (hf : Set.InjOn f s) :
    s.image (below s f) = Finset.range s.card := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_range.mpr (Finset.card_lt_card ?_)
    exact Finset.filter_ssubset.mpr ⟨x, hx, by simp⟩
  · rw [Finset.card_range, Finset.card_image_of_injOn fun x hx y hy h ↦ below_inj hf hx hy h]

/-! ## Partitions and least ranks -/

variable {ι : Type} [DecidableEq ι] {S : Strip ι} {𝓛 𝒲 : Finset (Finset ι)}

theorem isPartition_swap (h : S.IsPartition 𝓛) : S.swap.IsPartition 𝓛 where
  block L hL := S.isBlock_swap_iff.mpr (h.block L hL)
  disj := h.disj
  cover := by rw [Strip.labels_swap]; exact h.cover

theorem posA_swap (L : Finset ι) : S.swap.posA 𝓛 L = S.posB 𝓛 L := rfl

/-- The least ranks of the parts. -/
theorem exists_offsets (h : S.IsPartition 𝓛) :
    ∃ f g : Finset ι → ℕ, ∀ L ∈ 𝓛, S.IsBlockAt L (f L) (g L) := by
  choose! f g hfg using h.block
  exact ⟨f, g, hfg⟩

variable {f g : Finset ι → ℕ}

theorem before_iff (h : S.IsPartition 𝓛) (hf : ∀ L ∈ 𝓛, S.IsBlockAt L (f L) (g L))
    {L L' : Finset ι} (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) :
    (∀ a ∈ L, ∀ b ∈ L', S.rkA a < S.rkA b) ↔ f L < f L' := by
  constructor
  · intro H
    obtain ⟨a, ha, ha'⟩ := (hf L hL).exists_rkA (hf L hL).card_pos
    obtain ⟨b, hb, hb'⟩ := (hf L' hL').exists_rkA (hf L' hL').card_pos
    have := H a ha b hb
    omega
  · intro H a ha b hb
    have hne : L ≠ L' := by rintro rfl; exact lt_irrefl _ H
    have h1 := (hf L hL).rkA_lt ha
    have h2 := (hf L' hL').le_rkA hb
    have h3 := (hf L' hL').card_pos
    rcases (hf L hL).disjoint_A (hf L' hL') (h.disj L hL L' hL' hne) with h4 | h4 <;> omega

theorem offset_injOn (h : S.IsPartition 𝓛) (hf : ∀ L ∈ 𝓛, S.IsBlockAt L (f L) (g L)) :
    Set.InjOn f 𝓛 := by
  intro L hL L' hL' he
  by_contra hne
  have h1 := (hf L hL).card_pos
  have h2 := (hf L' hL').card_pos
  rcases (hf L hL).disjoint_A (hf L' hL') (h.disj L hL L' hL' hne) with h4 | h4 <;> omega

/-- The position of a part is the number of parts of smaller least rank. -/
theorem posA_eq (h : S.IsPartition 𝓛) (hf : ∀ L ∈ 𝓛, S.IsBlockAt L (f L) (g L))
    {L : Finset ι} (hL : L ∈ 𝓛) : S.posA 𝓛 L = below 𝓛 f L := by
  unfold Strip.posA below
  exact congrArg Finset.card (Finset.filter_congr fun L' hL' ↦ before_iff h hf hL' hL)

theorem posA_lt_iff (h : S.IsPartition 𝓛) (hf : ∀ L ∈ 𝓛, S.IsBlockAt L (f L) (g L))
    {L L' : Finset ι} (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) :
    S.posA 𝓛 L < S.posA 𝓛 L' ↔ f L < f L' := by
  rw [posA_eq h hf hL, posA_eq h hf hL', below_lt_iff hL]

theorem posA_inj (h : S.IsPartition 𝓛) {L L' : Finset ι} (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛)
    (he : S.posA 𝓛 L = S.posA 𝓛 L') : L = L' := by
  obtain ⟨f, g, hf⟩ := exists_offsets h
  rw [posA_eq h hf hL, posA_eq h hf hL'] at he
  exact below_inj (offset_injOn h hf) hL hL' he

theorem image_posA (h : S.IsPartition 𝓛) : 𝓛.image (S.posA 𝓛) = Finset.range 𝓛.card := by
  obtain ⟨f, g, hf⟩ := exists_offsets h
  rw [← image_below (offset_injOn h hf)]
  exact Finset.image_congr fun L hL ↦ posA_eq h hf hL

/-- The size of a union of parts. -/
theorem card_union (h : S.IsPartition 𝓛) (hW : 𝒲 ⊆ 𝓛) :
    (s8Union 𝒲).card = ∑ e ∈ 𝒲, e.card :=
  Finset.card_biUnion fun L hL L' hL' hne ↦ h.disj L (hW hL) L' (hW hL') hne

theorem mem_union {i : ι} : i ∈ s8Union 𝒲 ↔ ∃ L ∈ 𝒲, i ∈ L := by
  simp [s8Union]

/-- The least rank of a part is the sum of the sizes of the parts of smaller least rank. -/
theorem offset_eq_sum (h : S.IsPartition 𝓛) (hf : ∀ L ∈ 𝓛, S.IsBlockAt L (f L) (g L))
    {L : Finset ι} (hL : L ∈ 𝓛) : f L = ∑ L' ∈ 𝓛.filter (fun L' ↦ f L' < f L), L'.card := by
  rw [← card_union h (Finset.filter_subset _ _)]
  have hle := (hf L hL).leA
  refine ((S.card_eq_of_mem_iff_A (p := 0) (p' := f L) (by omega) fun i ↦ ?_).trans
    (Nat.sub_zero _)).symm
  rw [mem_union]
  constructor
  · rintro ⟨L', hL', hi⟩
    obtain ⟨hL', hlt⟩ := Finset.mem_filter.mp hL'
    obtain ⟨b, hb, hb'⟩ := (hf L hL).exists_rkA (hf L hL).card_pos
    have := (before_iff h hf hL' hL).mpr hlt i hi b hb
    exact ⟨(hf L' hL').mem_α hi, Nat.zero_le _, by omega⟩
  · rintro ⟨hi, -, hlt⟩
    have hi' : i ∈ s8Union 𝓛 := by rw [h.cover]; exact S.mem_labels.mpr hi
    obtain ⟨L', hL', hiL⟩ := mem_union.mp hi'
    have := (hf L' hL').le_rkA hiL
    exact ⟨L', Finset.mem_filter.mpr ⟨hL', by omega⟩, hiL⟩

theorem rank_eq_sum (h : S.IsPartition 𝓛) {L : Finset ι} (hL : L ∈ 𝓛) {p q : ℕ}
    (hp : S.IsBlockAt L p q) :
    p = ∑ L' ∈ 𝓛.filter (fun L' ↦ S.posA 𝓛 L' < S.posA 𝓛 L), L'.card := by
  obtain ⟨f, g, hf⟩ := exists_offsets h
  rw [(hp.unique (hf L hL)).1, offset_eq_sum h hf hL]
  exact Finset.sum_congr (Finset.filter_congr fun L' hL' ↦ (posA_lt_iff h hf hL' hL).symm)
    fun _ _ ↦ rfl

theorem posA_lt_iff_before (h : S.IsPartition 𝓛) {L L' : Finset ι} (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) :
    S.posA 𝓛 L < S.posA 𝓛 L' ↔ ∀ a ∈ L, ∀ b ∈ L', S.rkA a < S.rkA b := by
  obtain ⟨f, g, hf⟩ := exists_offsets h
  exact (posA_lt_iff h hf hL hL').trans (before_iff h hf hL hL').symm

theorem image_posB (h : S.IsPartition 𝓛) : 𝓛.image (S.posB 𝓛) = Finset.range 𝓛.card := by
  have h1 := image_posA (isPartition_swap h)
  have h2 : S.swap.posA 𝓛 = S.posB 𝓛 := funext posA_swap
  rwa [h2] at h1

theorem posB_inj (h : S.IsPartition 𝓛) {L L' : Finset ι} (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛)
    (he : S.posB 𝓛 L = S.posB 𝓛 L') : L = L' :=
  posA_inj (isPartition_swap h) hL hL' he

theorem posB_lt_iff_before (h : S.IsPartition 𝓛) {L L' : Finset ι} (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) :
    S.posB 𝓛 L < S.posB 𝓛 L' ↔ ∀ a ∈ L, ∀ b ∈ L', S.rkB a < S.rkB b :=
  posA_lt_iff_before (isPartition_swap h) hL hL'

theorem rank_eq_sum_B (h : S.IsPartition 𝓛) {L : Finset ι} (hL : L ∈ 𝓛) {p q : ℕ}
    (hp : S.IsBlockAt L p q) :
    q = ∑ L' ∈ 𝓛.filter (fun L' ↦ S.posB 𝓛 L' < S.posB 𝓛 L), L'.card :=
  rank_eq_sum (isPartition_swap h) hL hp.swap

theorem len_eq_sum (h : S.IsPartition 𝓛) : S.len = ∑ L ∈ 𝓛, L.card := by
  rw [← card_union h (Finset.Subset.refl 𝓛), h.cover, S.card_labels]

/-- Positions of the parts of a partition, and least ranks as sums of sizes. -/
theorem s8PosStatement : S8PosStatement := by
  intro ι _ S 𝓛 h
  refine ⟨⟨image_posA h, image_posB h⟩, ?_, ?_, len_eq_sum h⟩
  · intro L hL L' hL'
    exact ⟨posA_lt_iff_before h hL hL', posB_lt_iff_before h hL hL', posA_inj h hL hL',
      posB_inj h hL hL'⟩
  · intro L hL p q hp
    exact ⟨rank_eq_sum h hL hp, rank_eq_sum_B h hL hp⟩

/-! ## Single labels -/

theorem isPartition_singles (S : Strip ι) :
    S.IsPartition (S.labels.image fun i ↦ ({i} : Finset ι)) where
  block L hL := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
    exact S.isBlock_singleton (S.mem_labels.mp hi)
  disj L hL L' hL' hne := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hL'
    exact Finset.disjoint_singleton.mpr fun he ↦ hne (by rw [he])
  cover := by
    ext i
    simp [mem_union]

theorem posA_singles (S : Strip ι) {i : ι} (hi : i ∈ S.α) :
    S.posA (S.labels.image fun i ↦ ({i} : Finset ι)) {i} = S.rkA i := by
  have h := isPartition_singles S
  obtain ⟨f, g, hf⟩ := exists_offsets h
  have hL : ({i} : Finset ι) ∈ S.labels.image fun i ↦ ({i} : Finset ι) :=
    Finset.mem_image_of_mem _ (S.mem_labels.mpr hi)
  rw [((S.isBlockAt_singleton hi).unique (hf _ hL)).1, offset_eq_sum h hf hL, posA_eq h hf hL,
    below, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun L' hL' ↦ ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hL').1
  exact (Finset.card_singleton j).symm

/-- The partition into single labels. -/
theorem s8SinglesStatement : S8SinglesStatement := by
  intro ι _ S
  refine ⟨isPartition_singles S, ?_, fun i hi ↦ ⟨posA_singles S hi, ?_⟩⟩
  · rw [Finset.card_image_of_injective _ Finset.singleton_injective, S.card_labels]
  · have := posA_singles S.swap (S.mem_swap_α.mpr hi)
    rwa [Strip.labels_swap] at this

/-! ## Unions of parts -/

theorem subset_union_iff (h : S.IsPartition 𝓛) (hW : 𝒲 ⊆ 𝓛) {e : Finset ι} (he : e ∈ 𝓛) :
    e ⊆ s8Union 𝒲 ↔ e ∈ 𝒲 := by
  constructor
  · intro hs
    obtain ⟨i, hi⟩ := (h.block e he).nonempty
    obtain ⟨L, hL, hiL⟩ := mem_union.mp (hs hi)
    have : e = L := by
      by_contra hne
      exact Finset.disjoint_left.mp (h.disj e he L (hW hL) hne) hi hiL
    rwa [this]
  · exact fun hs i hi ↦ mem_union.mpr ⟨e, hs, hi⟩

/-- `t` adds up over the parts of a union. -/
theorem tOdd_union (h : S.IsPartition 𝓛) (hW : 𝒲 ⊆ 𝓛) (t : ι → Bool) :
    Strip.tOdd t (s8Union 𝒲) ↔ Odd (𝒲.filter fun e ↦ Strip.tOdd t e).card := by
  have h1 : ((s8Union 𝒲).filter fun i ↦ t i = true).card =
      ∑ e ∈ 𝒲, (e.filter fun i ↦ t i = true).card := by
    unfold s8Union
    rw [Finset.filter_biUnion]
    exact Finset.card_biUnion fun L hL L' hL' hne ↦
      Finset.disjoint_filter_filter (h.disj L (hW hL) L' (hW hL') hne)
  unfold Strip.tOdd
  rw [h1, Finset.odd_sum_iff_odd_card_odd]
  exact iff_of_eq (by congr!)

/-- The parts of a block have consecutive positions in the first row. -/
theorem image_posA_union (h : S.IsPartition 𝓛) (hW : 𝒲 ⊆ 𝓛) {p q : ℕ}
    (hB : S.IsBlockAt (s8Union 𝒲) p q) :
    ∃ j₀, 𝒲.image (S.posA 𝓛) = Finset.Ico j₀ (j₀ + 𝒲.card) := by
  obtain ⟨f, g, hf⟩ := exists_offsets h
  refine ⟨(𝓛.filter fun e ↦ f e < p).card, ?_⟩
  have hin : ∀ e ∈ 𝒲, p ≤ f e ∧ f e < p + (s8Union 𝒲).card := by
    intro e he
    obtain ⟨a, ha, ha'⟩ := (hf e (hW he)).exists_rkA (hf e (hW he)).card_pos
    have hm : a ∈ s8Union 𝒲 := mem_union.mpr ⟨e, he, ha⟩
    have h1 := hB.le_rkA hm
    have h2 := hB.rkA_lt hm
    omega
  have hout : ∀ e ∈ 𝓛, e ∉ 𝒲 → f e < p ∨ p + (s8Union 𝒲).card ≤ f e := by
    intro e he hne
    obtain ⟨a, ha, ha'⟩ := (hf e he).exists_rkA (hf e he).card_pos
    have hm : a ∉ s8Union 𝒲 := by
      intro hm
      obtain ⟨L, hL, haL⟩ := mem_union.mp hm
      have hd : e ≠ L := by rintro rfl; exact hne hL
      exact Finset.disjoint_left.mp (h.disj e he L (hW hL) hd) ha haL
    have := hB.rkA_of_notMem ((hf e he).mem_α ha) hm
    omega
  have hpos : ∀ e ∈ 𝒲, S.posA 𝓛 e = (𝓛.filter fun e ↦ f e < p).card + below 𝒲 f e := by
    intro e he
    rw [posA_eq h hf (hW he), below, below, ← Finset.card_union_of_disjoint]
    · congr 1
      ext e'
      simp only [Finset.mem_union, Finset.mem_filter]
      have h1 := hin e he
      constructor
      · rintro ⟨h2, h3⟩
        by_cases h4 : e' ∈ 𝒲
        · exact Or.inr ⟨h4, h3⟩
        · rcases hout e' h2 h4 with h5 | h5
          · exact Or.inl ⟨h2, h5⟩
          · omega
      · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
        · exact ⟨h2, by omega⟩
        · exact ⟨hW h2, h3⟩
    · refine Finset.disjoint_left.mpr fun e' h1 h2 ↦ ?_
      have h3 := (Finset.mem_filter.mp h1).2
      have h4 := (hin e' (Finset.mem_filter.mp h2).1).1
      omega
  have hinj : Set.InjOn f 𝒲 := (offset_injOn h hf).mono (Finset.coe_subset.mpr hW)
  ext k
  rw [Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    have : below 𝒲 f e ∈ Finset.range 𝒲.card := by
      rw [← image_below hinj]; exact Finset.mem_image_of_mem _ he
    rw [Finset.mem_range] at this
    rw [hpos e he]
    omega
  · rintro ⟨h1, h2⟩
    have : k - (𝓛.filter fun e ↦ f e < p).card ∈ 𝒲.image (below 𝒲 f) := by
      rw [image_below hinj, Finset.mem_range]; omega
    obtain ⟨e, he, hk⟩ := Finset.mem_image.mp this
    exact ⟨e, he, by rw [hpos e he]; omega⟩

/-- Unions of parts: consecutive positions, and `t` adds up. -/
theorem s8JoinStatement : S8JoinStatement := by
  intro ι _ S 𝓔 𝒲 t h hW
  refine ⟨fun e he ↦ subset_union_iff h hW he, card_union h hW, tOdd_union h hW t, ?_⟩
  rintro ⟨p, q, hB⟩
  obtain ⟨j₀, hj⟩ := image_posA_union h hW hB
  obtain ⟨k₀, hk⟩ := image_posA_union (isPartition_swap h) hW hB.swap
  exact ⟨j₀, k₀, hj, hk⟩

/-- The sum of a function whose values are consecutive numbers. -/
theorem sum_of_image_Ico {κ : Type} {s : Finset κ} {F : κ → ℕ} {j : ℕ}
    (h : s.image F = Finset.Ico j (j + s.card)) :
    ∑ x ∈ s, F x = s.card * j + ∑ k ∈ Finset.range s.card, k := by
  have hinj : Set.InjOn F s := Finset.card_image_iff.mp (by rw [h, Nat.card_Ico]; omega)
  calc ∑ x ∈ s, F x = ∑ k ∈ s.image F, k := (Finset.sum_image (f := fun k ↦ k) hinj).symm
    _ = ∑ k ∈ Finset.range s.card, (j + k) := by
        rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Equation (41), `eq:blk:W`. -/
theorem s8SumStatement : S8SumStatement := by
  intro ι _ S 𝓔 𝒲 t δ j₀ k₀ h hW hbits hj hk
  have h1 : (𝒲.filter fun e ↦ Strip.tOdd t e) =
      𝒲.filter fun e ↦ Odd (1 + S.posA 𝓔 e + S.posB 𝓔 e + (δ e).toNat) :=
    Finset.filter_congr fun e he ↦ hbits e (hW he)
  have h2 : ∑ e ∈ 𝒲, (δ e).toNat = (𝒲.filter fun e ↦ δ e = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by cases δ e <;> rfl
  rw [tOdd_union h hW t, h1, ← Finset.odd_sum_iff_odd_card_odd, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_of_image_Ico hj, sum_of_image_Ico hk, h2,
    Finset.sum_const, smul_eq_mul]
  generalize ∑ k ∈ Finset.range 𝒲.card, k = r
  generalize (𝒲.filter fun e ↦ δ e = true).card = d
  rw [show 𝒲.card * 1 + (𝒲.card * j₀ + r) + (𝒲.card * k₀ + r) + d =
    (𝒲.card * (1 + j₀ + k₀) + d) + 2 * r by ring, Nat.odd_add]
  simp

end S8Pos
end SignedPermutationSnarks
end GraphPuzzles
