module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: Lemma 8.3 (c)

The entries of the strip `T^J | (V \ J)`: the interval `R` and the parts other than `J` of a
partition of `T|P`. The first row of this strip is `(V_α, α^R, U_α)`, so the parts after `J` lose
`c_α(J)` places, and the parts before `J` are moved behind `R`. The second row is treated by
exchanging the rows.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8CPa

variable {ι : Type} [DecidableEq ι]

/-! ## Ranks after the cut -/

/-- Ranks in a rotated list. -/
theorem idxOf_rotate_eq {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) {a : ℕ}
    (ha : a ≤ l.length) :
    (l.rotate a).idxOf i =
      if l.idxOf i < a then l.idxOf i + (l.length - a) else l.idxOf i - a := by
  have hlt := List.idxOf_lt_length_iff.mpr hi
  rw [idxOf_rotate hl hi ha]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show l.idxOf i + l.length - a = (l.idxOf i - a) + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- The ranks in the first row of `S'` (labels outside `J`), when this row arises from the first
row `(U, J, V)` of `S` as `(V, R, U)`. Here `p = |U|`, `v = |V|`. -/
structure RowMove (S S' : Strip ι) (R J : Finset ι) (p v : ℕ) : Prop where
  before : ∀ i ∈ S.α, i ∉ J → S.rkA i < p → S'.rkA i = v + R.card + S.rkA i
  after : ∀ i ∈ S.α, i ∉ J → p ≤ S.rkA i →
    p + J.card ≤ S.rkA i ∧ S.rkA i < p + J.card + v ∧ S'.rkA i + (p + J.card) = S.rkA i
  mid : ∀ i ∈ R, v ≤ S'.rkA i ∧ S'.rkA i < v + R.card

/-- A block of `S` disjoint from `J` occupies consecutive places in the first row of `S'`. -/
theorem RowMove.bounds {S S' : Strip ι} {R J L : Finset ι} {p q v f g : ℕ}
    (h : RowMove S S' R J p v) (hJ : S.IsBlockAt J p q) (hL : S.IsBlockAt L f g)
    (hd : Disjoint L J) : ∃ f', ∀ i ∈ L, f' ≤ S'.rkA i ∧ S'.rkA i < f' + L.card := by
  have hn : ∀ i ∈ L, i ∉ J := fun i hi ↦ Finset.disjoint_left.mp hd hi
  have hJ0 := hJ.card_pos
  rcases hL.disjoint_A hJ hd with h1 | h1
  · refine ⟨v + R.card + f, fun i hi ↦ ?_⟩
    have h2 := hL.le_rkA hi
    have h3 := hL.rkA_lt hi
    have h4 := h.before i (hL.mem_α hi) (hn i hi) (by omega)
    omega
  · refine ⟨f - (p + J.card), fun i hi ↦ ?_⟩
    have h2 := hL.le_rkA hi
    have h3 := hL.rkA_lt hi
    have h4 := h.after i (hL.mem_α hi) (hn i hi) (by omega)
    omega

/-! ## Positions after the cut -/

/-- Counting parts by their positions. -/
theorem card_filter_pos {κ : Type} {s : Finset κ} {f : κ → ℕ} {N : ℕ}
    (hinj : Set.InjOn f s) (him : s.image f = Finset.range N) (P : ℕ → Prop) [DecidablePred P] :
    (s.filter fun x ↦ P (f x)).card = ((Finset.range N).filter P).card := by
  rw [← him, Finset.filter_image, Finset.card_image_of_injOn]
  exact hinj.mono fun x hx ↦ (Finset.mem_filter.mp hx).1

/-- The positions in the first row `(V, R, U)` of `S'`. -/
theorem posA_move (hPos : S8PosStatement) {S S' : Strip ι} {R J : Finset ι} {p q v : ℕ}
    {𝓛 : Finset (Finset ι)} (h : RowMove S S' R J p v) (hJ : S.IsBlockAt J p q)
    (h𝓛 : S.IsPartition 𝓛) (hJ𝓛 : J ∈ 𝓛) (hR𝓛 : R ∉ 𝓛) (hR : R.Nonempty) :
    S'.posA (insert R (𝓛.erase J)) R + S.posA 𝓛 J + 1 = 𝓛.card ∧
    ∀ L ∈ 𝓛, L ≠ J →
      (S.posA 𝓛 J < S.posA 𝓛 L ∧ S.posA 𝓛 L < 𝓛.card ∧
        S'.posA (insert R (𝓛.erase J)) L + S.posA 𝓛 J + 1 = S.posA 𝓛 L) ∨
      (S.posA 𝓛 L < S.posA 𝓛 J ∧
        S'.posA (insert R (𝓛.erase J)) L + S.posA 𝓛 J = 𝓛.card + S.posA 𝓛 L) := by
  obtain ⟨⟨him, -⟩, hord, -, -⟩ := hPos ι S 𝓛 h𝓛
  have hinj : Set.InjOn (S.posA 𝓛) 𝓛 := fun L hL L' hL' he ↦ (hord L hL L' hL').2.2.1 he
  have hltN : ∀ L ∈ 𝓛, S.posA 𝓛 L < 𝓛.card := fun L hL ↦
    Finset.mem_range.mp (him ▸ Finset.mem_image_of_mem _ hL)
  have hne : ∀ L ∈ 𝓛, L.Nonempty := fun L hL ↦ by
    obtain ⟨f, g, hf⟩ := h𝓛.block L hL
    exact hf.nonempty
  have hα : ∀ L ∈ 𝓛, ∀ i ∈ L, i ∈ S.α := fun L hL i hi ↦ by
    obtain ⟨f, g, hf⟩ := h𝓛.block L hL
    exact hf.mem_α hi
  obtain ⟨a₀, ha₀, ha₀'⟩ := hJ.exists_rkA hJ.card_pos
  -- every other part lies after `J` or before `J`
  have side : ∀ L ∈ 𝓛, L ≠ J →
      (S.posA 𝓛 J < S.posA 𝓛 L ∧ ∀ i ∈ L,
        p + J.card ≤ S.rkA i ∧ S'.rkA i < v ∧ S'.rkA i + (p + J.card) = S.rkA i) ∨
      (S.posA 𝓛 L < S.posA 𝓛 J ∧ ∀ i ∈ L,
        S.rkA i < p ∧ S'.rkA i = v + R.card + S.rkA i) := by
    intro L hL hLJ
    have hn : ∀ i ∈ L, i ∉ J := fun i hi ↦
      Finset.disjoint_left.mp (h𝓛.disj L hL J hJ𝓛 hLJ) hi
    rcases lt_trichotomy (S.posA 𝓛 L) (S.posA 𝓛 J) with h1 | h1 | h1
    · refine Or.inr ⟨h1, fun i hi ↦ ?_⟩
      have h2 := (hord L hL J hJ𝓛).1.mp h1 i hi a₀ ha₀
      have h3 := h.before i (hα L hL i hi) (hn i hi) (by omega)
      omega
    · exact absurd (hinj hL hJ𝓛 h1) hLJ
    · refine Or.inl ⟨h1, fun i hi ↦ ?_⟩
      have h2 := (hord J hJ𝓛 L hL).1.mp h1 a₀ ha₀ i hi
      have h3 := h.after i (hα L hL i hi) (hn i hi) (by omega)
      omega
  obtain ⟨r₀, hr₀⟩ := hR
  have hr₁ := h.mid r₀ hr₀
  have hcJ := hltN J hJ𝓛
  constructor
  · have hset : (insert R (𝓛.erase J)).filter
        (fun L' ↦ ∀ a ∈ L', ∀ b ∈ R, S'.rkA a < S'.rkA b) =
        𝓛.filter fun L' ↦ S.posA 𝓛 J < S.posA 𝓛 L' := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hXJ, hX⟩, hb⟩
        · exact absurd (hb r₀ hr₀ r₀ hr₀) (lt_irrefl _)
        · refine ⟨hX, ?_⟩
          rcases side X hX hXJ with h1 | h1
          · exact h1.1
          · obtain ⟨x, hx⟩ := hne X hX
            have h2 := hb x hx r₀ hr₀
            have h3 := h1.2 x hx
            omega
      · rintro ⟨hX, hlt⟩
        have hXJ : X ≠ J := by rintro rfl; exact lt_irrefl _ hlt
        refine ⟨Or.inr ⟨hXJ, hX⟩, fun a ha b hb ↦ ?_⟩
        have h2 := h.mid b hb
        rcases side X hX hXJ with h1 | h1
        · have h3 := h1.2 a ha
          omega
        · omega
    have hc : (𝓛.filter fun L' ↦ S.posA 𝓛 J < S.posA 𝓛 L').card =
        (Finset.Ico (S.posA 𝓛 J + 1) 𝓛.card).card := by
      rw [card_filter_pos hinj him fun k ↦ S.posA 𝓛 J < k]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [Nat.card_Ico] at hc
    have : S'.posA (insert R (𝓛.erase J)) R = _ := congrArg Finset.card hset
    omega
  · intro L hL hLJ
    have hdL := hltN L hL
    obtain ⟨l₀, hl₀⟩ := hne L hL
    rcases side L hL hLJ with ⟨hlt, hs⟩ | ⟨hlt, hs⟩
    · refine Or.inl ⟨hlt, hdL, ?_⟩
      have hset : (insert R (𝓛.erase J)).filter
          (fun L' ↦ ∀ a ∈ L', ∀ b ∈ L, S'.rkA a < S'.rkA b) =
          𝓛.filter fun L' ↦ S.posA 𝓛 J < S.posA 𝓛 L' ∧ S.posA 𝓛 L' < S.posA 𝓛 L := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hXJ, hX⟩, hb⟩
          · have h1 := hb r₀ hr₀ l₀ hl₀
            have h2 := hs l₀ hl₀
            omega
          · refine ⟨hX, ?_⟩
            rcases side X hX hXJ with h1 | h1
            · refine ⟨h1.1, (hord X hX L hL).1.mpr fun a ha b hb' ↦ ?_⟩
              have h2 := hb a ha b hb'
              have h3 := h1.2 a ha
              have h4 := hs b hb'
              omega
            · obtain ⟨x, hx⟩ := hne X hX
              have h2 := hb x hx l₀ hl₀
              have h3 := h1.2 x hx
              have h4 := hs l₀ hl₀
              omega
        · rintro ⟨hX, hlt1, hlt2⟩
          have hXJ : X ≠ J := by rintro rfl; exact lt_irrefl _ hlt1
          refine ⟨Or.inr ⟨hXJ, hX⟩, fun a ha b hb ↦ ?_⟩
          have h2 := (hord X hX L hL).1.mp hlt2 a ha b hb
          have h4 := hs b hb
          rcases side X hX hXJ with h1 | h1
          · have h3 := h1.2 a ha
            omega
          · omega
      have hc : (𝓛.filter fun L' ↦ S.posA 𝓛 J < S.posA 𝓛 L' ∧
          S.posA 𝓛 L' < S.posA 𝓛 L).card =
          (Finset.Ico (S.posA 𝓛 J + 1) (S.posA 𝓛 L)).card := by
        rw [card_filter_pos hinj him fun k ↦ S.posA 𝓛 J < k ∧ k < S.posA 𝓛 L]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [Nat.card_Ico] at hc
      have : S'.posA (insert R (𝓛.erase J)) L = _ := congrArg Finset.card hset
      omega
    · refine Or.inr ⟨hlt, ?_⟩
      have hset : (insert R (𝓛.erase J)).filter
          (fun L' ↦ ∀ a ∈ L', ∀ b ∈ L, S'.rkA a < S'.rkA b) =
          insert R (𝓛.filter fun L' ↦
            S.posA 𝓛 J < S.posA 𝓛 L' ∨ S.posA 𝓛 L' < S.posA 𝓛 L) := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hXJ, hX⟩, hb⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨hX, ?_⟩
            rcases side X hX hXJ with h1 | h1
            · exact Or.inl h1.1
            · refine Or.inr ((hord X hX L hL).1.mpr fun a ha b hb' ↦ ?_)
              have h2 := hb a ha b hb'
              have h3 := h1.2 a ha
              have h4 := hs b hb'
              omega
        · rintro (rfl | ⟨hX, hor⟩)
          · refine ⟨Or.inl rfl, fun a ha b hb ↦ ?_⟩
            have h2 := h.mid a ha
            have h4 := hs b hb
            omega
          · have hXJ : X ≠ J := by rintro rfl; omega
            refine ⟨Or.inr ⟨hXJ, hX⟩, fun a ha b hb ↦ ?_⟩
            have h4 := hs b hb
            rcases side X hX hXJ with h1 | h1
            · have h3 := h1.2 a ha
              omega
            · have h3 := h1.2 a ha
              have h2 := (hord X hX L hL).1.mp (by omega) a ha b hb
              omega
      have hc : (𝓛.filter fun L' ↦ S.posA 𝓛 J < S.posA 𝓛 L' ∨
          S.posA 𝓛 L' < S.posA 𝓛 L).card =
          (Finset.Ico (S.posA 𝓛 J + 1) 𝓛.card ∪ Finset.range (S.posA 𝓛 L)).card := by
        rw [card_filter_pos hinj him fun k ↦ S.posA 𝓛 J < k ∨ k < S.posA 𝓛 L]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
        omega
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k hk hk' ↦ by
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range] at hk'
        omega), Nat.card_Ico, Finset.card_range] at hc
      have h5 : S'.posA (insert R (𝓛.erase J)) L = _ := congrArg Finset.card hset
      rw [Finset.card_insert_of_notMem fun hh ↦ hR𝓛 (Finset.mem_filter.mp hh).1] at h5
      omega

/-! ## Lemma 8.3 (c) -/

/-- The rows of `T^J | (V \ J)`. -/
theorem rowMove_cutOff {T : Strip ι} {R J : Finset ι} {p q : ℕ} (hR : T.IsBlockAt R 0 0)
    (hB : T.IsBlockAt J (R.card + p) (R.card + q)) (hJ : (T.erase R).IsBlockAt J p q) :
    RowMove (T.erase R) ((T.cutOff R p q).erase J) R J p (T.len - R.card - p - J.card) ∧
    RowMove (T.erase R).swap ((T.cutOff R p q).erase J).swap R J q
      (T.len - R.card - q - J.card) := by
  have hA1 := hB.leA
  have hB1 := hB.leB
  have hJ0 := hB.card_pos
  have hmem : ∀ {i}, i ∈ T.α → i ∈ (T.cutOff R p q).α := fun hi ↦ List.mem_rotate.mpr hi
  have hl : T.β.length = T.len := T.perm.length_eq.symm
  have hrA : ∀ i ∈ T.α, (T.cutOff R p q).rkA i = if T.rkA i < R.card + p then
      T.rkA i + (T.len - (R.card + p)) else T.rkA i - (R.card + p) := fun i hi ↦
    idxOf_rotate_eq T.nodup hi (by change _ ≤ T.len; omega)
  have hrB : ∀ i ∈ T.α, (T.cutOff R p q).rkB i = if T.rkB i < R.card + q then
      T.rkB i + (T.len - (R.card + q)) else T.rkB i - (R.card + q) := fun i hi ↦ by
    have := idxOf_rotate_eq (T.perm.nodup_iff.mp T.nodup) (T.perm.mem_iff.mp hi)
      (a := R.card + q) (by omega)
    rw [hl] at this
    exact this
  have hU : (T.cutOff R p q).IsBlockAt J 0 0 := by
    refine Strip.isBlockAt_of_bounds hB.nonempty
      (fun i hi ↦ List.mem_toFinset.mpr (hmem (hB.mem_α hi))) (fun i hi ↦ ?_) fun i hi ↦ ?_
    · have h1 := hB.le_rkA hi
      have h2 := hB.rkA_lt hi
      rw [hrA i (hB.mem_α hi)]
      split_ifs <;> omega
    · have h1 := hB.le_rkB hi
      have h2 := hB.rkB_lt hi
      rw [hrB i (hB.mem_α hi)]
      split_ifs <;> omega
  -- the ranks after the deletion of `J`
  have hA : ∀ i ∈ T.α, i ∉ J → ((T.cutOff R p q).erase J).rkA i + J.card =
      if T.rkA i < R.card + p then
      T.rkA i + (T.len - (R.card + p)) else T.rkA i - (R.card + p) := fun i hi hiJ ↦ by
    have h1 := hU.rkA_of_notMem (hmem hi) hiJ
    rw [hU.rkA_erase_of_le (hmem hi) (by omega), ← hrA i hi]
    omega
  have hB' : ∀ i ∈ T.α, i ∉ J → ((T.cutOff R p q).erase J).rkB i + J.card =
      if T.rkB i < R.card + q then
      T.rkB i + (T.len - (R.card + q)) else T.rkB i - (R.card + q) := fun i hi hiJ ↦ by
    have h1 := hU.rkB_of_notMem (hmem hi) hiJ
    rw [hU.rkB_erase_of_le (hmem hi) (by omega), ← hrB i hi]
    omega
  have hSr : ∀ i ∈ (T.erase R).α, i ∈ T.α ∧ T.rkA i = R.card + (T.erase R).rkA i ∧
      T.rkB i = R.card + (T.erase R).rkB i := fun i hi ↦ by
    obtain ⟨hiT, hiR⟩ := (Strip.mem_erase_α _).mp hi
    have h1 := hR.rkA_of_notMem hiT hiR
    have h2 := hR.rkB_of_notMem hiT hiR
    have h3 := hR.rkA_erase_of_le hiT (by omega)
    have h4 := hR.rkB_erase_of_le hiT (by omega)
    exact ⟨hiT, by omega, by omega⟩
  have hRJ : ∀ i ∈ R, i ∉ J := fun i hi hiJ ↦ by
    have h1 := hR.rkA_lt hi
    have h2 := hB.le_rkA hiJ
    omega
  constructor
  · refine ⟨fun i hi hiJ hlt ↦ ?_, fun i hi hiJ hle ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨hiT, h1, -⟩ := hSr i hi
      have h2 := hA i hiT hiJ
      split_ifs at h2 <;> omega
    · obtain ⟨hiT, h1, -⟩ := hSr i hi
      have h2 := hA i hiT hiJ
      have h3 := hJ.rkA_of_notMem hi hiJ
      have h4 := Strip.rkA_lt hiT
      split_ifs at h2 <;> omega
    · have h1 := hR.rkA_lt hi
      have h2 := hA i (hR.mem_α hi) (hRJ i hi)
      split_ifs at h2 <;> omega
  · have hsw : ∀ i, i ∈ (T.erase R).swap.α → i ∈ (T.erase R).α := fun i hi ↦
      (T.erase R).perm.mem_iff.mpr hi
    refine ⟨fun i hi hiJ hlt ↦ ?_, fun i hi hiJ hle ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨hiT, -, h1⟩ := hSr i (hsw i hi)
      have h2 := hB' i hiT hiJ
      rw [Strip.rkA_swap] at hlt ⊢
      rw [Strip.rkA_swap]
      split_ifs at h2 <;> omega
    · obtain ⟨hiT, -, h1⟩ := hSr i (hsw i hi)
      have h2 := hB' i hiT hiJ
      have h3 := hJ.rkB_of_notMem (hsw i hi) hiJ
      have h4 := Strip.rkB_lt hiT
      rw [Strip.rkA_swap] at hle ⊢
      rw [Strip.rkA_swap]
      split_ifs at h2 <;> omega
    · have h1 := hR.rkB_lt hi
      have h2 := hB' i (hR.mem_α hi) (hRJ i hi)
      rw [Strip.rkA_swap]
      split_ifs at h2 <;> omega

/-- **Lemma 8.3 (c)** (`lem:blk:cut`). -/
theorem s8CutPartStatement (hAd : S8AdaptedStatement) (hPos : S8PosStatement) :
    S8CutPartStatement := by
  intro ι _ T R J p q 𝓛 hodd hR hT hJ h𝓛 hN hJ𝓛 hcA hcB
  obtain ⟨-, -, hRs, -, -, -, hSlab, -, -, -, hblk, -⟩ := (hAd ι T R hodd hR).2 hT
  have hB := hblk J p q hJ
  obtain ⟨hmA, hmB⟩ := rowMove_cutOff hT.1 hB hJ
  have hsub : ∀ L ∈ 𝓛, L ⊆ T.labels \ R := fun L hL ↦ by
    obtain ⟨f, g, hf⟩ := h𝓛.block L hL
    exact hSlab ▸ hf.subset
  have hdR : ∀ L ∈ 𝓛, Disjoint R L := fun L hL ↦
    Finset.disjoint_left.mpr fun i hi hi' ↦ (Finset.mem_sdiff.mp (hsub L hL hi')).2 hi
  have hR𝓛 : R ∉ 𝓛 := fun h ↦ by
    obtain ⟨i, hi⟩ := hT.1.nonempty
    exact Finset.disjoint_left.mp (hdR R h) hi hi
  have hlab : ((T.cutOff R p q).erase J).labels = T.labels \ J := by
    rw [Strip.labels_erase]
    congr 1
    ext i
    rw [Strip.mem_labels, Strip.mem_labels]
    exact List.mem_rotate
  have hpart : ((T.cutOff R p q).erase J).IsPartition (insert R (𝓛.erase J)) := by
    refine ⟨fun L hL ↦ ?_, fun L hL L' hL' hne ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hL with rfl | hL
      · refine ⟨_, _, Strip.isBlockAt_of_bounds hT.1.nonempty ?_ hmA.mid hmB.mid⟩
        rw [hlab]
        exact fun i hi ↦ Finset.mem_sdiff.mpr
          ⟨hRs hi, Finset.disjoint_left.mp (hdR J hJ𝓛) hi⟩
      · obtain ⟨hLJ, hL⟩ := Finset.mem_erase.mp hL
        obtain ⟨f, g, hf⟩ := h𝓛.block L hL
        have hd := h𝓛.disj L hL J hJ𝓛 hLJ
        obtain ⟨f', hf'⟩ := hmA.bounds hJ hf hd
        obtain ⟨g', hg'⟩ := hmB.bounds hJ.swap hf.swap hd
        refine ⟨f', g', Strip.isBlockAt_of_bounds hf.nonempty ?_ hf' hg'⟩
        rw [hlab]
        exact fun i hi ↦ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (hsub L hL hi)).1, Finset.disjoint_left.mp hd hi⟩
    · rcases Finset.mem_insert.mp hL with h1 | h1 <;>
        rcases Finset.mem_insert.mp hL' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact h1 ▸ hdR L' (Finset.mem_erase.mp h2).2
      · exact h2 ▸ (hdR L (Finset.mem_erase.mp h1).2).symm
      · exact h𝓛.disj L (Finset.mem_erase.mp h1).2 L' (Finset.mem_erase.mp h2).2 hne
    · rw [hlab]
      ext i
      have hcov : i ∈ T.labels \ R ↔ ∃ L ∈ 𝓛, i ∈ L := by
        rw [← hSlab, ← h𝓛.cover]
        simp [s8Union]
      have hU : i ∈ s8Union (insert R (𝓛.erase J)) ↔
          i ∈ R ∨ ∃ L, (L ≠ J ∧ L ∈ 𝓛) ∧ i ∈ L := by
        simp [s8Union]
      rw [hU, Finset.mem_sdiff]
      constructor
      · rintro (hi | ⟨L, ⟨hLJ, hL⟩, hi⟩)
        · exact ⟨hRs hi, Finset.disjoint_left.mp (hdR J hJ𝓛) hi⟩
        · exact ⟨(Finset.mem_sdiff.mp (hsub L hL hi)).1,
            Finset.disjoint_left.mp (h𝓛.disj L hL J hJ𝓛 hLJ) hi⟩
      · rintro ⟨hi, hiJ⟩
        by_cases hiR : i ∈ R
        · exact Or.inl hiR
        · obtain ⟨L, hL, hiL⟩ := hcov.mp (Finset.mem_sdiff.mpr ⟨hi, hiR⟩)
          exact Or.inr ⟨L, ⟨by rintro rfl; exact hiJ hiL, hL⟩, hiL⟩
  have h𝓛' : (T.erase R).swap.IsPartition 𝓛 :=
    ⟨fun L hL ↦ Strip.isBlock_swap_iff.mpr (h𝓛.block L hL), h𝓛.disj, by
      rw [Strip.labels_swap]; exact h𝓛.cover⟩
  obtain ⟨hAR, hAL⟩ := posA_move hPos hmA hJ h𝓛 hJ𝓛 hR𝓛 hT.1.nonempty
  obtain ⟨hBR, hBL⟩ := posA_move hPos hmB hJ.swap h𝓛' hJ𝓛 hR𝓛 hT.1.nonempty
  change ((T.cutOff R p q).erase J).posB (insert R (𝓛.erase J)) R + (T.erase R).posB 𝓛 J + 1 =
    𝓛.card at hBR
  rw [Nat.odd_iff] at hN hcA hcB
  refine ⟨hpart, hR𝓛, ?_, by rw [Nat.odd_iff]; omega, by rw [Nat.odd_iff]; omega,
    fun L hL hLJ ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem fun h ↦ hR𝓛 (Finset.mem_erase.mp h).2,
      Finset.card_erase_add_one hJ𝓛]
  · have h1 := hAL L hL hLJ
    have h2 : ((T.erase R).posB 𝓛 J < (T.erase R).posB 𝓛 L ∧ (T.erase R).posB 𝓛 L < 𝓛.card ∧
        ((T.cutOff R p q).erase J).posB (insert R (𝓛.erase J)) L + (T.erase R).posB 𝓛 J + 1 =
          (T.erase R).posB 𝓛 L) ∨
      ((T.erase R).posB 𝓛 L < (T.erase R).posB 𝓛 J ∧
        ((T.cutOff R p q).erase J).posB (insert R (𝓛.erase J)) L + (T.erase R).posB 𝓛 J =
          𝓛.card + (T.erase R).posB 𝓛 L) := hBL L hL hLJ
    simp only [Nat.odd_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end S8CPa
end SignedPermutationSnarks
end GraphPuzzles
