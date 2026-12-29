module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: Lemma 8.3 (a), (b)

The strip `T^J` obtained from a strip adapted to `R` by cutting both rims in front of a block `J`
of `T|P`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Cut

variable {ι : Type} [DecidableEq ι]

/-! ## The strip `T.cutAt a b` -/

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

variable {T : Strip ι}

theorem mem_cutAt {a b : ℕ} {i : ι} : i ∈ (T.cutAt a b).α ↔ i ∈ T.α := List.mem_rotate

theorem len_cutAt (a b : ℕ) : (T.cutAt a b).len = T.len := List.length_rotate ..

/-- First ranks in `T.cutAt a b`. -/
theorem rkA_cutAt {a b : ℕ} {i : ι} (hi : i ∈ T.α) (ha : a ≤ T.len) :
    (T.cutAt a b).rkA i = if T.rkA i < a then T.rkA i + (T.len - a) else T.rkA i - a :=
  idxOf_rotate_eq T.nodup hi ha

/-- Second ranks in `T.cutAt a b`. -/
theorem rkB_cutAt {a b : ℕ} {i : ι} (hi : i ∈ T.α) (hb : b ≤ T.len) :
    (T.cutAt a b).rkB i = if T.rkB i < b then T.rkB i + (T.len - b) else T.rkB i - b := by
  have hl : T.β.length = T.len := T.perm.length_eq.symm
  have := idxOf_rotate_eq (T.perm.nodup_iff.mp T.nodup) (T.perm.mem_iff.mp hi) (hl ▸ hb)
  rw [hl] at this
  exact this

/-- A block at `a, b` is at the first places after the cut in front of it. -/
theorem isBlockAt_cutAt {J : Finset ι} {a b : ℕ} (h : T.IsBlockAt J a b) :
    (T.cutAt a b).IsBlockAt J 0 0 := by
  have hA := h.leA
  have hB := h.leB
  refine Strip.isBlockAt_of_bounds h.nonempty ?_ ?_ ?_
  · intro i hi
    exact List.mem_toFinset.mpr (mem_cutAt.mpr (h.mem_α hi))
  · intro i hi
    have h1 := h.le_rkA hi
    have h2 := h.rkA_lt hi
    rw [rkA_cutAt (h.mem_α hi) (by omega)]
    split_ifs <;> omega
  · intro i hi
    have h1 := h.le_rkB hi
    have h2 := h.rkB_lt hi
    rw [rkB_cutAt (h.mem_α hi) (by omega)]
    split_ifs <;> omega

/-- The cut in front of a block does not change the strip of the block. -/
theorem agree_cutAt {J : Finset ι} {a b : ℕ} (h : T.IsBlockAt J a b) :
    (T.restrict J).Agree ((T.cutAt a b).restrict J) := by
  have h' := isBlockAt_cutAt h
  have key : ∀ (l : List ι) (c m : ℕ), c + m ≤ l.length →
      ((l.rotate c).drop 0).take m = (l.drop c).take m := by
    intro l c m hc
    rw [List.drop_zero, List.rotate_eq_drop_append_take (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [h.restrict_α, h'.restrict_α]
    exact key _ _ _ h.leA
  · rw [h.restrict_β, h'.restrict_β]
    exact key _ _ _ (by rw [← T.perm.length_eq]; exact h.leB)
  · intro i hi
    have h1 := h.le_rkB (h.mem_restrict.mp hi)
    change (if T.rkB i < b then -T.ρ i else T.ρ i) = T.ρ i
    split_ifs with h2
    · omega
    · rfl

/-! ## Parities -/

omit [DecidableEq ι] in
/-- The parity of the number of elements that satisfy exactly one of two conditions. -/
theorem even_card_xor (X : Finset ι) (P Q W : ι → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred W] (h : ∀ i ∈ X, (W i ↔ ¬ (P i ↔ Q i))) :
    Even ((X.filter W).card + (X.filter P).card + (X.filter Q).card) := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.even_sum _ fun i hi ↦ ?_
  have := h i hi
  by_cases hP : P i <;> by_cases hQ : Q i <;> simp_all

/-- The number of labels of second rank less than `q`. -/
theorem card_rkB_lt {S : Strip ι} {q : ℕ} (hq : q ≤ S.len) :
    (S.labels.filter fun i ↦ S.rkB i < q).card = q := by
  have h : (S.labels.filter fun i ↦ S.rkB i < q).image S.rkB = Finset.range q := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨_, h⟩, rfl⟩
      exact h
    · intro hk
      obtain ⟨i, hi, rfl⟩ := S.exists_rkB_eq (lt_of_lt_of_le hk hq)
      exact ⟨i, ⟨List.mem_toFinset.mpr hi, hk⟩, rfl⟩
  have h' := congrArg Finset.card h
  rwa [Finset.card_range, Finset.card_image_of_injOn] at h'
  exact S.rkB_injOn.mono (by intro i hi; exact (Finset.mem_filter.mp hi).1)

theorem neg_eq_one_iff (u : ℤˣ) : -u = 1 ↔ ¬ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem toNat_decide_odd (n : ℕ) : (decide (Odd n)).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.odd_iff, h]

/-- The parity of the last term of the bits after the ratios are changed. -/
theorem bit_parity (Q : Prop) [Decidable Q] (u lam : ℤˣ) :
    (if (if Q then -u else u) ≠ lam then 1 else 0) % 2 =
      ((if u ≠ 1 then 1 else 0) + (if Q then 1 else 0) + if lam = -1 then 1 else 0) % 2 := by
  by_cases h : Q <;> simp only [h, ↓reduceIte] <;>
    rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or lam with rfl | rfl <;> decide

/-- The computation in the proof of Lemma 8.3 (b). Here `j`, `k` are the ranks in `T|P`, and `z`,
`w`, `v` are the last terms of the bits. -/
theorem toggle_parity {r n N p q m j k z w v : ℕ}
    (hz : z % 2 = (w + (if k < q then 1 else 0) + v) % 2) (hr : r % 2 = 0) (hN : N % 2 = 1)
    (hn : N + r = n) (hp : p + m ≤ N) (hq : q + m ≤ N) (hj : j < p ∨ p + m ≤ j)
    (hk : k < q ∨ q + m ≤ k) :
    ((if r + j < r + p then r + j + (n - (r + p)) else r + j - (r + p)) - m +
        ((if r + k < r + q then r + k + (n - (r + q)) else r + k - (r + q)) - m) + z) % 2 = 1 ↔
      ((j + k + w) % 2 + (if j < p then 1 else 0) + p + q + v) % 2 = 1 := by
  subst hn
  rcases hj with hj | hj <;> rcases hk with hk | hk
  all_goals
    split_ifs at hz ⊢ <;> omega

/-! ## Lemma 8.3 (a), (b) -/

/-- **Lemma 8.3 (a), (b)** (`lem:blk:cut`). -/
theorem s8CutStatement (hMoves : S7MovesStatement) (hAd : S8AdaptedStatement) :
    S8CutStatement := by
  intro ι _ T R J p q hodd hR hT hJ hlt
  obtain ⟨hRe, hR2, hRs, hlen, hSodd, -, hSlab, -, hRneg, hrk, hblk, -⟩ :=
    (hAd ι T R hodd hR).2 hT
  have hB := hblk J p q hJ
  have hpJ := hJ.leA
  have hqJ := hJ.leB
  have hU : (T.cutOff R p q).IsBlockAt J 0 0 := isBlockAt_cutAt hB
  have hSρ : (T.erase R).ρ = T.ρ := rfl
  have hUρ : ∀ i, (T.cutOff R p q).ρ i =
      if T.rkB i < R.card + q then -T.ρ i else T.ρ i := fun _ ↦ rfl
  have hρP : ∀ i ∈ (T.erase R).α, (T.cutOff R p q).ρ i =
      if (T.erase R).rkB i < q then -T.ρ i else T.ρ i := by
    intro i hi
    have := (hrk i hi).2
    rw [hUρ]
    split_ifs <;> first | rfl | omega
  have hρR : ∀ i ∈ R, (T.cutOff R p q).ρ i = -T.ρ i := by
    intro i hi
    have := hT.1.rkB_lt hi
    rw [hUρ]
    split_ifs
    · rfl
    · omega
  refine ⟨((hMoves ι T).2.2.2.2 _ _ (by omega)).2, hU, agree_cutAt hB, hρP, hρR, ?_, ?_⟩
  · -- the count
    have hJS : J ⊆ T.labels \ R := hSlab ▸ hJ.subset
    have hcls : ((T.cutOff R p q).erase J).ratioClass 1 =
        (R.filter fun i ↦ T.ρ i = -1) ∪
          (((T.labels \ R) \ J).filter fun i ↦ (T.cutOff R p q).ρ i = 1) := by
      ext i
      have hm : i ∈ (T.cutOff R p q).α ↔ i ∈ T.labels := by
        rw [Strip.labels, List.mem_toFinset]; exact mem_cutAt
      simp only [Strip.mem_ratioClass, Strip.mem_erase_α, Strip.erase_ρ, hm, Finset.mem_union,
        Finset.mem_filter, Finset.mem_sdiff]
      by_cases hiR : i ∈ R
      · have h1 := hRs hiR
        have h2 : i ∉ J := fun h ↦ (Finset.mem_sdiff.mp (hJS h)).2 hiR
        have h3 : -T.ρ i = 1 ↔ T.ρ i = -1 := neg_eq_iff_eq_neg
        simp only [hiR, h1, h2, hρR i hiR, h3, not_true_eq_false, not_false_eq_true, and_true,
          true_and, and_false, false_and, or_false]
      · simp only [hiR, not_false_eq_true, and_true, false_and, false_or]
    have hdis : Disjoint (R.filter fun i ↦ T.ρ i = -1)
        (((T.labels \ R) \ J).filter fun i ↦ (T.cutOff R p q).ρ i = 1) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi').1).1).2
        (Finset.mem_filter.mp hi).1
    have hx := even_card_xor ((T.labels \ R) \ J) (fun i ↦ T.ρ i = 1)
      (fun i ↦ (T.erase R).rkB i < q) (fun i ↦ (T.cutOff R p q).ρ i = 1) (by
        intro i hi
        have hi' : i ∈ (T.erase R).α := by
          rw [← Strip.mem_labels, hSlab]
          exact (Finset.mem_sdiff.mp hi).1
        rw [hρP i hi']
        split_ifs with h
        · rw [neg_eq_one_iff]; tauto
        · tauto)
    have hq : (((T.labels \ R) \ J).filter fun i ↦ (T.erase R).rkB i < q).card = q := by
      have h := card_rkB_lt (S := T.erase R) (q := q) (by omega)
      rw [hSlab] at h
      refine Eq.trans (congrArg Finset.card ?_) h
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h ↦ absurd (hJ.le_rkB h) (by omega)⟩, h2⟩
    have hP : (J.filter fun i ↦ T.ρ i = 1).card +
        (((T.labels \ R) \ J).filter fun i ↦ T.ρ i = 1).card =
          ((T.erase R).ratioClass 1).card := by
      rw [← Finset.card_union_of_disjoint, ← Finset.filter_union,
        Finset.union_sdiff_of_subset hJS, ← hSlab]
      · rfl
      · exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
    have hPe := hT.2
    rw [hcls, Finset.card_union_of_disjoint hdis]
    rw [hq] at hx
    rw [Nat.even_iff] at hx hPe
    rw [Nat.odd_iff] at hRneg
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  · -- the bits
    intro lam i hi hiJ
    have hiT : i ∈ T.α := ((Strip.mem_erase_α _).mp hi).1
    have hiU : i ∈ (T.cutOff R p q).α := mem_cutAt.mpr hiT
    obtain ⟨hA, hB'⟩ := hrk i hi
    have hcA := hJ.rkA_of_notMem hi hiJ
    have hcB := hJ.rkB_of_notMem hi hiJ
    have h1 : (T.cutOff R p q).rkA i = _ := rkA_cutAt (b := R.card + q) hiT (a := R.card + p)
      (by omega)
    have h2 : (T.cutOff R p q).rkB i = _ := rkB_cutAt (a := R.card + p) hiT (b := R.card + q)
      (by omega)
    have hUA := hU.rkA_of_notMem hiU hiJ
    have hUB := hU.rkB_of_notMem hiU hiJ
    have h3 := hU.rkA_erase_of_le hiU (by omega)
    have h4 := hU.rkB_erase_of_le hiU (by omega)
    have h5 := hρP i hi
    unfold Strip.multBits
    rw [toNat_decide_odd, decide_eq_true_iff, Nat.odd_iff, Nat.odd_iff, h3, h4, h1, h2, hA, hB',
      Strip.erase_ρ, h5, hSρ]
    exact toggle_parity (bit_parity _ (T.ρ i) lam) (Nat.even_iff.mp hRe)
      (Nat.odd_iff.mp hSodd) hlen hpJ hqJ hcA hcB

end S8Cut
end SignedPermutationSnarks
end GraphPuzzles
