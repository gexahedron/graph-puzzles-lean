module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: reversing a row of an adapted strip (Lemma 8.2)

`T.flipA |R|` and `T.flipB |R|` are cut strips adapted to `R`. The strips that they induce on
`P = V \ R` are `(T.erase R).revA` and, up to the ratios of elements that are not labels,
`(T.erase R).revB`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Rev

variable {ι : Type} [DecidableEq ι]

/-! ## Both flips are cut strips -/

theorem sameDisplay_flipA (hM : S7MovesStatement) (T : Strip ι) {m : ℕ} (hm : m ≤ T.len) :
    T.SameDisplay (T.flipA m) := by
  have h := ((hM ι T).2.2.2.2 m 0 (Nat.zero_le _)).2.revA
  refine h.agree ⟨?_, ?_, ?_⟩
  · simp only [Strip.flipA, Strip.revA_α, Strip.cutAt,
      List.rotate_eq_drop_append_take (show m ≤ T.α.length from hm), List.reverse_append]
  · simp [Strip.flipA, Strip.cutAt]
  · intro i _
    simp [Strip.flipA, Strip.cutAt]

theorem sameDisplay_flipB (hM : S7MovesStatement) (T : Strip ι) {m : ℕ} (hm : m ≤ T.len) :
    T.SameDisplay (T.flipB m) := by
  have h := ((hM ι T).2.2.2.2 0 m hm).2.revB
  have hm' : m ≤ T.β.length := by rw [← T.perm.length_eq]; exact hm
  refine h.agree ⟨?_, ?_, ?_⟩
  · simp [Strip.flipB, Strip.cutAt]
  · simp only [Strip.flipB, Strip.revB_β, Strip.cutAt,
      List.rotate_eq_drop_append_take hm', List.reverse_append]
  · intro i _
    simp [Strip.flipB, Strip.cutAt]

/-! ## The front block and the strips on `P` -/

theorem take_toFinset {T : Strip ι} {R : Finset ι} (h : T.IsBlockAt R 0 0) :
    (T.α.take R.card).toFinset = R ∧ (T.β.take R.card).toFinset = R := by
  have hA := h.segA_toFinset
  have hB := h.segB_toFinset
  simp only [Strip.segA, Strip.segB, List.drop_zero] at hA hB
  exact ⟨hA, hB⟩

theorem isBlockAt_flipA {T : Strip ι} {R : Finset ι} (h : T.IsBlockAt R 0 0) :
    (T.flipA R.card).IsBlockAt R 0 0 := by
  have hle : R.card ≤ T.α.length := h.card_le
  have hlen : (T.flipA R.card).len = T.len := by
    simp only [Strip.len, Strip.flipA, List.length_append, List.length_reverse,
      List.length_take, List.length_drop]
    omega
  refine ⟨h.nonempty, ?_, ?_, ?_, h.segB_toFinset⟩
  · rw [hlen]; exact h.leA
  · rw [hlen]; exact h.leB
  · have : (T.flipA R.card).segA 0 R.card = (T.α.take R.card).reverse := by
      simp only [Strip.segA, Strip.flipA, List.drop_zero]
      exact List.take_left' (by simp [hle])
    rw [this, List.toFinset_reverse, (take_toFinset h).1]

theorem isBlockAt_flipB {T : Strip ι} {R : Finset ι} (h : T.IsBlockAt R 0 0) :
    (T.flipB R.card).IsBlockAt R 0 0 := by
  have hle : R.card ≤ T.β.length := by rw [← T.perm.length_eq]; exact h.card_le
  refine ⟨h.nonempty, h.leA, h.leB, h.segA_toFinset, ?_⟩
  have : (T.flipB R.card).segB 0 R.card = (T.β.take R.card).reverse := by
    simp only [Strip.segB, Strip.flipB, List.drop_zero]
    exact List.take_left' (by rw [List.length_reverse, List.length_take]; omega)
  rw [this, List.toFinset_reverse, (take_toFinset h).2]

theorem erase_flipA_α {T : Strip ι} {R : Finset ι} (h : T.IsBlockAt R 0 0) :
    ((T.flipA R.card).erase R).α = (T.erase R).α.reverse := by
  have hle : R.card ≤ T.α.length := h.card_le
  rw [(isBlockAt_flipA h).erase_α, h.erase_α]
  simp only [Strip.flipA, List.take_zero, List.nil_append, Nat.zero_add]
  exact List.drop_left' (by simp [hle])

theorem erase_flipA_β {T : Strip ι} {R : Finset ι} (h : T.IsBlockAt R 0 0) :
    ((T.flipA R.card).erase R).β = (T.erase R).β := by
  rw [(isBlockAt_flipA h).erase_β, h.erase_β]
  rfl

theorem erase_flipB_α {T : Strip ι} {R : Finset ι} (h : T.IsBlockAt R 0 0) :
    ((T.flipB R.card).erase R).α = (T.erase R).α := by
  rw [(isBlockAt_flipB h).erase_α, h.erase_α]
  rfl

theorem erase_flipB_β {T : Strip ι} {R : Finset ι} (h : T.IsBlockAt R 0 0) :
    ((T.flipB R.card).erase R).β = (T.erase R).β.reverse := by
  have hle : R.card ≤ T.β.length := by rw [← T.perm.length_eq]; exact h.card_le
  rw [(isBlockAt_flipB h).erase_β, h.erase_β]
  simp only [Strip.flipB, List.take_zero, List.nil_append, Nat.zero_add]
  exact List.drop_left' (by rw [List.length_reverse, List.length_take]; omega)

theorem erase_flipB_ρ {T : Strip ι} {R : Finset ι} (h : T.IsBlockAt R 0 0) {i : ι}
    (hi : i ∈ (T.erase R).α) : ((T.flipB R.card).erase R).ρ i = (T.erase R).ρ i := by
  obtain ⟨hi, hR⟩ := (T.mem_erase_α).mp hi
  have h' := h.rkB_of_notMem hi hR
  have : ¬ T.rkB i < R.card := by omega
  simp only [Strip.erase_ρ, Strip.flipB, this, ↓reduceIte]

/-! ## Two strips with the same labels: bits, partitions and positions -/

theorem ratioClass_congr {S U : Strip ι} (hl : U.labels = S.labels)
    (hρ : ∀ i ∈ S.α, U.ρ i = S.ρ i) (τ : ℤˣ) : U.ratioClass τ = S.ratioClass τ := by
  simp only [Strip.ratioClass, hl]
  refine Finset.filter_congr fun i hi ↦ ?_
  rw [hρ i (List.mem_toFinset.mp hi)]

/-- The reversal of a row of odd length does not change `t`. -/
theorem multBits_congr {S U : Strip ι} (lam : ℤˣ) {i : ι} (hρ : U.ρ i = S.ρ i)
    (hr : (U.rkA i + U.rkB i) % 2 = (S.rkA i + S.rkB i) % 2) :
    U.multBits lam i = S.multBits lam i := by
  simp only [Strip.multBits, hρ, decide_eq_decide, Nat.odd_iff]
  omega

theorem multBits_revA {S : Strip ι} (hodd : Odd S.len) (lam : ℤˣ) {i : ι} (hi : i ∈ S.α) :
    S.revA.multBits lam i = S.multBits lam i := by
  refine multBits_congr lam rfl ?_
  have h1 := S.revA_rkA hi
  have h2 : S.rkA i < S.len := Strip.rkA_lt hi
  rw [Strip.revA_rkB, h1]
  rw [Nat.odd_iff] at hodd
  omega

theorem multBits_revB {S : Strip ι} (hodd : Odd S.len) (lam : ℤˣ) {i : ι} (hi : i ∈ S.α) :
    S.revB.multBits lam i = S.multBits lam i := by
  refine multBits_congr lam rfl ?_
  have h1 := S.revB_rkB hi
  have h2 : S.rkB i < S.len := Strip.rkB_lt hi
  rw [Strip.revB_rkA, h1]
  rw [Nat.odd_iff] at hodd
  omega

/-- A regular partition stays regular when the blocks, the bits and the parities of the
positions do not change. -/
theorem isRegular_congr {S U : Strip ι} {t t' : ι → Bool} {𝓛 : Finset (Finset ι)}
    (h : S.IsRegular t 𝓛) (hl : U.labels = S.labels) (hb : ∀ J, S.IsBlock J → U.IsBlock J)
    (ht : ∀ i ∈ S.α, t' i = t i)
    (hp : ∀ L ∈ 𝓛, (U.posA 𝓛 L + U.posB 𝓛 L) % 2 = (S.posA 𝓛 L + S.posB 𝓛 L) % 2) :
    U.IsRegular t' 𝓛 := by
  refine ⟨⟨fun L hL ↦ hb L (h.part.block L hL), h.part.disj, h.part.cover.trans hl.symm⟩,
    h.odd, fun L hL ↦ ?_⟩
  have hsub : L ⊆ S.labels := (h.part.block L hL).subset
  have hf : (L.filter fun i ↦ t' i = true) = L.filter fun i ↦ t i = true :=
    Finset.filter_congr fun i hi ↦ by rw [ht i (List.mem_toFinset.mp (hsub hi))]
  have hbit := h.bits L hL
  have := hp L hL
  unfold Strip.tOdd at hbit ⊢
  rw [hf, hbit, Nat.odd_iff, Nat.odd_iff]
  omega

theorem posA_congr {S U : Strip ι} (h : U.α = S.α) (𝓛 : Finset (Finset ι)) (L : Finset ι) :
    U.posA 𝓛 L = S.posA 𝓛 L := by
  unfold Strip.posA
  congr 1
  refine Finset.filter_congr fun L' _ ↦ ?_
  simp only [Strip.rkA, h]

theorem posB_congr {S U : Strip ι} (h : U.β = S.β) (𝓛 : Finset (Finset ι)) (L : Finset ι) :
    U.posB 𝓛 L = S.posB 𝓛 L := by
  unfold Strip.posB
  congr 1
  refine Finset.filter_congr fun L' _ ↦ ?_
  simp only [Strip.rkB, h]

theorem isPartition_swap {S : Strip ι} {𝓛 : Finset (Finset ι)} (h : S.IsPartition 𝓛) :
    S.swap.IsPartition 𝓛 :=
  ⟨fun L hL ↦ Strip.isBlock_swap_iff.mpr (h.block L hL), h.disj,
    h.cover.trans S.labels_swap.symm⟩

/-- After the reversal of the first row the position `c` of a part becomes `N + 1 - c`. -/
theorem posA_revA (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)}
    (h : S.IsPartition 𝓛) {L : Finset ι} (hL : L ∈ 𝓛) :
    S.revA.posA 𝓛 L + S.posA 𝓛 L + 1 = 𝓛.card := by
  have hP := (hPos ι S 𝓛 h).2.1
  have hmem : ∀ L ∈ 𝓛, ∀ a ∈ L, a ∈ S.α := fun L hL a ha ↦
    List.mem_toFinset.mp ((h.block L hL).subset ha)
  have h1 : S.revA.posA 𝓛 L = (𝓛.filter fun L' ↦ S.posA 𝓛 L < S.posA 𝓛 L').card := by
    unfold Strip.posA
    congr 1
    refine Finset.filter_congr fun L' hL' ↦ ?_
    refine Iff.trans ?_ (hP L hL L' hL').1.symm
    constructor
    · intro H a ha b hb
      have := H b hb a ha
      rw [S.revA_rkA (hmem L hL a ha), S.revA_rkA (hmem L' hL' b hb)] at this
      omega
    · intro H b hb a ha
      have := H a ha b hb
      have hlt : S.rkA b < S.len := Strip.rkA_lt (hmem L' hL' b hb)
      rw [S.revA_rkA (hmem L hL a ha), S.revA_rkA (hmem L' hL' b hb)]
      omega
  have h2 : S.posA 𝓛 L = (𝓛.filter fun L' ↦ S.posA 𝓛 L' < S.posA 𝓛 L).card := by
    conv_lhs => unfold Strip.posA
    congr 1
    exact Finset.filter_congr fun L' hL' ↦ (hP L' hL' L hL).1.symm
  have h3 : (𝓛.filter fun L' ↦ ¬ S.posA 𝓛 L' < S.posA 𝓛 L) =
      insert L (𝓛.filter fun L' ↦ S.posA 𝓛 L < S.posA 𝓛 L') := by
    ext L'
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hL', hn⟩
      rcases Nat.lt_or_ge (S.posA 𝓛 L) (S.posA 𝓛 L') with hlt | hge
      · exact Or.inr ⟨hL', hlt⟩
      · exact Or.inl ((hP L' hL' L hL).2.2.1 (by omega))
    · rintro (rfl | ⟨hL', hlt⟩)
      · exact ⟨hL, lt_irrefl _⟩
      · exact ⟨hL', by omega⟩
  have h4 := Finset.card_filter_add_card_filter_not (s := 𝓛)
    (fun L' ↦ S.posA 𝓛 L' < S.posA 𝓛 L)
  rw [h3, Finset.card_insert_of_notMem (by simp)] at h4
  omega

theorem posB_revB (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)}
    (h : S.IsPartition 𝓛) {L : Finset ι} (hL : L ∈ 𝓛) :
    S.revB.posB 𝓛 L + S.posB 𝓛 L + 1 = 𝓛.card :=
  posA_revA hPos (S := S.swap) (isPartition_swap h) hL

/-! ## Lemma 8.2 -/

/-- **Lemma 8.2** (`lem:blk:reverse`). -/
theorem s8ReverseStatement (hM : S7MovesStatement) (hA : S8AdaptedStatement)
    (hPos : S8PosStatement) : S8ReverseStatement := by
  intro ι _ T R hodd hR hT
  have hS : Odd (T.erase R).len := ((hA ι T R hodd hR).2 hT).2.2.2.2.1
  have hle : R.card ≤ T.len := hT.1.card_le
  constructor
  · have hU : (T.flipA R.card).erase R = (T.erase R).revA := by
      have h1 := erase_flipA_α hT.1
      have h2 := erase_flipA_β hT.1
      have h3 : ((T.flipA R.card).erase R).ρ = (T.erase R).ρ := rfl
      generalize (T.flipA R.card).erase R = U at h1 h2 h3
      cases U
      simp only at h1 h2 h3
      subst h1 h2 h3
      rfl
    refine ⟨sameDisplay_flipA hM T hle, ⟨isBlockAt_flipA hT.1, ?_⟩, ?_⟩
    · rw [hU, Strip.ratioClass_revA]
      exact hT.2
    rw [hU]
    refine ⟨rfl, rfl, fun _ ↦ rfl, fun i hi ↦ multBits_revA hS 1 hi, fun J p q h ↦ h.revA,
      fun 𝓛 h𝓛 ↦ ?_⟩
    have hp : ∀ L ∈ 𝓛, (T.erase R).revA.posA 𝓛 L + (T.erase R).posA 𝓛 L + 1 = 𝓛.card ∧
        (T.erase R).revA.posB 𝓛 L = (T.erase R).posB 𝓛 L :=
      fun L hL ↦ ⟨posA_revA hPos h𝓛.part hL, rfl⟩
    refine ⟨isRegular_congr h𝓛 (Strip.revA_labels _)
      (fun J hJ ↦ (Strip.isBlock_revA_iff _).mpr hJ) (fun i hi ↦ multBits_revA hS 1 hi)
      fun L hL ↦ ?_, hp⟩
    have h1 := hp L hL
    have h2 := Nat.odd_iff.mp h𝓛.odd
    omega
  · have h1 := erase_flipB_α hT.1
    have h2 := erase_flipB_β hT.1
    have h3 : ∀ i ∈ (T.erase R).α, ((T.flipB R.card).erase R).ρ i = (T.erase R).ρ i :=
      fun i hi ↦ erase_flipB_ρ hT.1 hi
    refine ⟨sameDisplay_flipB hM T hle, ⟨isBlockAt_flipB hT.1, ?_⟩, h1, h2, h3, ?_⟩
    · rw [ratioClass_congr (S := T.erase R) (by simp only [Strip.labels, h1]) h3]
      exact hT.2
    generalize (T.flipB R.card).erase R = U at h1 h2 h3
    have hl : U.labels = (T.erase R).labels := by simp only [Strip.labels, h1]
    have hbits : ∀ i ∈ (T.erase R).α, U.multBits 1 i = (T.erase R).multBits 1 i := by
      intro i hi
      rw [← multBits_revB hS 1 hi]
      refine multBits_congr 1 (h3 i hi) ?_
      simp only [Strip.rkA, Strip.rkB, h1, h2, Strip.revB_α, Strip.revB_β]
    have hblock : ∀ J p q, (T.erase R).revB.IsBlockAt J p q → U.IsBlockAt J p q := by
      intro J p q h
      simpa only [Strip.IsBlockAt, Strip.segA, Strip.segB, Strip.len, h1, h2, Strip.revB_α,
        Strip.revB_β] using h
    refine ⟨hbits, fun J p q h ↦ hblock _ _ _ h.revB, fun 𝓛 h𝓛 ↦ ?_⟩
    have hp : ∀ L ∈ 𝓛, U.posA 𝓛 L = (T.erase R).posA 𝓛 L ∧
        U.posB 𝓛 L + (T.erase R).posB 𝓛 L + 1 = 𝓛.card := by
      intro L hL
      refine ⟨posA_congr h1 𝓛 L, ?_⟩
      rw [posB_congr (S := (T.erase R).revB) h2]
      exact posB_revB hPos h𝓛.part hL
    refine ⟨isRegular_congr h𝓛 hl (fun J ⟨p, q, h⟩ ↦ ⟨_, _, hblock _ _ _ h.revB⟩) hbits
      fun L hL ↦ ?_, hp⟩
    have h1 := hp L hL
    have h2 := Nat.odd_iff.mp h𝓛.odd
    omega

end S8Rev
end SignedPermutationSnarks
end GraphPuzzles
