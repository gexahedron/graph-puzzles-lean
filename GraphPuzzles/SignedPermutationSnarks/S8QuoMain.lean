module

public import GraphPuzzles.SignedPermutationSnarks.S8QuoRows

@[expose] public section

/-!
# Obstructions of compressed strips as coarser partitions

`s8QuotBStatement` and `s8QuotCStatement`: Lemma 4.2 (b), (c) for the compressed strip `S / 𝓔`,
together with Lemma 5.2, written with partitions of `S`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Quo

open Strip

variable {ι : Type} [DecidableEq ι]

/-! ## The compressed strip of a partition -/

/-- The strip `S'` with the bits `t'` is the compressed strip `S / 𝓔`: the member `L` of `𝓔` is
represented by its label `rep L`, and `prt i` is the member that contains `i`. -/
structure Quot (S : Strip ι) (t : ι → Bool) (𝓔 : Finset (Finset ι)) (S' : Strip ι) (t' : ι → Bool)
    (rep : Finset ι → ι) (prt : ι → Finset ι) : Prop where
  part : S.IsPartition 𝓔
  rep_mem : ∀ L ∈ 𝓔, rep L ∈ L
  prt_mem : ∀ i ∈ S.α, prt i ∈ 𝓔 ∧ i ∈ prt i
  labels : S'.labels = 𝓔.image rep
  fold : Fold S S' fun i ↦ rep (prt i)
  bits : ∀ L ∈ 𝓔, (t' (rep L) = true ↔ tOdd t L)

/-- Two members of a partition with a common label are equal. -/
theorem eq_of_mem {S : Strip ι} {𝓔 : Finset (Finset ι)} (h : S.IsPartition 𝓔) {L L' : Finset ι}
    (hL : L ∈ 𝓔) (hL' : L' ∈ 𝓔) {i : ι} (hi : i ∈ L) (hi' : i ∈ L') : L = L' := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.disj L hL L' hL' hne) hi hi'

namespace Quot

variable {S S' : Strip ι} {t t' : ι → Bool} {𝓔 : Finset (Finset ι)} {rep : Finset ι → ι}
  {prt : ι → Finset ι}

theorem mem_α (h : Quot S t 𝓔 S' t' rep prt) {L : Finset ι} (hL : L ∈ 𝓔) {i : ι} (hi : i ∈ L) :
    i ∈ S.α := S.mem_labels.mp ((h.part.block L hL).subset hi)

theorem prt_eq (h : Quot S t 𝓔 S' t' rep prt) {L : Finset ι} (hL : L ∈ 𝓔) {i : ι} (hi : i ∈ L) :
    prt i = L :=
  eq_of_mem h.part (h.prt_mem i (h.mem_α hL hi)).1 hL (h.prt_mem i (h.mem_α hL hi)).2 hi

theorem rep_inj (h : Quot S t 𝓔 S' t' rep prt) : Set.InjOn rep (𝓔 : Set (Finset ι)) :=
  fun L hL L' hL' he ↦ eq_of_mem h.part hL hL' (h.rep_mem L hL) (he ▸ h.rep_mem L' hL')

theorem len_eq (h : Quot S t 𝓔 S' t' rep prt) : S'.len = 𝓔.card := by
  rw [← S'.card_labels, h.labels, Finset.card_image_of_injOn h.rep_inj]

theorem pull_eq (h : Quot S t 𝓔 S' t' rep prt) (W : Finset ι) :
    pull S (fun i ↦ rep (prt i)) W = s8Union (𝓔.filter fun L ↦ rep L ∈ W) := by
  ext i
  rw [mem_pull, mem_s8Union]
  constructor
  · rintro ⟨hi, hW⟩
    exact ⟨prt i, Finset.mem_filter.mpr ⟨(h.prt_mem i hi).1, hW⟩, (h.prt_mem i hi).2⟩
  · rintro ⟨L, hL, hi⟩
    obtain ⟨hL, hW⟩ := Finset.mem_filter.mp hL
    refine ⟨h.mem_α hL hi, ?_⟩
    rw [h.prt_eq hL hi]
    exact hW

/-- The members of `𝓔` over a set `W` of labels of the compressed strip correspond to the
elements of `W`. -/
theorem image_filter (h : Quot S t 𝓔 S' t' rep prt) {W : Finset ι} (hW : W ⊆ S'.labels) :
    (𝓔.filter fun L ↦ rep L ∈ W).image rep = W := by
  ext r
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨L, ⟨-, hL⟩, rfl⟩
    exact hL
  · intro hr
    have h1 := hW hr
    rw [h.labels, Finset.mem_image] at h1
    obtain ⟨L, hL, rfl⟩ := h1
    exact ⟨L, ⟨hL, hr⟩, rfl⟩

theorem card_filter (h : Quot S t 𝓔 S' t' rep prt) {W : Finset ι} (hW : W ⊆ S'.labels) :
    (𝓔.filter fun L ↦ rep L ∈ W).card = W.card := by
  rw [← Finset.card_image_of_injOn (h.rep_inj.mono (Finset.coe_subset.mpr
    (Finset.filter_subset _ _))), h.image_filter hW]

/-- The bits of the compressed strip add up to those of `S`. -/
theorem tOdd_pull (h : Quot S t 𝓔 S' t' rep prt) (hJoin : S8JoinStatement) {W : Finset ι}
    (hW : W ⊆ S'.labels) : tOdd t (pull S (fun i ↦ rep (prt i)) W) ↔ tOdd t' W := by
  rw [h.pull_eq W, (hJoin ι S 𝓔 _ t h.part (Finset.filter_subset _ _)).2.2.1]
  unfold tOdd
  have h1 : ((𝓔.filter fun L ↦ rep L ∈ W).filter fun L ↦ tOdd t L).image rep =
      W.filter fun i ↦ t' i = true := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨L, ⟨⟨hL, hr⟩, ht⟩, rfl⟩
      exact ⟨hr, (h.bits L hL).mpr ht⟩
    · rintro ⟨hr, ht⟩
      have h1 := hW hr
      rw [h.labels, Finset.mem_image] at h1
      obtain ⟨L, hL, rfl⟩ := h1
      exact ⟨L, ⟨⟨hL, hr⟩, (h.bits L hL).mp ht⟩, rfl⟩
  rw [← h1, Finset.card_image_of_injOn (h.rep_inj.mono (Finset.coe_subset.mpr
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))]
  rfl

theorem tOdd_labels (h : Quot S t 𝓔 S' t' rep prt) (hJoin : S8JoinStatement) :
    tOdd t S.labels ↔ tOdd t' S'.labels := by
  rw [← h.tOdd_pull hJoin (Finset.Subset.refl _)]
  have : pull S (fun i ↦ rep (prt i)) S'.labels = S.labels := by
    ext i
    rw [mem_pull, S'.mem_labels, S.mem_labels]
    exact ⟨fun k ↦ k.1, fun k ↦ ⟨k, h.fold.maps i k⟩⟩
  rw [this]

/-- The preimage of one label is a member of `𝓔`. -/
theorem pull_singleton (h : Quot S t 𝓔 S' t' rep prt) {r : ι} (hr : r ∈ S'.labels) :
    pull S (fun i ↦ rep (prt i)) {r} ∈ 𝓔 := by
  rw [h.labels, Finset.mem_image] at hr
  obtain ⟨L, hL, rfl⟩ := hr
  have : pull S (fun i ↦ rep (prt i)) {rep L} = L := by
    ext i
    rw [mem_pull, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, he⟩
      have := h.rep_inj (h.prt_mem i hi).1 hL he
      rw [← this]
      exact (h.prt_mem i hi).2
    · intro hi
      exact ⟨h.mem_α hL hi, by rw [h.prt_eq hL hi]⟩
  rw [this]
  exact hL

theorem pull_compound (h : Quot S t 𝓔 S' t' rep prt) {W : Finset ι} (hW : W ⊆ S'.labels)
    (h2 : 2 ≤ W.card) : S8Compound 𝓔 (pull S (fun i ↦ rep (prt i)) W) :=
  ⟨_, Finset.filter_subset _ _, by rw [h.card_filter hW]; exact h2, h.pull_eq W⟩

end Quot

/-- The union of at least two members of a partition is not a member. -/
theorem not_mem_of_compound {S : Strip ι} {𝓔 : Finset (Finset ι)} (h : S.IsPartition 𝓔)
    {L : Finset ι} (hL : S8Compound 𝓔 L) : L ∉ 𝓔 := by
  rintro hmem
  obtain ⟨𝒲, h𝒲, h2, rfl⟩ := hL
  have key : ∀ e ∈ 𝒲, e = s8Union 𝒲 := by
    intro e he
    obtain ⟨x, hx⟩ := (h.block e (h𝒲 he)).nonempty
    exact eq_of_mem h (h𝒲 he) hmem hx (mem_s8Union.mpr ⟨e, he, hx⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  exact hab ((key a ha).trans (key b hb).symm)

/-! ## From an obstruction to a coarser partition -/

/-- The blocks of an obstruction and the remaining single labels. -/
def fullPart (S' : Strip ι) (𝒲 : Finset (Finset ι)) : Finset (Finset ι) :=
  𝒲 ∪ (S'.labels.filter fun r ↦ ∀ J ∈ 𝒲, r ∉ J).image fun r ↦ {r}

theorem mem_fullPart {S' : Strip ι} {𝒲 : Finset (Finset ι)} {P : Finset ι} :
    P ∈ fullPart S' 𝒲 ↔ P ∈ 𝒲 ∨ ∃ r ∈ S'.α, (∀ J ∈ 𝒲, r ∉ J) ∧ P = {r} := by
  simp only [fullPart, Finset.mem_union, Finset.mem_image, Finset.mem_filter, S'.mem_labels]
  constructor
  · rintro (h | ⟨r, ⟨h1, h2⟩, rfl⟩)
    · exact .inl h
    · exact .inr ⟨r, h1, h2, rfl⟩
  · rintro (h | ⟨r, h1, h2, rfl⟩)
    · exact .inl h
    · exact .inr ⟨r, ⟨h1, h2⟩, rfl⟩

theorem isPartition_fullPart {S' : Strip ι} {𝒲 : Finset (Finset ι)}
    (hb : ∀ J ∈ 𝒲, S'.IsBlock J)
    (hd : ∀ J ∈ 𝒲, ∀ J' ∈ 𝒲, J ≠ J' → Disjoint J J') : S'.IsPartition (fullPart S' 𝒲) where
  block P hP := by
    rcases mem_fullPart.mp hP with h | ⟨r, hr, -, rfl⟩
    · exact hb P h
    · exact isBlock_singleton hr
  disj P hP P' hP' hne := by
    rcases mem_fullPart.mp hP with h | ⟨r, hr, h, rfl⟩ <;>
      rcases mem_fullPart.mp hP' with h' | ⟨r', hr', h', rfl⟩
    · exact hd P h P' h' hne
    · exact Finset.disjoint_singleton_right.mpr (h' P h)
    · exact Finset.disjoint_singleton_left.mpr (h P' h')
    · exact Finset.disjoint_singleton.mpr fun he ↦ hne (by rw [he])
  cover := by
    ext i
    rw [mem_s8Union, S'.mem_labels]
    constructor
    · rintro ⟨P, hP, hi⟩
      rcases mem_fullPart.mp hP with h | ⟨r, hr, -, rfl⟩
      · exact S'.mem_labels.mp ((hb P h).subset hi)
      · rwa [Finset.mem_singleton.mp hi]
    · intro hi
      by_cases h : ∀ J ∈ 𝒲, i ∉ J
      · exact ⟨{i}, mem_fullPart.mpr (.inr ⟨i, hi, h, rfl⟩), Finset.mem_singleton_self i⟩
      · push Not at h
        obtain ⟨J, hJ, hiJ⟩ := h
        exact ⟨J, mem_fullPart.mpr (.inl hJ), hiJ⟩

theorem const_fullPart {S' : Strip ι} {𝒲 : Finset (Finset ι)} {s : ι → Bool}
    (h0 : ∀ J ∈ 𝒲, ∀ i ∈ J, s i = false) :
    ∀ P ∈ fullPart S' 𝒲, ∀ i ∈ P, ∀ i' ∈ P, s i = s i' := by
  intro P hP i hi i' hi'
  rcases mem_fullPart.mp hP with h | ⟨r, -, -, rfl⟩
  · rw [h0 P h i hi, h0 P h i' hi']
  · rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hi']

/-- An obstruction of the compressed strip gives a coarser partition of `S`. -/
theorem isCoarse_of_obstruction (hPos : S8PosStatement) (hJoin : S8JoinStatement)
    {S S' : Strip ι} {t t' : ι → Bool} {𝓔 : Finset (Finset ι)} {rep : Finset ι → ι}
    {prt : ι → Finset ι} (h : Quot S t 𝓔 S' t' rep prt) (hlen : 1 ≤ S'.len) {c c' e e' : Bool}
    {𝒲 : Finset (Finset ι)} {sα sβ : ι → Bool} (ho : S'.IsObstruction t' c c' e e' 𝒲 sα sβ) :
    ∃ 𝓛, S.IsCoarse t c c' e e' 𝓔 𝓛 := by
  set φ : ι → ι := fun i ↦ rep (prt i) with hφ
  have hQ : S'.IsPartition (fullPart S' 𝒲) :=
    isPartition_fullPart (fun J hJ ↦ (ho.blocks J hJ).1) ho.disjoint
  obtain ⟨hA, hcA⟩ := alt_rowA hPos hQ sα c c' hlen
    (const_fullPart fun J hJ i hi ↦ ((ho.O1 J hJ).2 i hi).1)
    (fun j i i' hi hi' ↦ (ho.O2A j i i' hi hi').imp_left fun ⟨J, hJ, k⟩ ↦
      ⟨J, mem_fullPart.mpr (.inl hJ), k⟩) ho.O3A.1 ho.O3A.2
  obtain ⟨hB, hcB⟩ := alt_rowA hPos (isPartition_swap hQ) sβ e e' (by rwa [S'.len_swap])
    (const_fullPart fun J hJ i hi ↦ ((ho.O1 J hJ).2 i hi).2)
    (fun j i i' hi hi' ↦ (ho.O2B j i i' hi hi').imp_left fun ⟨J, hJ, k⟩ ↦
      ⟨J, mem_fullPart.mpr (.inl hJ), k⟩) ho.O3B.1 ho.O3B.2
  replace hB : ∀ P ∈ fullPart S' 𝒲, ∀ i ∈ P,
      (sβ i = true ↔ Odd (e.toNat + S'.posB (fullPart S' 𝒲) P)) := hB
  have hcard : ((fullPart S' 𝒲).image (pull S φ)).card = (fullPart S' 𝒲).card :=
    Finset.card_image_of_injOn (h.fold.injOn_pull hQ)
  have hL : S.IsPartition ((fullPart S' 𝒲).image (pull S φ)) := h.fold.isPartition hQ
  have hblk : ∀ J ∈ 𝒲, S8Compound 𝓔 (pull S φ J) := fun J hJ ↦
    h.pull_compound (ho.blocks J hJ).1.subset (ho.blocks J hJ).2
  refine ⟨(fullPart S' 𝒲).image (pull S φ), hL, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hL
    rcases mem_fullPart.mp hP with hP | ⟨r, hr, -, rfl⟩
    · exact .inr (hblk P hP)
    · exact .inl (h.pull_singleton (S'.mem_labels.mpr hr))
  · intro L hL hc
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hL
    rw [h.fold.posA_pull hQ hP, h.fold.posB_pull hQ hP]
    rcases mem_fullPart.mp hP with hP' | ⟨r, hr, -, rfl⟩
    · obtain ⟨i, hi⟩ := (ho.blocks P hP').1.nonempty
      obtain ⟨h1, h2⟩ := ho.O1 P hP'
      have h3 := hA P hP i hi
      have h4 := hB P hP i hi
      rw [(h2 i hi).1] at h3
      rw [(h2 i hi).2] at h4
      refine ⟨(h.tOdd_pull hJoin (ho.blocks P hP').1.subset).mpr h1, ?_, ?_⟩
      · rw [← Nat.not_odd_iff_even, ← h3]; simp
      · rw [← Nat.not_odd_iff_even, ← h4]; simp
    · exact absurd (h.pull_singleton (S'.mem_labels.mpr hr)) (not_mem_of_compound h.part hc)
  · intro L hL he
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hL
    rw [h.fold.posA_pull hQ hP, h.fold.posB_pull hQ hP]
    rcases mem_fullPart.mp hP with hP' | ⟨r, hr, hout, rfl⟩
    · exact absurd he (not_mem_of_compound h.part (hblk P hP'))
    · have h1 : tOdd t (pull S φ {r}) ↔ t' r = true := by
        rw [h.tOdd_pull hJoin (Finset.singleton_subset_iff.mpr (S'.mem_labels.mpr hr)),
          tOdd_singleton]
      have h2 := ho.O4 r hr hout
      have h3 := hA _ hP r (Finset.mem_singleton_self r)
      have h4 := hB _ hP r (Finset.mem_singleton_self r)
      rw [h1, add_assoc, add_comm 1, Nat.odd_add_one, Nat.odd_add, ← Nat.not_odd_iff_even, ← h3,
        ← h4]
      revert h2
      cases sα r <;> cases sβ r <;> cases t' r <;> simp
  · rw [hcard]; exact hcA
  · rw [hcard]; exact hcB

/-! ## The compressed strip -/

/-- The compressed strip `S / 𝓔`, and Lemma 5.2 for it. -/
theorem exists_quot (hComp : CompressStatement) {S : Strip ι} {t : ι → Bool}
    {𝓔 : Finset (Finset ι)} (hE : S.IsPartition 𝓔) (h2 : 2 ≤ 𝓔.card)
    (hC : ∀ L ∈ 𝓔, 2 ≤ L.card → S.CProp t L) :
    ∃ S' t' rep prt, Quot S t 𝓔 S' t' rep prt ∧
      ∀ c c' e e', S'.HasPM t' (S'.endSet c c' e e') → S.HasPM t (S.endSet c c' e e') := by
  have hne : ∀ L ∈ 𝓔, L.Nonempty := fun L hL ↦ (hE.block L hL).nonempty
  obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝓔.card)
  obtain ⟨i₀, -⟩ := hne L₀ hL₀
  have hrep : ∃ rep : Finset ι → ι, ∀ L ∈ 𝓔, rep L ∈ L := by
    refine Classical.skolem (p := fun L r ↦ L ∈ 𝓔 → r ∈ L).mp fun L ↦ ?_
    by_cases hL : L ∈ 𝓔
    · obtain ⟨r, hr⟩ := hne L hL
      exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨i₀, fun k ↦ absurd k hL⟩
  have hprt : ∃ prt : ι → Finset ι, ∀ i, i ∈ S.α → prt i ∈ 𝓔 ∧ i ∈ prt i := by
    refine Classical.skolem (p := fun i L ↦ i ∈ S.α → L ∈ 𝓔 ∧ i ∈ L).mp fun i ↦ ?_
    by_cases hi : i ∈ S.α
    · obtain ⟨L, hL, hiL⟩ := mem_s8Union.mp (by rw [hE.cover, S.mem_labels]; exact hi)
      exact ⟨L, fun _ ↦ ⟨hL, hiL⟩⟩
    · exact ⟨∅, fun k ↦ absurd k hi⟩
  obtain ⟨rep, hrep⟩ := hrep
  obtain ⟨prt, hprt⟩ := hprt
  have hmα : ∀ L ∈ 𝓔, ∀ i ∈ L, i ∈ S.α := fun L hL i hi ↦
    S.mem_labels.mp ((hE.block L hL).subset hi)
  have hprt_eq : ∀ L ∈ 𝓔, ∀ i ∈ L, prt i = L := fun L hL i hi ↦
    eq_of_mem hE (hprt i (hmα L hL i hi)).1 hL (hprt i (hmα L hL i hi)).2 hi
  set 𝒥 : Finset (Finset ι) := 𝓔.filter fun L ↦ 2 ≤ L.card with h𝒥
  have hJ : ∀ L, L ∈ 𝒥 ↔ L ∈ 𝓔 ∧ 2 ≤ L.card := fun L ↦ Finset.mem_filter
  -- a member with one label lies outside the blocks
  have hsingle : ∀ L ∈ 𝓔, ¬ 2 ≤ L.card → L = {rep L} ∧ ∀ J ∈ 𝒥, rep L ∉ J := by
    intro L hL hc
    refine ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨hrep L hL, fun x hx ↦
      Finset.card_le_one.mp (by omega) x hx _ (hrep L hL)⟩, ?_⟩
    · intro J hJ' hr
      have h1 := eq_of_mem hE hL ((hJ J).mp hJ').1 (hrep L hL) hr
      exact hc (h1 ▸ ((hJ J).mp hJ').2)
  have hlab : S.compLabels 𝒥 rep = 𝓔.image rep := by
    ext i
    simp only [Strip.compLabels, Finset.mem_filter, Finset.mem_image, S.mem_labels]
    constructor
    · rintro ⟨hi, hout | ⟨J, hJ', rfl⟩⟩
      · obtain ⟨h1, h3⟩ := hprt i hi
        refine ⟨prt i, h1, ?_⟩
        by_cases hc : 2 ≤ (prt i).card
        · exact absurd h3 (hout _ ((hJ _).mpr ⟨h1, hc⟩))
        · have h4 := (hsingle _ h1 hc).1
          rw [h4] at h3
          exact (Finset.mem_singleton.mp h3).symm
      · exact ⟨J, ((hJ J).mp hJ').1, rfl⟩
    · rintro ⟨L, hL, rfl⟩
      refine ⟨hmα L hL _ (hrep L hL), ?_⟩
      by_cases hc : 2 ≤ L.card
      · exact .inr ⟨L, (hJ L).mpr ⟨hL, hc⟩, rfl⟩
      · exact .inl (hsingle L hL hc).2
  have hsub : S.compLabels 𝒥 rep ⊆ S.labels := Finset.filter_subset _ _
  have hmem' : ∀ r, r ∈ (S.restrict (S.compLabels 𝒥 rep)).α ↔ ∃ L ∈ 𝓔, rep L = r := by
    intro r
    rw [← Strip.mem_labels, S.labels_restrict_of_subset hsub, hlab, Finset.mem_image]
  have hrα : ∀ i ∈ S.α, rep (prt i) ∈ S.α ∧ rep (prt i) ∈ S.compLabels 𝒥 rep := by
    intro i hi
    have h1 := (hprt i hi).1
    refine ⟨hmα _ h1 _ (hrep _ h1), ?_⟩
    rw [hlab]; exact Finset.mem_image_of_mem _ h1
  have hfold : Fold S (S.restrict (S.compLabels 𝒥 rep)) fun i ↦ rep (prt i) := by
    refine ⟨fun i hi ↦ (hmem' _).mpr ⟨_, (hprt i hi).1, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨L, hL, rfl⟩ := (hmem' r).mp hr
      exact hmα L hL _ (hrep L hL)
    · intro r hr
      obtain ⟨L, hL, rfl⟩ := (hmem' r).mp hr
      simp only [hprt_eq L hL _ (hrep L hL)]
    · intro i hi j hj hlt
      obtain ⟨a1, a2⟩ := hrα i hi
      obtain ⟨b1, b2⟩ := hrα j hj
      rw [S.rkA_restrict_lt_iff a1 b1 a2 b2] at hlt
      obtain ⟨hi1, hi2⟩ := hprt i hi
      obtain ⟨hj1, hj2⟩ := hprt j hj
      have hij : prt i ≠ prt j := fun he ↦ by rw [he] at hlt; exact lt_irrefl _ hlt
      obtain ⟨p, q, hb⟩ := hE.block _ hi1
      obtain ⟨p', q', hb'⟩ := hE.block _ hj1
      have h1 := hb.rkA_lt hi2
      have h3 := hb'.le_rkA hj2
      have h4 := hb.le_rkA (hrep _ hi1)
      have h5 := hb'.rkA_lt (hrep _ hj1)
      rcases hb.disjoint_A hb' (hE.disj _ hi1 _ hj1 hij) with h | h <;> omega
    · intro i hi j hj hlt
      obtain ⟨a1, a2⟩ := hrα i hi
      obtain ⟨b1, b2⟩ := hrα j hj
      rw [S.rkB_restrict_lt_iff a1 b1 a2 b2] at hlt
      obtain ⟨hi1, hi2⟩ := hprt i hi
      obtain ⟨hj1, hj2⟩ := hprt j hj
      have hij : prt i ≠ prt j := fun he ↦ by rw [he] at hlt; exact lt_irrefl _ hlt
      obtain ⟨p, q, hb⟩ := hE.block _ hi1
      obtain ⟨p', q', hb'⟩ := hE.block _ hj1
      have h1 := hb.rkB_lt hi2
      have h3 := hb'.le_rkB hj2
      have h4 := hb.le_rkB (hrep _ hi1)
      have h5 := hb'.rkB_lt (hrep _ hj1)
      rcases hb.disjoint_B hb' (hE.disj _ hi1 _ hj1 hij) with h | h <;> omega
  have hbits : ∀ L ∈ 𝓔, (Strip.compBits t 𝒥 rep (rep L) = true ↔ tOdd t L) := by
    intro L hL
    unfold Strip.compBits
    by_cases hc : 2 ≤ L.card
    · have hex : ∃ J ∈ 𝒥, rep L = rep J := ⟨L, (hJ L).mpr ⟨hL, hc⟩, rfl⟩
      have h1 : hex.choose = L := by
        obtain ⟨h1, h3⟩ := hex.choose_spec
        have h4 := ((hJ _).mp h1).1
        have h5 := hrep _ h4
        rw [← h3] at h5
        exact eq_of_mem hE h4 hL h5 (hrep L hL)
      simp only [hex, ↓reduceDIte, decide_eq_true_eq]
      rw [h1]
    · obtain ⟨h1, h3⟩ := hsingle L hL hc
      have hex : ¬ ∃ J ∈ 𝒥, rep L = rep J := by
        rintro ⟨J, hJ', he⟩
        exact h3 J hJ' (he ▸ hrep J ((hJ J).mp hJ').1)
      simp only [hex, ↓reduceDIte]
      conv_rhs => rw [h1]
      rw [tOdd_singleton]
  have hnum : 2 ≤ Strip.numEntries 𝒥 S.α := by
    have h1 : (𝓔.filter fun L ↦ ¬ 2 ≤ L.card).card ≤
        (S.α.filter fun a ↦ ∀ J ∈ 𝒥, a ∉ J).length := by
      refine (Finset.card_le_card_of_injOn (t := (S.α.filter fun a ↦ ∀ J ∈ 𝒥, a ∉ J).toFinset)
        rep ?_ ?_).trans (List.toFinset_card_le _)
      · intro L hL
        obtain ⟨hL, hc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
        simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
        exact ⟨hmα L hL _ (hrep L hL), (hsingle L hL hc).2⟩
      · intro L hL L' hL' he
        have hL := (Finset.mem_filter.mp (Finset.mem_coe.mp hL)).1
        have hL' := (Finset.mem_filter.mp (Finset.mem_coe.mp hL')).1
        exact eq_of_mem hE hL hL' (hrep L hL) (he ▸ hrep L' hL')
    have h3 := Finset.card_filter_add_card_filter_not (s := 𝓔) (fun L ↦ 2 ≤ L.card)
    unfold Strip.numEntries
    rw [h𝒥] at h1 ⊢
    omega
  refine ⟨S.restrict (S.compLabels 𝒥 rep), Strip.compBits t 𝒥 rep, rep, prt,
    ⟨hE, hrep, hprt, by rw [S.labels_restrict_of_subset hsub, hlab], hfold, hbits⟩, ?_⟩
  intro c c' e e' hpm
  refine hComp ι S t 𝒥 rep c c' e e' ?_ ?_ hnum ?_ hpm
  · intro J hJ'
    obtain ⟨h1, h3⟩ := (hJ J).mp hJ'
    exact ⟨hE.block J h1, h3, hrep J h1⟩
  · intro J hJ' J' hJ'' hne'
    exact hE.disj J ((hJ J).mp hJ').1 J' ((hJ J').mp hJ'').1 hne'
  · intro J hJ'
    obtain ⟨h1, h3⟩ := (hJ J).mp hJ'
    exact hC J h1 h3

/-! ## The statements -/

/-- **Lemma 4.2 (b)** for the compressed strip `S / 𝓔`, with Lemma 5.2. -/
theorem s8QuotBStatement (hFourB : FourBStatement) (hComp : CompressStatement)
    (hPos : S8PosStatement) (hJoin : S8JoinStatement) : S8QuotBStatement := by
  intro ι _ S t 𝓔 c c' e e' hE h2 hC hb ht hpm
  obtain ⟨S', t', rep, prt, h, hlift⟩ := exists_quot hComp hE h2 hC
  have hlen : 2 ≤ S'.len := by rw [h.len_eq]; exact h2
  obtain ⟨𝒲, sα, sβ, ho⟩ := hFourB ι S' t' c c' e e' hlen hb
    (fun k ↦ ht ((h.tOdd_labels hJoin).mpr k)) (fun k ↦ hpm (hlift _ _ _ _ k))
  exact isCoarse_of_obstruction hPos hJoin h (by omega) ho

/-- **Lemma 4.2 (c)** for the compressed strip `S / 𝓔`, with Lemma 5.2. -/
theorem s8QuotCStatement (hFourC : FourCStatement) (hComp : CompressStatement)
    (hPos : S8PosStatement) (hJoin : S8JoinStatement) : S8QuotCStatement := by
  intro ι _ S t 𝓔 hE h2 hC ht hpm hpm'
  obtain ⟨S', t', rep, prt, h, hlift⟩ := exists_quot hComp hE h2 hC
  have hlen : 2 ≤ S'.len := by rw [h.len_eq]; exact h2
  obtain ⟨𝒲, sα, sβ, ho⟩ := hFourC ι S' t' hlen ((h.tOdd_labels hJoin).mp ht)
    (.inr ⟨fun k ↦ hpm (hlift _ _ _ _ k), fun k ↦ hpm' (hlift _ _ _ _ k)⟩)
  exact isCoarse_of_obstruction hPos hJoin h (by omega) ho

end S8Quo
end SignedPermutationSnarks
end GraphPuzzles
