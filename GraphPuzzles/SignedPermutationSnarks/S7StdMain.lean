module

public import GraphPuzzles.SignedPermutationSnarks.S7Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: standard replacements (Lemma 7.3)

`BrkPair T i i'` says that `i'` follows `i` in the cyclic second row and that the edge of `C_B`
from `i` to `i'` is a break. The breaks are counted by their first labels. `Short` lists what
the deletion of a block and its replacement by one label have in common.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Std

variable {ι : Type} [DecidableEq ι]

/-! ## Lemma 7.3 (a) -/

theorem s7StandardAStatement (hG : GlueStatement) (hA : EasyAStatement) (hB : EasyBStatement) :
    S7StandardAStatement := by
  intro ι _ T T' I ⟨p, q, h⟩ hlt hR ⟨x, y, hcs, hx, hy⟩
  have hc := h.card_pos
  have h1 := h.leA
  have h2 := h.leB
  obtain ⟨⟨hodd, hpc⟩, r, hr, τ, hτ, rfl⟩ | ⟨⟨heven, hev, hpc⟩, rfl⟩ := hR
  · have hj := hcs.isJump ((h.mem_contract hr τ).mpr (Or.inl rfl))
    rw [h.rkA_contract_self hr, h.rkB_contract_self hr, Strip.contract_ρ_self] at hj
    obtain ⟨x', y', hcs', hx0, hxn, hy0, hyn⟩ := (hG ι T I p q h).1 r τ x y hr hcs
      (hA ι (T.restrict I) τ (by rwa [h.len_restrict]) hpc hτ _ _ _ _ hj)
    exact ⟨x', y', hcs', by rw [hx0, hxn, hx], by rw [hy0, hyn, hy]⟩
  · have hlen := h.len_erase
    have hne : I ≠ T.labels := fun he ↦ by
      have := h.card_eq_len_iff.mpr he
      omega
    obtain ⟨x', y', hcs', hx0, hxn, hy0, hyn⟩ := (hG ι T I p q h).2 x y hne hcs
      ((hB ι (T.restrict I) (by rwa [h.len_restrict])
        (by rw [h.len_restrict]; obtain ⟨m, hm⟩ := heven; omega) hev hpc).1 _ _
        (hcs.x_ne p (by omega)) (hcs.y_ne q (by omega)))
    exact ⟨x', y', hcs', by rw [hx0, hxn, hx], by rw [hy0, hyn, hy]⟩

/-! ## Breaks as pairs of labels -/

/-- The label `i'` follows `i` in the cyclic second row, and this edge of `C_B` is a break. -/
def BrkPair (T : Strip ι) (i i' : ι) : Prop :=
  i ∈ T.α ∧ i' ∈ T.α ∧
    ((T.rkB i + 1 = T.len ∧ T.rkB i' = 0 ∧ T.ρ i = T.ρ i') ∨
     (T.rkB i + 1 = T.rkB i' ∧ T.ρ i ≠ T.ρ i'))

theorem brkPair_iff (T : Strip ι) (k : ℕ) (i i' : ι) :
    (T.β[k]? = some i ∧ T.β[(k + 1) % T.len]? = some i' ∧
      if k + 1 = T.len then T.ρ i = T.ρ i' else T.ρ i ≠ T.ρ i') ↔
    T.rkB i = k ∧ BrkPair T i i' := by
  rw [Strip.getElem?_β_iff, Strip.getElem?_β_iff, BrkPair]
  constructor
  · rintro ⟨⟨hi, rfl⟩, ⟨hi', h⟩, hb⟩
    rw [succ_mod_eq (T.rkB_lt hi)] at h
    refine ⟨rfl, hi, hi', ?_⟩
    split_ifs at h hb with hk
    · exact Or.inl ⟨hk, h, hb⟩
    · exact Or.inr ⟨h.symm, hb⟩
  · rintro ⟨rfl, hi, hi', h⟩
    rw [succ_mod_eq (T.rkB_lt hi)]
    have h2 := T.rkB_lt hi'
    obtain ⟨hk, h0, hb⟩ | ⟨h0, hb⟩ := h
    · simp only [hk, ↓reduceIte]
      exact ⟨⟨hi, trivial⟩, ⟨hi', h0⟩, hb⟩
    · have hk : T.rkB i + 1 ≠ T.len := by omega
      simp only [hk, ↓reduceIte]
      exact ⟨⟨hi, trivial⟩, ⟨hi', h0.symm⟩, hb⟩

theorem isBreakAt_iff (T : Strip ι) (k : ℕ) :
    T.IsBreakAt k ↔ ∃ i i', T.rkB i = k ∧ BrkPair T i i' :=
  exists_congr fun i ↦ exists_congr fun i' ↦ brkPair_iff T k i i'

theorem BrkPair.unique {T : Strip ι} {i i' j : ι} (h : BrkPair T i i') (h' : BrkPair T i j) :
    i' = j := by
  have h1 := T.rkB_lt h.2.1
  have h2 := T.rkB_lt h'.2.1
  refine (T.rkB_inj h.2.1 h'.2.1).mp ?_
  rcases h.2.2 with h3 | h3 <;> rcases h'.2.2 with h4 | h4 <;> omega

/-- A break as an edge, by its two labels. -/
theorem isBreakEdge_iff (T : Strip ι) (i i' : ι) :
    T.IsBreakEdge i i' ↔ BrkPair T i i' ∨ BrkPair T i' i := by
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨a, b, ha, hb, hr⟩ := hk
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [ha] at h1 <;> rw [hb] at h2 <;>
      cases h1 <;> cases h2
    · exact Or.inl ((brkPair_iff T k _ _).mp ⟨ha, hb, hr⟩).2
    · exact Or.inr ((brkPair_iff T k _ _).mp ⟨ha, hb, hr⟩).2
  · rintro (h | h)
    · obtain ⟨h1, h2, h3⟩ := (brkPair_iff T _ _ _).mpr ⟨rfl, h⟩
      exact ⟨_, ⟨_, _, h1, h2, h3⟩, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨h1, h2, h3⟩ := (brkPair_iff T _ _ _).mpr ⟨rfl, h⟩
      exact ⟨_, ⟨_, _, h1, h2, h3⟩, Or.inr ⟨h1, h2⟩⟩

open Classical in
/-- The first labels of the breaks. -/
noncomputable def brkSet (T : Strip ι) : Finset ι := T.labels.filter fun i ↦ ∃ i', BrkPair T i i'

theorem mem_brkSet {T : Strip ι} {i : ι} : i ∈ brkSet T ↔ ∃ i', BrkPair T i i' := by
  classical
  rw [brkSet, Finset.mem_filter, Strip.mem_labels]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.choose_spec.1, h⟩⟩

theorem breaks_eq_card (T : Strip ι) : T.breaks = (brkSet T).card := by
  classical
  rw [Strip.breaks]
  symm
  refine Finset.card_nbij T.rkB (fun i hi ↦ ?_) (fun i hi j hj h ↦ ?_) (fun k hk ↦ ?_)
  · obtain ⟨i', h⟩ := mem_brkSet.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (T.rkB_lt h.1),
      (isBreakAt_iff T _).mpr ⟨i, i', rfl, h⟩⟩
  · obtain ⟨i', hi'⟩ := mem_brkSet.mp hi
    obtain ⟨j', hj'⟩ := mem_brkSet.mp hj
    exact (T.rkB_inj hi'.1 hj'.1).mp h
  · obtain ⟨i, i', hi, h⟩ := (isBreakAt_iff T k).mp (Finset.mem_filter.mp hk).2
    exact ⟨i, mem_brkSet.mpr ⟨i', h⟩, hi⟩

theorem inFootprint_iff {T : Strip ι} {I : Finset ι} {i i' : ι} (h : BrkPair T i i') :
    T.InFootprint I (T.rkB i) ↔ i ∈ I ∨ i' ∈ I := by
  obtain ⟨h1, h2, -⟩ := (brkPair_iff T _ _ _).mpr ⟨rfl, h⟩
  rw [Strip.InFootprint, h1, h2]
  constructor
  · rintro ⟨j, hj, h | h⟩ <;> cases h
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h | h)
    · exact ⟨i, h, Or.inl rfl⟩
    · exact ⟨i', h, Or.inr rfl⟩

/-! ## Lemma 7.3 (b) -/

/-- `T'` arises from `T` by shortening the block `I`, which begins at the `β`-rank `q`, by `d`
places: the other labels keep their order and their ratios. -/
structure Short (T T' : Strip ι) (I : Finset ι) (q d : ℕ) : Prop where
  le : d ≤ I.card
  leB : q + I.card ≤ T.len
  len : T'.len + d = T.len
  out : ∀ i ∈ T.α, i ∉ I → i ∈ T'.α ∧ T'.ρ i = T.ρ i ∧
    ((T.rkB i < q ∧ T'.rkB i = T.rkB i) ∨ (q + I.card ≤ T.rkB i ∧ T'.rkB i + d = T.rkB i))

theorem short_contract {T : Strip ι} {I : Finset ι} {p q : ℕ} (h : T.IsBlockAt I p q) {r : ι}
    (hr : r ∈ I) (τ : ℤˣ) : Short T (T.contract I r τ) I q (I.card - 1) where
  le := Nat.sub_le _ _
  leB := h.leB
  len := by
    have := h.card_pos
    have := h.leB
    rw [h.len_contract hr]
    omega
  out := fun i hi hI ↦ by
    refine ⟨(h.mem_contract hr τ).mpr (Or.inr ⟨hi, hI⟩),
      Strip.contract_ρ_of_ne T I (fun he : i = r ↦ hI (he ▸ hr)) τ, ?_⟩
    rcases h.rkB_of_notMem hi hI with h1 | h1
    · exact Or.inl ⟨h1, h.rkB_contract_of_lt hr τ hi h1⟩
    · refine Or.inr ⟨h1, ?_⟩
      rw [h.rkB_contract_of_le hr τ hi h1]
      omega

theorem short_erase {T : Strip ι} {I : Finset ι} {p q : ℕ} (h : T.IsBlockAt I p q) :
    Short T (T.erase I) I q I.card where
  le := le_rfl
  leB := h.leB
  len := by
    have := h.leB
    rw [h.len_erase]
    omega
  out := fun i hi hI ↦ by
    refine ⟨T.mem_erase_α.mpr ⟨hi, hI⟩, by rw [Strip.erase_ρ], ?_⟩
    rcases h.rkB_of_notMem hi hI with h1 | h1
    · exact Or.inl ⟨h1, h.rkB_erase_of_lt hi h1⟩
    · refine Or.inr ⟨h1, ?_⟩
      rw [h.rkB_erase_of_le hi h1]
      omega

/-- `B`-adjacency by ranks, without remainders. -/
theorem bAdj_iff' (T : Strip ι) (i j : ι) : T.BAdj i j ↔ i ∈ T.α ∧ j ∈ T.α ∧ i ≠ j ∧
    ((T.rkB i + 1 = T.len ∧ T.rkB j = 0) ∨ T.rkB i + 1 = T.rkB j ∨
      (T.rkB j + 1 = T.len ∧ T.rkB i = 0) ∨ T.rkB j + 1 = T.rkB i) := by
  rw [Strip.bAdj_iff]
  refine and_congr_right fun hi ↦ and_congr_right fun hj ↦ and_congr_right fun _ ↦ ?_
  have h1 := T.rkB_lt hi
  have h2 := T.rkB_lt hj
  rw [succ_mod_eq h1, succ_mod_eq h2]
  split_ifs <;> omega

theorem Short.bAdj {T T' : Strip ι} {I : Finset ι} {q d : ℕ} (h : Short T T' I q d)
    {i i' : ι} (hi : i ∉ I) (hi' : i' ∉ I) (ha : T.BAdj i i') : T'.BAdj i i' := by
  obtain ⟨hm, hm', hne, hr⟩ := (bAdj_iff' T i i').mp ha
  obtain ⟨h1, -, h2⟩ := h.out i hm hi
  obtain ⟨h1', -, h2'⟩ := h.out i' hm' hi'
  have := h.len
  have := h.le
  have := h.leB
  have := T.rkB_lt hm
  have := T.rkB_lt hm'
  exact (bAdj_iff' T' i i').mpr ⟨h1, h1', hne, by omega⟩

/-- An edge outside the footprint, in a given direction. -/
theorem Short.brkPair_iff {T T' : Strip ι} {I : Finset ι} {q d : ℕ} (h : Short T T' I q d)
    (h3 : 3 ≤ T'.len) {i i' : ι} (hi : i ∉ I) (hi' : i' ∉ I) (ha : T.BAdj i i') :
    BrkPair T' i i' ↔ BrkPair T i i' := by
  obtain ⟨hm, hm', hne, hr⟩ := (bAdj_iff' T i i').mp ha
  obtain ⟨h1, hρ, h2⟩ := h.out i hm hi
  obtain ⟨h1', hρ', h2'⟩ := h.out i' hm' hi'
  have := h.len
  have := h.le
  have := h.leB
  have := T.rkB_lt hm
  have := T.rkB_lt hm'
  rw [BrkPair, BrkPair, hρ, hρ']
  simp only [hm, hm', h1, h1', true_and]
  have e1 : (T'.rkB i + 1 = T'.len ∧ T'.rkB i' = 0) ↔ (T.rkB i + 1 = T.len ∧ T.rkB i' = 0) := by
    omega
  have e2 : T'.rkB i + 1 = T'.rkB i' ↔ T.rkB i + 1 = T.rkB i' := by omega
  rw [← and_assoc, ← and_assoc, e1, e2]

theorem BrkPair.bAdj {T : Strip ι} {i i' : ι} (h : BrkPair T i i') (h2 : 2 ≤ T.len) :
    T.BAdj i i' := by
  refine (bAdj_iff' T i i').mpr ⟨h.1, h.2.1, ?_, ?_⟩
  · rintro rfl
    rcases h.2.2 with h | h <;> omega
  · rcases h.2.2 with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr (Or.inl h.1)

theorem Short.breaksOutside_le {T T' : Strip ι} {I : Finset ι} {q d : ℕ}
    (h : Short T T' I q d) (h3 : 3 ≤ T'.len) : T.breaksOutside I ≤ T'.breaks := by
  classical
  have := h.len
  rw [breaks_eq_card, Strip.breaksOutside]
  have hsub : ((Finset.range T.len).filter fun k ↦ T.IsBreakAt k ∧ ¬ T.InFootprint I k) ⊆
      (((brkSet T').filter (· ∈ T.α)).image T.rkB) := by
    intro k hk
    obtain ⟨hb, hf⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨i, i', rfl, hp⟩ := (isBreakAt_iff T k).mp hb
    rw [inFootprint_iff hp, not_or] at hf
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_brkSet.mpr ⟨i', ?_⟩, hp.1⟩, rfl⟩
    exact (h.brkPair_iff h3 hf.1 hf.2 (hp.bAdj (by omega))).mpr hp
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))

theorem s7StandardBStatement : S7StandardBStatement := by
  intro ι _ T T' I ⟨p, q, h⟩ hR
  obtain ⟨d, hS, h3⟩ : ∃ d, Short T T' I q d ∧ 3 ≤ T'.len := by
    obtain ⟨hc, r, hr, τ, rfl⟩ | ⟨hc, rfl⟩ := hR
    · exact ⟨_, short_contract h hr τ, by rw [h.len_contract hr]; omega⟩
    · exact ⟨_, short_erase h, by rw [h.len_erase]; omega⟩
  refine ⟨h3, fun i i' hi hi' ha ↦ ⟨hS.bAdj hi hi' ha, ?_⟩, hS.breaksOutside_le h3⟩
  rw [isBreakEdge_iff, isBreakEdge_iff, hS.brkPair_iff h3 hi hi' ha,
    hS.brkPair_iff h3 hi' hi ha.symm]

/-! ## Lemma 7.3 (c) -/

theorem s7StandardCStatement : S7StandardCStatement := by
  intro ι _ T I r τ ⟨p, q, h⟩ hc hr hτ
  have hpos := h.card_pos
  have hS := short_contract h hr τ
  have hlen := hS.len
  have hrk := h.rkB_contract_self hr τ
  have hrρ := T.contract_ρ_self I r τ
  have hrm : r ∈ (T.contract I r τ).α := (h.mem_contract hr τ).mpr (Or.inl rfl)
  have hmem : ∀ i, i ∈ (T.contract I r τ).α → i = r ∨ i ∈ T.α ∧ i ∉ I :=
    fun i ↦ (h.mem_contract hr τ).mp
  generalize T.contract I r τ = T' at *
  obtain ⟨f, hf, hfr⟩ := h.exists_rkB (j := 0) hpos
  obtain ⟨s, hs, hsr⟩ := h.exists_rkB (j := I.card - 1) (by omega)
  -- a break of `T` leaves `I` only from its last label and enters it only at its first label
  have key : ∀ i i', BrkPair T i i' → (i ∈ I → i = s) ∧ (i' ∈ I → i' = f) := by
    intro i i' hb
    have hle := h.leB
    have hin : ¬ (i ∈ I ∧ i' ∈ I) := by
      rintro ⟨hi, hi'⟩
      have := h.le_rkB hi'
      have := h.rkB_lt hi
      rcases hb.2.2 with hb | hb
      · omega
      · exact hb.2 ((hτ i hi).trans (hτ i' hi').symm)
    refine ⟨fun hi ↦ ?_, fun hi' ↦ ?_⟩
    · refine (T.rkB_inj hb.1 (h.mem_α hs)).mp ?_
      have h1 := h.le_rkB hi
      have h2 := h.rkB_lt hi
      by_contra hne
      refine hin ⟨hi, h.mem_iff_B.mpr ⟨hb.2.1, ?_⟩⟩
      rcases hb.2.2 with hb | hb <;> omega
    · refine (T.rkB_inj hb.2.1 (h.mem_α hf)).mp ?_
      have h1 := h.le_rkB hi'
      have h2 := h.rkB_lt hi'
      by_contra hne
      refine hin ⟨h.mem_iff_B.mpr ⟨hb.1, ?_⟩, hi'⟩
      rcases hb.2.2 with hb | hb <;> omega
  -- the edges between two labels outside `I`
  have h3 : 3 ≤ T'.len := by omega
  have oo : ∀ i i', i ∈ T.α → i ∉ I → i' ∈ T.α → i' ∉ I →
      (BrkPair T' i i' ↔ BrkPair T i i') := by
    intro i i' hi hiI hi' hiI'
    obtain ⟨h1, h1ρ, h2⟩ := hS.out i hi hiI
    obtain ⟨h1', h1ρ', h2'⟩ := hS.out i' hi' hiI'
    have := T.rkB_lt hi
    have := T.rkB_lt hi'
    have := h.leB
    rw [BrkPair, BrkPair, h1ρ, h1ρ']
    simp only [hi, hi', h1, h1', true_and]
    have e1 : (T'.rkB i + 1 = T'.len ∧ T'.rkB i' = 0) ↔
        (T.rkB i + 1 = T.len ∧ T.rkB i' = 0) := by omega
    have e2 : T'.rkB i + 1 = T'.rkB i' ↔ T.rkB i + 1 = T.rkB i' := by omega
    rw [← and_assoc, ← and_assoc, e1, e2]
  -- the edge that enters `I`
  have oi : ∀ i, i ∈ T.α → i ∉ I → (BrkPair T' i r ↔ BrkPair T i f) := by
    intro i hi hiI
    obtain ⟨h1, h1ρ, h2⟩ := hS.out i hi hiI
    have := T.rkB_lt hi
    have := h.leB
    rw [BrkPair, BrkPair, h1ρ, hrρ, hτ f hf]
    simp only [hi, h.mem_α hf, h1, hrm, true_and]
    have e1 : (T'.rkB i + 1 = T'.len ∧ T'.rkB r = 0) ↔
        (T.rkB i + 1 = T.len ∧ T.rkB f = 0) := by omega
    have e2 : T'.rkB i + 1 = T'.rkB r ↔ T.rkB i + 1 = T.rkB f := by omega
    rw [← and_assoc, ← and_assoc, e1, e2]
  -- the edge that leaves `I`
  have io : ∀ i', i' ∈ T.α → i' ∉ I → (BrkPair T' r i' ↔ BrkPair T s i') := by
    intro i' hi' hiI'
    obtain ⟨h1', h1ρ', h2'⟩ := hS.out i' hi' hiI'
    have := T.rkB_lt hi'
    have := h.leB
    rw [BrkPair, BrkPair, h1ρ', hrρ, hτ s hs]
    simp only [hi', h.mem_α hs, h1', hrm, true_and]
    have e1 : (T'.rkB r + 1 = T'.len ∧ T'.rkB i' = 0) ↔
        (T.rkB s + 1 = T.len ∧ T.rkB i' = 0) := by omega
    have e2 : T'.rkB r + 1 = T'.rkB i' ↔ T.rkB s + 1 = T.rkB i' := by omega
    rw [← and_assoc, ← and_assoc, e1, e2]
  have hrr : ¬ BrkPair T' r r := fun hb ↦ by rcases hb.2.2 with hb | hb <;> omega
  -- the first labels of the breaks correspond to each other
  have hout : ∀ i, i ∈ T.α → i ∉ I → (i ∈ brkSet T' ↔ i ∈ brkSet T) := by
    intro i hi hiI
    rw [mem_brkSet, mem_brkSet]
    constructor
    · rintro ⟨i', hb⟩
      rcases hmem i' hb.2.1 with rfl | ⟨h1, h2⟩
      · exact ⟨f, (oi i hi hiI).mp hb⟩
      · exact ⟨i', (oo i i' hi hiI h1 h2).mp hb⟩
    · rintro ⟨i', hb⟩
      by_cases h2 : i' ∈ I
      · rw [(key i i' hb).2 h2] at hb
        exact ⟨r, (oi i hi hiI).mpr hb⟩
      · exact ⟨i', (oo i i' hi hiI hb.2.1 h2).mpr hb⟩
  have hin : r ∈ brkSet T' ↔ s ∈ brkSet T := by
    rw [mem_brkSet, mem_brkSet]
    constructor
    · rintro ⟨i', hb⟩
      rcases hmem i' hb.2.1 with rfl | ⟨h1, h2⟩
      · exact absurd hb hrr
      · exact ⟨i', (io i' h1 h2).mp hb⟩
    · rintro ⟨i', hb⟩
      have h2 : i' ∉ I := fun h2 ↦ by
        have := (key s i' hb).2 h2
        subst this
        rcases hb.2.2 with hb | hb
        · have := h.leB
          omega
        · exact hb.2 ((hτ s hs).trans (hτ i' h2).symm)
      exact ⟨i', (io i' hb.2.1 h2).mpr hb⟩
  rw [breaks_eq_card, breaks_eq_card]
  refine Finset.card_nbij' (fun i ↦ if i = r then s else i) (fun i ↦ if i = s then r else i)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · by_cases hir : i = r
    · subst hir
      simpa using hin.mp hi
    · obtain ⟨i', hb⟩ := mem_brkSet.mp hi
      obtain ⟨h1, h2⟩ := (hmem i hb.1).resolve_left hir
      simpa [hir] using (hout i h1 h2).mp hi
  · by_cases his : i = s
    · subst his
      simpa using hin.mpr hi
    · obtain ⟨i', hb⟩ := mem_brkSet.mp hi
      simpa [his] using (hout i hb.1 fun h2 ↦ his ((key i i' hb).1 h2)).mpr hi
  · by_cases hir : i = r
    · simp [hir]
    · obtain ⟨i', hb⟩ := mem_brkSet.mp hi
      have his : i ≠ s := fun he ↦ ((hmem i hb.1).resolve_left hir).2 (he ▸ hs)
      simp [hir, his]
  · by_cases his : i = s
    · simp [his]
    · obtain ⟨i', hb⟩ := mem_brkSet.mp hi
      have hir : i ≠ r := fun he ↦ his ((key i i' hb).1 (he ▸ hr))
      simp [hir, his]

end S7Std
end SignedPermutationSnarks
end GraphPuzzles
