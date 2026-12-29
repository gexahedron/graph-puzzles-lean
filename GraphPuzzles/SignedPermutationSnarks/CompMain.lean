module

public import GraphPuzzles.SignedPermutationSnarks.CompGlue

@[expose] public section

/-!
# Lemma 5.2: compressing blocks in a matching graph
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Comp

variable {ι : Type} [DecidableEq ι]

/-! ### The matching of the compressed strip -/

/-- The neighbour of `u r` on the spoke path. -/
def tgtA (T : Strip ι) (t : ι → Bool) (r : ℕ) : MV ι :=
  match T.α[r]? with
  | some i => if t i = true then .w i else .v (T.rkB i)
  | none => .v 0

/-- The neighbour of `v r` on the spoke path. -/
def tgtB (T : Strip ι) (t : ι → Bool) (r : ℕ) : MV ι :=
  match T.β[r]? with
  | some i => if t i = true then .w i else .u (T.rkA i)
  | none => .u 0

theorem getElem?_idxOf' {l : List ι} {i : ι} (h : i ∈ l) : l[l.idxOf i]? = some i := by
  rw [List.getElem?_eq_some_iff]
  exact ⟨List.idxOf_lt_length_iff.mpr h, List.getElem_idxOf _⟩

theorem tgtA_rk (T : Strip ι) (t : ι → Bool) {i : ι} (h : i ∈ T.α) :
    tgtA T t (T.rkA i) = if t i = true then .w i else .v (T.rkB i) := by
  simp only [tgtA, Strip.rkA, getElem?_idxOf' h]

theorem tgtB_rk (T : Strip ι) (t : ι → Bool) {i : ι} (h : i ∈ T.α) :
    tgtB T t (T.rkB i) = if t i = true then .w i else .u (T.rkA i) := by
  simp only [tgtB, Strip.rkB, getElem?_idxOf' (T.perm.mem_iff.mp h)]

theorem adj_u {T : Strip ι} {t : ι → Bool} {r : ℕ} {y : MV ι} (h : T.MAdj t (.u r) y) :
    (r + 1 < T.len ∧ y = .u (r + 1)) ∨ (∃ s, r = s + 1 ∧ y = .u s) ∨ y = tgtA T t r := by
  rcases h with h | h
  · cases h with
    | rowA j hj => exact .inl ⟨hj, rfl⟩
    | spoke i hi ht => exact .inr (.inr (by simp [tgtA_rk T t hi, ht]))
    | spokeA i hi ht => exact .inr (.inr (by simp [tgtA_rk T t hi, ht]))
  · cases h with
    | rowA j hj => exact .inr (.inl ⟨j, rfl, rfl⟩)

theorem adj_v {T : Strip ι} {t : ι → Bool} {r : ℕ} {y : MV ι} (h : T.MAdj t (.v r) y) :
    (r + 1 < T.len ∧ y = .v (r + 1)) ∨ (∃ s, r = s + 1 ∧ y = .v s) ∨ y = tgtB T t r := by
  rcases h with h | h
  · cases h with
    | rowB j hj => exact .inl ⟨hj, rfl⟩
  · cases h with
    | rowB j hj => exact .inr (.inl ⟨j, rfl, rfl⟩)
    | spoke i hi ht => exact .inr (.inr (by simp [tgtB_rk T t hi, ht]))
    | spokeB i hi ht => exact .inr (.inr (by simp [tgtB_rk T t hi, ht]))

theorem adj_w {T : Strip ι} {t : ι → Bool} {i : ι} {y : MV ι} (h : T.MAdj t (.w i) y) :
    y = .u (T.rkA i) ∨ y = .v (T.rkB i) := by
  rcases h with h | h
  · cases h with
    | spokeB i hi ht => exact .inr rfl
  · cases h with
    | spokeA i hi ht => exact .inl rfl

/-- The row edges of a perfect matching of `H(T, t) - Q`, and the parity at every label. -/
theorem rows_of_hasPM (T : Strip ι) (t : ι → Bool) {c c' e e' : Bool} (h2 : 2 ≤ T.len)
    (hpm : T.HasPM t (T.endSet c c' e e')) :
    ∃ LA LB : ℕ → Prop, RowMatch T.α.length c c' LA ∧ RowMatch T.β.length e e' LB ∧
      ∀ i ∈ T.α, (t i = true ↔ ¬ ((Pre c LA (T.rkA i) ∨ Post T.α.length c' LA (T.rkA i)) ↔
        (Pre e LB (T.rkB i) ∨ Post T.β.length e' LB (T.rkB i)))) := by
  obtain ⟨f, hf⟩ := hpm
  have hββ : T.β.length = T.len := beta_length T
  have hl : T.α.length = T.len := rfl
  have q1 : ∀ r, MV.u r ∈ T.endSet c c' e e' ↔
      (r = 0 ∧ c = true) ∨ (r = T.len - 1 ∧ c' = true) := by simp [Strip.endSet]
  have q2 : ∀ r, MV.v r ∈ T.endSet c c' e e' ↔
      (r = 0 ∧ e = true) ∨ (r = T.len - 1 ∧ e' = true) := by simp [Strip.endSet]
  have q3 : ∀ i, MV.w i ∉ T.endSet c c' e e' := by simp [Strip.endSet]
  obtain ⟨LA, hA, hA'⟩ := rowMatch_of (n := T.α.length) (c := c) (c' := c') h2 MV.u
    (fun r s h ↦ MV.u.inj h) (T.endSet c c' e e') f (tgtA T t)
    (by rw [q1]; have : ¬ 0 = T.len - 1 := by omega
        simp [this])
    (by rw [q1, hl]; have : ¬ T.len - 1 = 0 := by omega
        simp [this])
    (fun r ↦ (q1 r).mp) (fun r hr hq ↦ ⟨(hf _ ⟨hr, hq⟩).1.2, (hf _ ⟨hr, hq⟩).2.2⟩)
    (fun r s ↦ by unfold tgtA; split <;> [split_ifs; skip] <;> simp)
    (fun r hr hq ↦ adj_u (hf _ ⟨hr, hq⟩).2.1)
  obtain ⟨LB, hB, hB'⟩ := rowMatch_of (n := T.β.length) (c := e) (c' := e') (hββ ▸ h2) MV.v
    (fun r s h ↦ MV.v.inj h) (T.endSet c c' e e') f (tgtB T t)
    (by rw [q2]; have : ¬ 0 = T.len - 1 := by omega
        simp [this])
    (by rw [q2, hββ]; have : ¬ T.len - 1 = 0 := by omega
        simp [this])
    (fun r h ↦ by rw [hββ]; exact (q2 r).mp h)
    (fun r hr hq ↦ by rw [hββ] at hr; exact ⟨(hf _ ⟨hr, hq⟩).1.2, (hf _ ⟨hr, hq⟩).2.2⟩)
    (fun r s ↦ by unfold tgtB; split <;> [split_ifs; skip] <;> simp)
    (fun r hr hq ↦ by rw [hββ] at hr ⊢; exact adj_v (hf _ ⟨hr, hq⟩).2.1)
  refine ⟨LA, LB, hA, hB, fun i hi ↦ ?_⟩
  have hrA : T.rkA i < T.len := List.idxOf_lt_length_iff.mpr hi
  have hrB : T.rkB i < T.len := hββ ▸ List.idxOf_lt_length_iff.mpr (T.perm.mem_iff.mp hi)
  rw [hA' _ hrA, hB' _ (hββ ▸ hrB), tgtA_rk T t hi, tgtB_rk T t hi, not_iff_not]
  cases ht : t i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_not]
    constructor
    · rintro ⟨h3, h4⟩
      have := hf _ ⟨hrA, h3⟩
      rw [h4] at this
      exact ⟨this.1.2, this.2.2⟩
    · rintro ⟨h3, h4⟩
      have := hf _ ⟨hrB, h3⟩
      rw [h4] at this
      exact ⟨this.1.2, this.2.2⟩
  | true =>
    simp only [↓reduceIte, true_iff]
    obtain ⟨h3, h4, h5⟩ := hf (.w i) ⟨⟨hi, ht⟩, q3 i⟩
    intro h
    rcases adj_w h4 with h6 | h6
    · rw [h6] at h3 h5
      have := (h.mp ⟨h3.2, h5⟩)
      have h7 := (hf _ ⟨hrB, this.1⟩).2.2
      rw [this.2, h6] at h7
      cases h7
    · rw [h6] at h3 h5
      have := (h.mpr ⟨h3.2, h5⟩)
      have h7 := (hf _ ⟨hrA, this.1⟩).2.2
      rw [this.2, h6] at h7
      cases h7

/-! ### The pieces -/

open Classical in
/-- The block represented by the label `i` of the compressed strip, or `{i}`. -/
noncomputable def piece (𝒥 : Finset (Finset ι)) (rep : Finset ι → ι) (i : ι) : Finset ι :=
  if h : ∃ J ∈ 𝒥, i = rep J then h.choose else {i}

theorem compBits_eq (t : ι → Bool) (𝒥 : Finset (Finset ι)) (rep : Finset ι → ι) (i : ι) :
    Strip.compBits t 𝒥 rep i = true ↔ Strip.tOdd t (piece 𝒥 rep i) := by
  unfold Strip.compBits piece
  by_cases h : ∃ J ∈ 𝒥, i = rep J
  · simp only [h, ↓reduceDIte, decide_eq_true_eq]
  · simp only [h, ↓reduceDIte, Strip.tOdd, Finset.filter_singleton]
    cases ht : t i <;> simp

theorem piece_rep {𝒥 : Finset (Finset ι)} {rep : Finset ι → ι} (hrep : ∀ J ∈ 𝒥, rep J ∈ J)
    (hd : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J') {J : Finset ι} (hJ : J ∈ 𝒥) :
    piece 𝒥 rep (rep J) = J := by
  have h : ∃ J' ∈ 𝒥, rep J = rep J' := ⟨J, hJ, rfl⟩
  simp only [piece, h, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := h.choose_spec
  by_contra hne
  exact Finset.disjoint_left.mp (hd _ h1 _ hJ hne) (hrep _ h1) (h2 ▸ hrep _ hJ)

theorem piece_out {𝒥 : Finset (Finset ι)} {rep : Finset ι → ι} (hrep : ∀ J ∈ 𝒥, rep J ∈ J)
    {i : ι} (hi : ∀ J ∈ 𝒥, i ∉ J) : piece 𝒥 rep i = {i} := by
  have h : ¬ ∃ J ∈ 𝒥, i = rep J := by
    rintro ⟨J, hJ, rfl⟩
    exact hi J hJ (hrep J hJ)
  simp only [piece, h, ↓reduceDIte]

theorem singleton_isBlockAt (T : Strip ι) {i : ι} (hi : i ∈ T.α) :
    T.IsBlockAt {i} (T.rkA i) (T.rkB i) := by
  have hi' := T.perm.mem_iff.mp hi
  have h1 := List.idxOf_lt_length_iff.mpr hi
  have h2 := List.idxOf_lt_length_iff.mpr hi'
  have key : ∀ l : List ι, i ∈ l → ((l.drop (l.idxOf i)).take 1).toFinset = {i} := by
    intro l hl
    have h := List.idxOf_lt_length_iff.mpr hl
    rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, List.getElem_idxOf]
    rfl
  refine ⟨Finset.singleton_nonempty i, ?_, ?_, key _ hi, key _ hi'⟩
  · rw [Finset.card_singleton]; exact h1
  · rw [Finset.card_singleton, ← beta_length T]; exact h2

/-- The number of entries is at most the length of the compressed strip. -/
theorem numEntries_le (T : Strip ι) {𝒥 : Finset (Finset ι)} {rep : Finset ι → ι}
    (hrep : ∀ J ∈ 𝒥, rep J ∈ J) (hJT : ∀ J ∈ 𝒥, J ⊆ T.labels)
    (hd : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J') :
    Strip.numEntries 𝒥 T.α ≤ (T.restrict (T.compLabels 𝒥 rep)).len := by
  have hinj : Set.InjOn rep (𝒥 : Set (Finset ι)) := by
    intro J hJ J' hJ' h
    by_contra hne
    exact Finset.disjoint_left.mp (hd J hJ J' hJ' hne) (hrep J hJ) (h ▸ hrep J' hJ')
  have h1 : (T.α.filter fun a ↦ ∀ J ∈ 𝒥, a ∉ J).toFinset.card =
      (T.α.filter fun a ↦ ∀ J ∈ 𝒥, a ∉ J).length :=
    List.toFinset_card_of_nodup (T.nodup.filter _)
  have h2 : Disjoint (T.α.filter fun a ↦ ∀ J ∈ 𝒥, a ∉ J).toFinset (𝒥.image rep) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hx'
    rw [List.mem_toFinset, List.mem_filter] at hx
    exact of_decide_eq_true hx.2 J hJ (hrep J hJ)
  rw [Strip.numEntries, ← h1, ← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint h2]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro x hx
  rw [List.mem_toFinset]
  refine List.mem_filter.mpr ?_
  rw [decide_eq_true_eq, Strip.compLabels, Finset.mem_filter, Strip.labels, List.mem_toFinset]
  rcases Finset.mem_union.mp hx with hx | hx
  · rw [List.mem_toFinset, List.mem_filter] at hx
    exact ⟨hx.1, hx.1, .inl (of_decide_eq_true hx.2)⟩
  · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hx
    have := List.mem_toFinset.mp (hJT J hJ (hrep J hJ))
    exact ⟨this, this, .inr ⟨J, hJ, rfl⟩⟩

theorem decide_or_ne (a a' b b' : Prop) [Decidable a] [Decidable a'] [Decidable b]
    [Decidable b'] : (decide a || decide a') ≠ (decide b || decide b') ↔
      ¬ ((a ∨ a') ↔ (b ∨ b')) := by
  by_cases a <;> by_cases a' <;> by_cases b <;> by_cases b' <;> simp [*]

/-- **Lemma 5.2.** -/
theorem compressStatement (hA : FourAStatement) (hB : FourBStatement) (hAlt : AltStatement)
    (hPos : PosStatement) : CompressStatement := by
  classical
  intro ι _ T t 𝒥 rep c c' e e' hJ hd h2 hC hpm
  have hrep : ∀ J ∈ 𝒥, rep J ∈ J := fun J h ↦ (hJ J h).2.2
  have hJT : ∀ J ∈ 𝒥, J ⊆ T.labels := by
    intro J h x hx
    obtain ⟨p, q, hb⟩ := (hJ J h).1
    exact List.mem_toFinset.mpr ((seg_mem T.nodup hb.2.2.2.1 x).mp hx).1
  have hlen := h2.trans (numEntries_le T hrep hJT hd)
  -- the labels of the compressed strip
  have hmem : ∀ i, i ∈ (T.restrict (T.compLabels 𝒥 rep)).α ↔
      i ∈ T.α ∧ ((∀ J ∈ 𝒥, i ∉ J) ∨ ∃ J ∈ 𝒥, i = rep J) := by
    intro i
    rw [mem_alpha_restrict, Strip.compLabels, Finset.mem_filter, Strip.labels, List.mem_toFinset]
    tauto
  obtain ⟨LA, LB, hLA, hLB, hpar⟩ := rows_of_hasPM _ _ hlen hpm
  clear hpm
  -- the pieces are blocks
  have hblock : ∀ i ∈ (T.restrict (T.compLabels 𝒥 rep)).α,
      ∃ p q, T.IsBlockAt (piece 𝒥 rep i) p q := by
    intro i hi
    obtain ⟨hi, h | ⟨J, h, rfl⟩⟩ := (hmem i).mp hi
    · rw [piece_out hrep h]
      exact ⟨_, _, singleton_isBlockAt T hi⟩
    · rw [piece_rep hrep hd h]
      exact (hJ J h).1
  have hself : ∀ i ∈ (T.restrict (T.compLabels 𝒥 rep)).α, i ∈ piece 𝒥 rep i := by
    intro i hi
    obtain ⟨hi, h | ⟨J, h, rfl⟩⟩ := (hmem i).mp hi
    · rw [piece_out hrep h]
      exact Finset.mem_singleton_self i
    · rw [piece_rep hrep hd h]
      exact hrep J h
  have hcover : ∀ x ∈ T.α, ∃ i ∈ (T.restrict (T.compLabels 𝒥 rep)).α, x ∈ piece 𝒥 rep i := by
    intro x hx
    by_cases h : ∀ J ∈ 𝒥, x ∉ J
    · exact ⟨x, (hmem x).mpr ⟨hx, .inl h⟩, by
        rw [piece_out hrep h]; exact Finset.mem_singleton_self x⟩
    · push Not at h
      obtain ⟨J, h, hxJ⟩ := h
      exact ⟨rep J, (hmem _).mpr ⟨List.mem_toFinset.mp (hJT J h (hrep J h)), .inr ⟨J, h, rfl⟩⟩, by
        rw [piece_rep hrep hd h]; exact hxJ⟩
  have hdisj : ∀ i ∈ (T.restrict (T.compLabels 𝒥 rep)).α,
      ∀ i' ∈ (T.restrict (T.compLabels 𝒥 rep)).α, ∀ x, x ∈ piece 𝒥 rep i →
        x ∈ piece 𝒥 rep i' → i = i' := by
    intro i hi i' hi' x hx hx'
    obtain ⟨-, h | ⟨J, h, rfl⟩⟩ := (hmem i).mp hi <;>
      obtain ⟨-, h' | ⟨J', h', rfl⟩⟩ := (hmem i').mp hi'
    · rw [piece_out hrep h, Finset.mem_singleton] at hx
      rw [piece_out hrep h', Finset.mem_singleton] at hx'
      exact hx.symm.trans hx'
    · rw [piece_out hrep h, Finset.mem_singleton] at hx
      rw [piece_rep hrep hd h'] at hx'
      exact absurd (hx ▸ hx') (h J' h')
    · rw [piece_rep hrep hd h] at hx
      rw [piece_out hrep h', Finset.mem_singleton] at hx'
      exact absurd (hx' ▸ hx) (h' J h)
    · rw [piece_rep hrep hd h] at hx
      rw [piece_rep hrep hd h'] at hx'
      by_contra hne
      exact Finset.disjoint_left.mp (hd J h J' h' fun hh ↦ hne (by rw [hh])) hx hx'
  choose! pA pB hAt using hblock
  have hβ : ∀ i, i ∈ (T.restrict (T.compLabels 𝒥 rep)).β →
      i ∈ (T.restrict (T.compLabels 𝒥 rep)).α := fun i ↦
    (T.restrict (T.compLabels 𝒥 rep)).perm.mem_iff.mpr
  have HA : Pieces T.α (T.restrict (T.compLabels 𝒥 rep)).α (piece 𝒥 rep) pA :=
    { sub := fun i hi ↦ ((hmem i).mp hi).1
      order := idxOf_filter_lt _ _
      self := hself
      int := fun i hi x hx ↦ by
        rw [seg_mem T.nodup (hAt i hi).2.2.2.1 x]
        exact and_iff_right hx
      le := fun i hi ↦ (hAt i hi).2.1
      cover := hcover
      disj := hdisj
      nodup := T.nodup
      nodup' := (T.restrict (T.compLabels 𝒥 rep)).nodup }
  have HB : Pieces T.β (T.restrict (T.compLabels 𝒥 rep)).β (piece 𝒥 rep) pB :=
    { sub := fun i hi ↦ T.perm.mem_iff.mp ((hmem i).mp (hβ i hi)).1
      order := idxOf_filter_lt _ _
      self := fun i hi ↦ hself i (hβ i hi)
      int := fun i hi x hx ↦ by
        rw [seg_mem (beta_nodup T) (hAt i (hβ i hi)).2.2.2.2 x]
        exact and_iff_right hx
      le := fun i hi ↦ by rw [beta_length T]; exact (hAt i (hβ i hi)).2.2.1
      cover := fun x hx ↦ by
        obtain ⟨i, hi, h⟩ := hcover x (T.perm.mem_iff.mpr hx)
        exact ⟨i, (T.restrict (T.compLabels 𝒥 rep)).perm.mem_iff.mp hi, h⟩
      disj := fun i hi i' hi' ↦ hdisj i (hβ i hi) i' (hβ i' hi')
      nodup := beta_nodup T
      nodup' := beta_nodup _ }
  refine hasPM_of_pieces T _ t (piece 𝒥 rep) pA pB HA HB hLA hLB fun i hi ↦ ?_
  have hp := hpar i hi
  rw [← decide_or_ne, compBits_eq] at hp
  have hat := hAt i hi
  have hna := hLA.not_both ((T.restrict (T.compLabels 𝒥 rep)).rkA i)
  have hnb := hLB.not_both ((T.restrict (T.compLabels 𝒥 rep)).rkB i)
  obtain ⟨hiT, h | ⟨J, h, rfl⟩⟩ := (hmem i).mp hi
  · rw [piece_out hrep h] at hp hat ⊢
    have g1 := (seg_mem T.nodup hat.2.2.2.1 i).mp (Finset.mem_singleton_self i)
    have g2 := (seg_mem (beta_nodup T) hat.2.2.2.2 i).mp (Finset.mem_singleton_self i)
    rw [Finset.card_singleton] at g1 g2
    refine locPM_single hiT (by unfold Strip.rkA; omega) (by unfold Strip.rkB; omega) ?_
    rw [← hp, Strip.tOdd, Finset.filter_singleton]
    cases ht : t i <;> simp
  · rw [piece_rep hrep hd h] at hp hat ⊢
    exact locPM_block hA hB hAlt hPos hat (hJ J h).2.1 (hC J h)
      (by simpa only [decide_eq_true_eq] using hna) (by simpa only [decide_eq_true_eq] using hnb) hp

end Comp
end SignedPermutationSnarks
end GraphPuzzles
