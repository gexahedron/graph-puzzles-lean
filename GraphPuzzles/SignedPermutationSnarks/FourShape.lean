module

public import GraphPuzzles.SignedPermutationSnarks.FourCut

@[expose] public section

/-!
# The claim on costs

Every non-empty set `K` of vertices of the matching graph has cost at least `4`, and the sets of
cost `4` have at most two elements or consist of all vertices of the spoke paths of a block.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Four

/-! ### One circuit -/

lemma pair_le_sum {α : Type} [DecidableEq α] {s : Finset α} (f : α → ℕ) {a b : α} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) : f a + f b ≤ ∑ x ∈ s, f x := by
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.mp hx]; exact hb)

lemma triple_le_sum {α : Type} [DecidableEq α] {s : Finset α} (f : α → ℕ) {a b c : α} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ ∑ x ∈ s, f x := by
  have h1 := pair_le_sum f (s := s.erase c) (Finset.mem_erase.mpr ⟨hac, ha⟩)
    (Finset.mem_erase.mpr ⟨hbc, hb⟩) hab
  have h2 := Finset.sum_erase_add s f hc
  omega

/-- The edge of the circuit that enters the vertex `j`. -/
def rg (m : ℕ) (P : ℕ → Bool) : ℕ → ℕ
  | 0 => (P m ^^ P 0).toNat
  | j + 1 => (P j ^^ P (j + 1)).toNat

lemma rcut_eq (m : ℕ) (P : ℕ → Bool) : rcut m P = ∑ j ∈ Finset.range (m + 1), rg m P j := by
  rw [Finset.sum_range_succ']; rfl

/-- One run of a set that does not contain `m`. -/
lemma rcut_run {m : ℕ} {P : ℕ → Bool} (hm : P m = false) (h : ∃ j < m, P j = true) :
    2 ≤ rcut m P ∧ (rcut m P = 2 → ∃ p q, p < q ∧ q ≤ m ∧ ∀ j ≤ m, P j = true ↔ p ≤ j ∧ j < q) := by
  have h' : ∃ j, P j = true := let ⟨j, _, h1⟩ := h; ⟨j, h1⟩
  set p := Nat.find h' with hp
  have hp1 : P p = true := Nat.find_spec h'
  have hp2 : ∀ j < p, P j = false := fun j hj ↦ by simpa using Nat.find_min h' hj
  have hpm : p < m := by
    obtain ⟨j, hj, h1⟩ := h
    exact lt_of_le_of_lt (Nat.find_min' h' h1) hj
  have hq' : ∃ j, p < j ∧ P j = false := ⟨m, hpm, hm⟩
  set q := Nat.find hq' with hq
  have hq1 : p < q ∧ P q = false := Nat.find_spec hq'
  have hqm : q ≤ m := Nat.find_min' hq' ⟨hpm, hm⟩
  have hq2 : ∀ j, p ≤ j → j < q → P j = true := by
    intro j h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact hp1
    · have := Nat.find_min hq' h2
      simp only [not_and, Bool.not_eq_false] at this
      exact this h1
  have gp : rg m P p = 1 := by
    rcases hp0 : p with _ | r
    · rw [hp0] at hp1; simp [rg, hm, hp1]
    · have := hp2 r (by omega)
      rw [hp0] at hp1; simp [rg, this, hp1]
  have gq : rg m P q = 1 := by
    rcases hq0 : q with _ | r
    · omega
    · have h1 := hq2 r (by omega) (by omega)
      have h2 := hq1.2
      rw [hq0] at h2; simp [rg, h1, h2]
  have mp : p ∈ Finset.range (m + 1) := by simp; omega
  have mq : q ∈ Finset.range (m + 1) := by simp; omega
  rw [rcut_eq]
  refine ⟨?_, fun h2 ↦ ⟨p, q, hq1.1, hqm, ?_⟩⟩
  · have := pair_le_sum (rg m P) mp mq (by omega)
    omega
  · have tail : ∀ d, q + d ≤ m → P (q + d) = false := by
      intro d
      induction d with
      | zero => exact fun _ ↦ hq1.2
      | succ d ih =>
        intro hd
        have h3 := ih (by omega)
        by_contra h4
        have h5 : P (q + d + 1) = true := by simpa [Nat.add_assoc] using h4
        have h6 : rg m P (q + d + 1) = 1 := by simp [rg, h3, h5]
        have := triple_le_sum (rg m P) mp mq (c := q + d + 1) (by simp; omega) (by omega)
          (by omega) (by omega)
        omega
    intro j hj
    constructor
    · intro h3
      by_contra h4
      by_cases h5 : p ≤ j
      · have := tail (j - q) (by omega)
        rw [show q + (j - q) = j by omega, h3] at this
        cases this
      · rw [hp2 j (by omega)] at h3; cases h3
    · exact fun h3 ↦ hq2 j h3.1 h3.2

lemma rcut_compl (m : ℕ) (P : ℕ → Bool) : rcut m (fun j ↦ !P j) = rcut m P := by
  unfold rcut
  simp

/-- A set that contains `m` but not the whole circuit. -/
lemma rcut_run' {m : ℕ} {P : ℕ → Bool} (hm : P m = true) (h : ∃ j < m, P j = false) :
    2 ≤ rcut m P := by
  rw [← rcut_compl]
  exact (rcut_run (by simp [hm]) (by simpa using h)).1

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {t : ι → Bool}

/-! ### Blocks from intervals of ranks -/

lemma mem_segA {p l : ℕ} {i : ι} :
    i ∈ (T.segA p l).toFinset ↔ i ∈ T.α ∧ p ≤ T.rkA i ∧ T.rkA i < p + l := by
  simp only [Strip.segA, List.mem_toFinset, List.mem_iff_getElem?, List.getElem?_take,
    List.getElem?_drop]
  constructor
  · rintro ⟨n, h⟩
    split_ifs at h with h1
    obtain ⟨h2, h3⟩ := rkA_of_get h
    exact ⟨List.mem_iff_getElem?.mp h2, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨T.rkA i - p, ?_⟩
    have h4 : T.rkA i - p < l := by omega
    simp only [h4, ↓reduceIte, show p + (T.rkA i - p) = T.rkA i by omega]
    exact getA (List.mem_iff_getElem?.mpr h1)

lemma mem_segB {p l : ℕ} {i : ι} :
    i ∈ (T.segB p l).toFinset ↔ i ∈ T.α ∧ p ≤ T.rkB i ∧ T.rkB i < p + l := by
  simp only [Strip.segB, List.mem_toFinset, List.mem_iff_getElem?, List.getElem?_take,
    List.getElem?_drop]
  constructor
  · rintro ⟨n, h⟩
    split_ifs at h with h1
    obtain ⟨h2, h3⟩ := rkB_of_get h
    exact ⟨List.mem_iff_getElem?.mp h2, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨T.rkB i - p, ?_⟩
    have h4 : T.rkB i - p < l := by omega
    simp only [h4, ↓reduceIte, show p + (T.rkB i - p) = T.rkB i by omega]
    exact getB (List.mem_iff_getElem?.mpr h1)

lemma card_range_filter {m p q : ℕ} (hq : q ≤ m) :
    ∑ j ∈ Finset.range m, (if p ≤ j ∧ j < q then 1 else 0) = q - p := by
  rw [← Finset.card_filter, ← Nat.card_Ico]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

lemma isBlock_of_ranks {J : Finset ι} {p q p' q' : ℕ} (hJ : J ⊆ T.labels) (h1 : p < q)
    (h2 : q ≤ T.len) (h2' : q' ≤ T.len)
    (hA : ∀ i ∈ T.α, i ∈ J ↔ p ≤ T.rkA i ∧ T.rkA i < q)
    (hB : ∀ i ∈ T.α, i ∈ J ↔ p' ≤ T.rkB i ∧ T.rkB i < q') : T.IsBlock J := by
  have mA : ∀ i ∈ J, i ∈ T.α := fun i hi ↦ (memA_iff T i).mp (hJ hi)
  have cA : J.card = q - p := by
    have h3 : J = T.labels.filter fun i ↦ p ≤ T.rkA i ∧ T.rkA i < q := by
      ext i
      simp only [Finset.mem_filter, memA_iff]
      exact ⟨fun h ↦ ⟨mA i h, (hA i (mA i h)).mp h⟩, fun h ↦ (hA i h.1).mpr h.2⟩
    conv_lhs => rw [h3]
    rw [Finset.card_filter, sumA T fun j ↦ if p ≤ j ∧ j < q then 1 else 0, card_range_filter h2]
  have cB : J.card = q' - p' := by
    have h3 : J = T.labels.filter fun i ↦ p' ≤ T.rkB i ∧ T.rkB i < q' := by
      ext i
      simp only [Finset.mem_filter, memA_iff]
      exact ⟨fun h ↦ ⟨mA i h, (hB i (mA i h)).mp h⟩, fun h ↦ (hB i h.1).mpr h.2⟩
    conv_lhs => rw [h3]
    rw [Finset.card_filter, sumB T fun j ↦ if p' ≤ j ∧ j < q' then 1 else 0,
      card_range_filter h2']
  refine ⟨p, p', Finset.card_pos.mp (by omega), by omega, by omega, ?_, ?_⟩
  · ext i
    rw [mem_segA, show p + J.card = q by omega]
    exact ⟨fun h ↦ (hA i h.1).mpr h.2, fun h ↦ ⟨mA i h, (hA i (mA i h)).mp h⟩⟩
  · ext i
    rw [mem_segB, show p' + J.card = q' by omega]
    exact ⟨fun h ↦ (hB i h.1).mpr h.2, fun h ↦ ⟨mA i h, (hB i (mA i h)).mp h⟩⟩

/-! ### The claim -/

/-- `K` consists of all vertices of the spoke paths of the labels of the block `J`. -/
def BlockShape (T : Strip ι) (t : ι → Bool) (K : Finset (MV ι)) (J : Finset ι) : Prop :=
  T.IsBlock J ∧ J ⊆ T.labels ∧ (∀ i ∈ T.α, (MV.u (T.rkA i) ∈ K ↔ i ∈ J) ∧
    (MV.v (T.rkB i) ∈ K ↔ i ∈ J) ∧ (MV.w i ∈ K ↔ i ∈ J ∧ t i = true)) ∧
    ∀ a ∈ K, ∃ i ∈ T.α, a = .u (T.rkA i) ∨ a = .v (T.rkB i) ∨ (t i = true ∧ a = .w i)

lemma sp_pos_uv {K : Finset (MV ι)} {i : ι}
    (h : ¬ (MV.u (T.rkA i) ∈ K ↔ MV.v (T.rkB i) ∈ K)) : 1 ≤ sp T t K i := by
  unfold sp
  by_cases h1 : MV.u (T.rkA i) ∈ K <;> by_cases h2 : MV.v (T.rkB i) ∈ K <;>
    by_cases h3 : MV.w i ∈ K <;> cases t i <;> simp_all

lemma sp_pos_w {K : Finset (MV ι)} {i : ι} (ht : t i = true) (hw : MV.w i ∈ K)
    (h : ¬ (MV.u (T.rkA i) ∈ K ∧ MV.v (T.rkB i) ∈ K)) : 1 ≤ sp T t K i := by
  unfold sp
  by_cases h1 : MV.u (T.rkA i) ∈ K <;> by_cases h2 : MV.v (T.rkB i) ∈ K <;> simp_all

lemma sp_two {K : Finset (MV ι)} {i : ι} (ht : t i = true) (hw : MV.w i ∈ K)
    (h1 : MV.u (T.rkA i) ∉ K) (h2 : MV.v (T.rkB i) ∉ K) : 2 ≤ sp T t K i := by
  simp [sp, ht, hw, h1, h2]

lemma sp_zero {K : Finset (MV ι)} {i : ι} (h : sp T t K i = 0) :
    (MV.u (T.rkA i) ∈ K ↔ MV.v (T.rkB i) ∈ K) ∧
      (t i = true → (MV.w i ∈ K ↔ MV.u (T.rkA i) ∈ K)) := by
  unfold sp at h
  by_cases h1 : MV.u (T.rkA i) ∈ K <;> by_cases h2 : MV.v (T.rkB i) ∈ K <;>
    by_cases h3 : MV.w i ∈ K <;> cases hti : t i <;> simp_all

lemma card_le_two_of {K : Finset (MV ι)} {x y : MV ι} (h : ∀ a ∈ K, a = x ∨ a = y) :
    K.card ≤ 2 :=
  (Finset.card_le_card (t := {x, y}) fun a ha ↦ by simpa using h a ha).trans Finset.card_le_two

/-- The vertices of `K`, by their labels. -/
lemma cases_mem {K : Finset (MV ι)} (hK : K ⊆ Vp T t) (hA : MV.u T.len ∉ K)
    (hB : MV.v T.len ∉ K) {a : MV ι} (ha : a ∈ K) :
    ∃ i ∈ T.α, a = .u (T.rkA i) ∨ a = .v (T.rkB i) ∨ (t i = true ∧ a = .w i) := by
  have h1 := hK ha
  rcases a with j | j | i
  · rw [mem_Vp_u] at h1
    have : j ≠ T.len := fun h ↦ hA (h ▸ ha)
    obtain ⟨i, hi, rfl⟩ := exA T (show j < T.len by omega)
    exact ⟨i, hi, Or.inl rfl⟩
  · rw [mem_Vp_v] at h1
    have : j ≠ T.len := fun h ↦ hB (h ▸ ha)
    obtain ⟨i, hi, rfl⟩ := exB T (show j < T.len by omega)
    exact ⟨i, hi, Or.inr (Or.inl rfl)⟩
  · rw [mem_Vp_w] at h1
    exact ⟨i, h1.1, Or.inr (Or.inr ⟨h1.2, rfl⟩)⟩

/-- **The claim on costs.** -/
theorem cut_shape {K : Finset (MV ι)} (hK : K ⊆ Vp T t) (hne : K.Nonempty)
    (hA : MV.u T.len ∉ K) (hB : MV.v T.len ∉ K) :
    4 ≤ cut T t K ∧ (cut T t K = 4 → K.card ≤ 2 ∨ ∃ J, BlockShape T t K J) := by
  have hone : ∀ i ∈ T.α, sp T t K i ≤ ∑ i ∈ T.labels, sp T t K i := fun i hi ↦
    Finset.single_le_sum (f := sp T t K) (fun _ _ ↦ Nat.zero_le _) ((memA_iff T i).mpr hi)
  have htwo : ∀ i ∈ T.α, ∀ i' ∈ T.α, i ≠ i' →
      sp T t K i + sp T t K i' ≤ ∑ i ∈ T.labels, sp T t K i := fun i hi i' hi' h ↦
    pair_le_sum (sp T t K) ((memA_iff T i).mpr hi) ((memA_iff T i').mpr hi') h
  have hc : cut T t K = rcut T.len (fun j ↦ decide (MV.u j ∈ K)) +
    rcut T.len (fun j ↦ decide (MV.v j ∈ K)) + 2 * ∑ i ∈ T.labels, sp T t K i := rfl
  by_cases rA : ∃ j < T.len, MV.u j ∈ K <;> by_cases rB : ∃ j < T.len, MV.v j ∈ K
  · obtain ⟨a1, a2⟩ := rcut_run (m := T.len) (P := fun j ↦ decide (MV.u j ∈ K)) (by simpa using hA)
      (by simpa using rA)
    obtain ⟨b1, b2⟩ := rcut_run (m := T.len) (P := fun j ↦ decide (MV.v j ∈ K)) (by simpa using hB)
      (by simpa using rB)
    refine ⟨by omega, fun h4 ↦ Or.inr ?_⟩
    obtain ⟨p, q, h1, h2, h3⟩ := a2 (by omega)
    obtain ⟨p', q', -, h2', h3'⟩ := b2 (by omega)
    have hz : ∀ i ∈ T.α, sp T t K i = 0 := fun i hi ↦ by have := hone i hi; omega
    have mJ : ∀ i ∈ T.α, (i ∈ T.labels.filter (fun i ↦ MV.u (T.rkA i) ∈ K) ↔
        MV.u (T.rkA i) ∈ K) := by
      intro i hi; simp [memA_iff, hi]
    refine ⟨T.labels.filter fun i ↦ MV.u (T.rkA i) ∈ K,
      isBlock_of_ranks (Finset.filter_subset _ _) h1 h2 h2' (p' := p') ?_ ?_,
      Finset.filter_subset _ _, ?_, fun a ha ↦ cases_mem hK hA hB ha⟩
    · intro i hi
      rw [mJ i hi, ← h3 _ (rkA_lt hi).le]
      simp
    · intro i hi
      rw [mJ i hi, (sp_zero (hz i hi)).1, ← h3' _ (rkB_lt hi).le]
      simp
    · intro i hi
      rw [mJ i hi]
      refine ⟨Iff.rfl, (sp_zero (hz i hi)).1.symm, fun h ↦ ?_, fun h ↦ ?_⟩
      · have ht := ((mem_Vp_w T t i).mp (hK h)).2
        exact ⟨((sp_zero (hz i hi)).2 ht).mp h, ht⟩
      · exact ((sp_zero (hz i hi)).2 h.2).mpr h.1
  · obtain ⟨a1, -⟩ := rcut_run (m := T.len) (P := fun j ↦ decide (MV.u j ∈ K)) (by simpa using hA)
      (by simpa using rA)
    have nB : ∀ i ∈ T.α, MV.v (T.rkB i) ∉ K := fun i hi h ↦ rB ⟨_, rkB_lt hi, h⟩
    obtain ⟨j, hj, hjK⟩ := rA
    obtain ⟨i, hi, rfl⟩ := exA T hj
    have s1 : 1 ≤ sp T t K i := sp_pos_uv (by simp [hjK, nB i hi])
    have := hone i hi
    refine ⟨by omega, fun h4 ↦ Or.inl (card_le_two_of (x := .u (T.rkA i)) (y := .w i) ?_)⟩
    intro a ha
    obtain ⟨i', hi', h⟩ := cases_mem hK hA hB ha
    have h5 : i' = i := by
      by_contra hne'
      have h6 := htwo i hi i' hi' (Ne.symm hne')
      have h7 : 1 ≤ sp T t K i' := by
        rcases h with rfl | rfl | ⟨h, rfl⟩
        · exact sp_pos_uv (by simp [ha, nB i' hi'])
        · exact absurd ha (nB i' hi')
        · exact sp_pos_w h ha (by simp [nB i' hi'])
      omega
    subst h5
    rcases h with rfl | rfl | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact absurd ha (nB _ hi)
    · exact Or.inr rfl
  · obtain ⟨a1, -⟩ := rcut_run (m := T.len) (P := fun j ↦ decide (MV.v j ∈ K)) (by simpa using hB)
      (by simpa using rB)
    have nA : ∀ i ∈ T.α, MV.u (T.rkA i) ∉ K := fun i hi h ↦ rA ⟨_, rkA_lt hi, h⟩
    obtain ⟨j, hj, hjK⟩ := rB
    obtain ⟨i, hi, rfl⟩ := exB T hj
    have s1 : 1 ≤ sp T t K i := sp_pos_uv (by simp [hjK, nA i hi])
    have := hone i hi
    refine ⟨by omega, fun h4 ↦ Or.inl (card_le_two_of (x := .v (T.rkB i)) (y := .w i) ?_)⟩
    intro a ha
    obtain ⟨i', hi', h⟩ := cases_mem hK hA hB ha
    have h5 : i' = i := by
      by_contra hne'
      have h6 := htwo i hi i' hi' (Ne.symm hne')
      have h7 : 1 ≤ sp T t K i' := by
        rcases h with rfl | rfl | ⟨h, rfl⟩
        · exact absurd ha (nA i' hi')
        · exact sp_pos_uv (by simp [ha, nA i' hi'])
        · exact sp_pos_w h ha (by simp [nA i' hi'])
      omega
    subst h5
    rcases h with rfl | rfl | ⟨-, rfl⟩
    · exact absurd ha (nA _ hi)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have nA : ∀ i ∈ T.α, MV.u (T.rkA i) ∉ K := fun i hi h ↦ rA ⟨_, rkA_lt hi, h⟩
    have nB : ∀ i ∈ T.α, MV.v (T.rkB i) ∉ K := fun i hi h ↦ rB ⟨_, rkB_lt hi, h⟩
    have key : ∀ a ∈ K, ∃ i ∈ T.α, a = .w i ∧ 2 ≤ sp T t K i := by
      intro a ha
      obtain ⟨i, hi, h⟩ := cases_mem hK hA hB ha
      rcases h with rfl | rfl | ⟨h, rfl⟩
      · exact absurd ha (nA _ hi)
      · exact absurd ha (nB _ hi)
      · exact ⟨i, hi, rfl, sp_two h ha (nA i hi) (nB i hi)⟩
    obtain ⟨a, ha⟩ := hne
    obtain ⟨i, hi, rfl, h2⟩ := key a ha
    have := hone i hi
    refine ⟨by omega, fun h4 ↦ Or.inl (card_le_two_of (x := .w i) (y := .w i) fun b hb ↦ ?_)⟩
    obtain ⟨i', hi', rfl, h2'⟩ := key b hb
    by_cases h5 : i = i'
    · simp [h5]
    · have := htwo i hi i' hi' h5
      omega

/-- The claim on costs for a set that contains the vertex `z = u m`. -/
theorem cut_z (hm : 2 ≤ T.len) {K : Finset (MV ι)} (hK : K ⊆ Vp T t)
    (hA : MV.u T.len ∈ K) (hB : MV.v T.len ∉ K) (h0 : MV.v 0 ∉ K) (h1 : MV.v (T.len - 1) ∉ K) :
    2 ≤ cut T t K ∧ (K ≠ {MV.u T.len} → 4 ≤ cut T t K) := by
  have hone : ∀ i ∈ T.α, sp T t K i ≤ ∑ i ∈ T.labels, sp T t K i := fun i hi ↦
    Finset.single_le_sum (f := sp T t K) (fun _ _ ↦ Nat.zero_le _) ((memA_iff T i).mpr hi)
  have hc : cut T t K = rcut T.len (fun j ↦ decide (MV.u j ∈ K)) +
    rcut T.len (fun j ↦ decide (MV.v j ∈ K)) + 2 * ∑ i ∈ T.labels, sp T t K i := rfl
  by_cases rA : ∃ j < T.len, MV.u j ∉ K
  · have a1 := rcut_run' (m := T.len) (P := fun j ↦ decide (MV.u j ∈ K)) (by simpa using hA)
      (by simpa using rA)
    refine ⟨by omega, fun hne ↦ ?_⟩
    by_cases rB : ∃ j < T.len, MV.v j ∈ K
    · have b1 := (rcut_run (m := T.len) (P := fun j ↦ decide (MV.v j ∈ K)) (by simpa using hB)
        (by simpa using rB)).1
      omega
    · have nB : ∀ i ∈ T.α, MV.v (T.rkB i) ∉ K := fun i hi h ↦ rB ⟨_, rkB_lt hi, h⟩
      obtain ⟨a, ha, hae⟩ : ∃ a ∈ K, a ≠ MV.u T.len := by
        by_contra! hcon
        exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hA, hcon⟩)
      have : ∃ i ∈ T.α, 1 ≤ sp T t K i := by
        have h2 := hK ha
        rcases a with j | j | i
        · rw [mem_Vp_u] at h2
          have : j ≠ T.len := fun h ↦ hae (h ▸ rfl)
          obtain ⟨i, hi, rfl⟩ := exA T (show j < T.len by omega)
          exact ⟨i, hi, sp_pos_uv (by simp [ha, nB i hi])⟩
        · rw [mem_Vp_v] at h2
          have : j ≠ T.len := fun h ↦ hB (h ▸ ha)
          exact absurd ⟨j, by omega, ha⟩ rB
        · rw [mem_Vp_w] at h2
          exact ⟨i, h2.1, sp_pos_w h2.2 ha (by simp [nB i h2.1])⟩
      obtain ⟨i, hi, h3⟩ := this
      have := hone i hi
      omega
  · push Not at rA
    obtain ⟨i, hi, hi0⟩ := exB T (show 0 < T.len by omega)
    obtain ⟨i', hi', hi1⟩ := exB T (show T.len - 1 < T.len by omega)
    have hii : i ≠ i' := by rintro rfl; omega
    have s1 : 1 ≤ sp T t K i := sp_pos_uv (by simp [rA _ (rkA_lt hi), hi0, h0])
    have s2 : 1 ≤ sp T t K i' := sp_pos_uv (by simp [rA _ (rkA_lt hi'), hi1, h1])
    have := pair_le_sum (sp T t K) ((memA_iff T i).mpr hi) ((memA_iff T i').mpr hi') hii
    exact ⟨by omega, fun _ ↦ by omega⟩

end Four
end SignedPermutationSnarks
end GraphPuzzles
