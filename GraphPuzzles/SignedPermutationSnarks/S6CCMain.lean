module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# Two rows of type C

The case "two rows of type C" in the proof of Lemma 6.8 of *Graph Puzzles V.8*
(`S6CCStatement`): one test, which omits the first label of the first row, in a direction of this
row for which `s` is not among its first two labels.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6CC

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {s : ι}

/-- The hypotheses of Lemma 6.8 are kept when the first row is reversed. -/
theorem primCtx_revA (h : T.S6PrimCtx s) : T.revA.S6PrimCtx s where
  isOne := ⟨T.mem_revA_α.mpr h.isOne.mem, h.isOne.one,
    fun i hi ↦ h.isOne.neg i (T.mem_revA_α.mp hi)⟩
  even := by rw [Strip.revA_len]; exact h.even
  four := by rw [Strip.revA_len]; exact h.four
  prim := T.isPrimitive_revA_iff.mpr h.prim

/-- (P1) for the first label of the first row: it is interior in the second row. -/
theorem interior (h : T.S6PrimCtx s) {a : ι} (ha : a ∈ T.α) (h0 : T.rkA a = 0) :
    0 < T.rkB a ∧ T.rkB a + 1 < T.len := by
  have h4 := h.four
  have hlt : T.rkB a < T.len := Strip.rkB_lt ha
  have hcard : (T.labels.erase a).card = T.len - 1 := by
    rw [Finset.card_erase_of_mem (T.mem_labels.mpr ha), Strip.card_labels]
  have hmem : ∀ i, i ∈ T.labels.erase a ↔ i ∈ T.α ∧ 1 ≤ T.rkA i ∧ T.rkA i < T.len := by
    intro i
    rw [Finset.mem_erase, Strip.mem_labels]
    constructor
    · rintro ⟨hne, hi⟩
      have h1 := Strip.rkA_lt hi
      have h2 : T.rkA i ≠ T.rkA a := fun e ↦ hne ((Strip.rkA_inj hi ha).mp e)
      exact ⟨hi, by omega, h1⟩
    · rintro ⟨hi, h1, _⟩
      exact ⟨by rintro rfl; omega, hi⟩
  have hne : (T.labels.erase a).Nonempty := Finset.card_pos.mp (by omega)
  have key : ∀ q q', q' ≤ T.len →
      (∀ i, i ∈ T.labels.erase a ↔ i ∈ T.α ∧ q ≤ T.rkB i ∧ T.rkB i < q') → False := by
    intro q q' hq hB
    have hb := Strip.isBlockAt_of_intervals hne le_rfl hq hmem hB
    rcases h.prim _ hb.isBlock with h1 | h1 <;> omega
  have hrk : ∀ i ∈ T.α, i ≠ a → T.rkB i ≠ T.rkB a := fun i hi hia e ↦
    hia ((Strip.rkB_inj hi ha).mp e)
  constructor
  · by_contra hc
    refine key 1 T.len le_rfl fun i ↦ ?_
    rw [Finset.mem_erase, Strip.mem_labels]
    constructor
    · rintro ⟨hia, hi⟩
      have h1 := Strip.rkB_lt hi
      have h2 := hrk i hi hia
      exact ⟨hi, by omega, h1⟩
    · rintro ⟨hi, h1, _⟩
      exact ⟨by rintro rfl; omega, hi⟩
  · by_contra hc
    refine key 0 (T.len - 1) (by omega) fun i ↦ ?_
    rw [Finset.mem_erase, Strip.mem_labels]
    constructor
    · rintro ⟨hia, hi⟩
      have h1 := Strip.rkB_lt hi
      have h2 := hrk i hi hia
      exact ⟨hi, by omega, by omega⟩
    · rintro ⟨hi, _, h1⟩
      exact ⟨by rintro rfl; omega, hi⟩

/-- The two portions of the second row, both with the preferred values `(1, 1)`, and the costs
`c₃`, `c₄` with `c₃ + c₄ ≤ 2`: either `ζ = 1` everywhere, or the labels with `ζ = 0` have the
ranks `k, …, k' - 1` and the cost is `2`. -/
theorem second_row {a : ι} (ha : a ∈ T.α) {ζ : ι → Bool} {c₃ c₄ : ℕ}
    (h3 : S6SegOK T.β 0 (T.rkB a) true true ζ c₃)
    (h4 : S6SegOK T.β (T.rkB a + 1) T.len true true ζ c₄)
    (h0 : 0 < T.rkB a) (h1 : T.rkB a + 1 < T.len) (hc : c₃ + c₄ ≤ 2) :
    (∀ i ∈ T.α, i ≠ a → ζ i = true) ∨ (c₃ + c₄ = 2 ∧ ∃ k k', k' ≤ T.len ∧
      ∀ i ∈ T.α, (i ≠ a ∧ ζ i = false) ↔ (k ≤ T.rkB i ∧ T.rkB i < k')) := by
  obtain ⟨z3, n3, t3⟩ := (h3 h0).2 rfl
  obtain ⟨z4, n4, t4⟩ := (h4 h1).2 rfl
  have hrk : ∀ i ∈ T.α, i ≠ a → T.rkB i ≠ T.rkB a := fun i hi hia e ↦
    hia ((Strip.rkB_inj hi ha).mp e)
  by_cases e3 : c₃ = 0
  · have f3 : ∀ i ∈ T.α, T.rkB i < T.rkB a → ζ i = true := fun i hi hl ↦
      z3 e3 _ i (Nat.zero_le _) hl (Strip.getElem?_rkB hi)
    by_cases e4 : c₄ = 0
    · left
      intro i hi hia
      rcases Nat.lt_or_gt_of_ne (hrk i hi hia) with hl | hl
      · exact f3 i hi hl
      · exact z4 e4 _ i hl (Strip.rkB_lt hi) (Strip.getElem?_rkB hi)
    · right
      have := n4 e4
      obtain ⟨k, k', hk, _, hk', hz⟩ := t4 (by omega)
      refine ⟨by omega, k, k', hk', fun i hi ↦ ?_⟩
      constructor
      · rintro ⟨hia, hf⟩
        rcases Nat.lt_or_gt_of_ne (hrk i hi hia) with hl | hl
        · rw [f3 i hi hl] at hf; cases hf
        · exact (hz _ i hl (Strip.rkB_lt hi) (Strip.getElem?_rkB hi)).mp (by simp [hf])
      · rintro ⟨h5, h6⟩
        have := (hz _ i (by omega) (Strip.rkB_lt hi) (Strip.getElem?_rkB hi)).mpr ⟨h5, h6⟩
        exact ⟨by rintro rfl; omega, by simpa using this⟩
  · right
    have := n3 e3
    have e4 : c₄ = 0 := by omega
    obtain ⟨k, k', _, _, hk', hz⟩ := t3 (by omega)
    refine ⟨by omega, k, k', by omega, fun i hi ↦ ?_⟩
    constructor
    · rintro ⟨hia, hf⟩
      rcases Nat.lt_or_gt_of_ne (hrk i hi hia) with hl | hl
      · exact (hz _ i (Nat.zero_le _) hl (Strip.getElem?_rkB hi)).mp (by simp [hf])
      · rw [z4 e4 _ i hl (Strip.rkB_lt hi) (Strip.getElem?_rkB hi)] at hf; cases hf
    · rintro ⟨h5, h6⟩
      have := (hz _ i (Nat.zero_le _) (by omega) (Strip.getElem?_rkB hi)).mpr ⟨h5, h6⟩
      exact ⟨by rintro rfl; omega, by simpa using this⟩

/-- A label other than `r` and `s` that disagrees costs `2`. -/
theorem two_le_pay {r i : ι} {ζA ζB : ι → Bool} (hi : i ∈ T.α) (hir : i ≠ r) (his : i ≠ s)
    (hd : ζA i ≠ ζB i) :
    2 + 2 * (ζA s).toNat + 2 * (ζB s).toNat ≤ T.S6pay {r} s ζA ζB := by
  have : 0 < ((T.labels \ {r}).filter fun i ↦ i ≠ s ∧ ζA i ≠ ζB i).card :=
    Finset.card_pos.mpr ⟨i, by
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton, Strip.mem_labels]
      exact ⟨⟨hi, hir⟩, his, hd⟩⟩
  unfold Strip.S6pay
  omega

/-- Two rows of type C, if `s` is not among the first two labels of the first row. -/
theorem ext_of_two_le (hO : S6OmitStatement) (h : T.S6PrimCtx s) (hs : 2 ≤ T.rkA s) :
    T.S6Ext false false := by
  have h4 := h.four
  have hsm := h.isOne.mem
  obtain ⟨a, ha, ha0⟩ := Strip.exists_rkA_eq (T := T) (j := 0) (by omega)
  obtain ⟨b, hb, hb1⟩ := Strip.exists_rkA_eq (T := T) (j := 1) (by omega)
  have has : a ≠ s := by rintro rfl; omega
  have hbs : b ≠ s := by rintro rfl; omega
  have hba : b ≠ a := by rintro rfl; omega
  obtain ⟨hp0, hp1⟩ := interior h ha ha0
  have ha0' : T.α.idxOf a = 0 := ha0
  have hbget : T.α[1]? = some b := hb1 ▸ Strip.getElem?_rkA hb
  rcases hO ι T s a false false false h.isOne h.even h4 ha has (Or.inl ⟨ha0, rfl⟩)
      (Or.inr (Or.inl ⟨hp0, hp1⟩)) (fun h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by
        rw [ha0', hbget]; exact fun e ↦ hbs (Option.some.inj e)⟩)
      (fun h ↦ by cases h) with hE | ⟨ζA, ζB, c₁, c₂, c₃, c₄, hA, hB, hK⟩
  · exact hE
  exfalso
  have hkA : S6kval false false (T.rkA a) T.len = 1 := by simp [S6kval, ha0]
  have hkB : S6kval false (!false) (T.rkB a) T.len = 6 := by simp [S6kval]
  rw [hkA, hkB] at hK
  -- the first row
  have hbf : ζA b = false :=
    hA.next (by rw [ha0']; decide) b (by rw [ha0']; exact hbget)
  have hAa := hA.after
  rw [ha0'] at hAa
  obtain ⟨hc2, hAk⟩ := (hAa (show 0 + 1 < T.len by omega)).1 (by decide)
  -- the second row
  have hBa : S6SegOK T.β (T.rkB a + 1) T.len true true ζB c₄ := by
    have := hB.after
    rw [← T.perm.length_eq] at this
    exact this
  rcases second_row ha hB.before hBa hp0 hp1 (by omega) with hall | ⟨hc, k, k', hk', hZB⟩
  · have := two_le_pay (T := T) (s := s) (ζA := ζA) (ζB := ζB) hb hba hbs
      (by rw [hbf, hall b hb hba]; decide)
    rw [hall s hsm has.symm] at this
    simp only [Bool.toNat_true] at this
    omega
  obtain ⟨g, _, hg, hζA⟩ := hAk (by omega)
  have hpay : T.S6pay {a} s ζA ζB = 0 := by omega
  have hsA : ζA s = false := by
    cases e : ζA s
    · rfl
    · unfold Strip.S6pay at hpay; rw [e] at hpay; simp at hpay
  have hsB : ζB s = false := by
    cases e : ζB s
    · rfl
    · unfold Strip.S6pay at hpay; rw [e] at hpay; simp at hpay
  have hagree : ∀ i ∈ T.α, i ≠ a → ζA i = ζB i := by
    intro i hi hia
    by_cases his : i = s
    · rw [his, hsA, hsB]
    · by_contra hd
      have := two_le_pay (T := T) (s := s) hi hia his hd
      omega
  -- the labels with `ζ = 0` form a block
  let W : Finset ι := T.labels.filter fun i ↦ i ≠ a ∧ ζB i = false
  have hW : ∀ i, i ∈ W ↔ i ∈ T.α ∧ i ≠ a ∧ ζB i = false := fun i ↦ by
    simp only [W, Finset.mem_filter, Strip.mem_labels]
  have hWs : s ∈ W := (hW s).mpr ⟨hsm, has.symm, hsB⟩
  have hWb : b ∈ W := (hW b).mpr ⟨hb, hba, by rw [← hagree b hb hba, hbf]⟩
  have hblock : T.IsBlockAt W 1 k := by
    refine Strip.isBlockAt_of_intervals ⟨s, hWs⟩ hg hk' (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [hW]
      refine and_congr_right fun hi ↦ ?_
      have hra : i ≠ a ↔ 1 ≤ T.rkA i := by
        rw [Ne, ← Strip.rkA_inj hi ha, ha0]; omega
      rw [hra]
      refine and_congr_right fun h1 ↦ ?_
      rw [← hagree i hi (hra.mpr h1), hζA _ i h1 (Strip.rkA_lt hi) (Strip.getElem?_rkA hi)]
      split_ifs with hlt <;> simp [hlt]
    · rw [hW]
      exact and_congr_right fun hi ↦ hZB i hi
  have h2 : 1 < W.card := Finset.one_lt_card.mpr ⟨b, hWb, s, hWs, hbs⟩
  rcases h.prim W hblock.isBlock with h1 | h1
  · omega
  · have haW : a ∈ W := by
      rw [hblock.isBlock.card_eq_len_iff.mp h1]
      exact T.mem_labels.mpr ha
    exact ((hW a).mp haW).2.1 rfl

/-- **Lemma 6.8, two rows of type C.** -/
theorem s6CCStatement (hO : S6OmitStatement) (hS : SymmetryStatement) : S6CCStatement := by
  intro ι _ T s h
  by_cases hs : 2 ≤ T.rkA s
  · exact ext_of_two_le hO h hs
  · have h4 := h.four
    have h1 : T.revA.S6Ext false false := by
      refine ext_of_two_le hO (primCtx_revA h) ?_
      rw [Strip.revA_rkA h.isOne.mem]
      omega
    have h2 := (hS ι T.revA _ _ _ _ h1).2.1
    rw [Strip.revA_revA] at h2
    exact h2

end S6CC
end SignedPermutationSnarks
end GraphPuzzles
