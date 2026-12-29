module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: the forced display (Lemma 11.6)

Along the sequence of states every `A`-edge is marked at least twice, and the number of marks is
`2n`. So every `A`-edge is marked exactly twice, and it joins labels at distance two along `C_B`.
The triangles on three consecutive labels then show that all bits are equal.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11For

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-! ## Labels by their cyclic `β`-rank -/

theorem len_β (T : Strip ι) : T.β.length = T.len := T.perm.length_eq.symm

/-- The label of `β`-rank `k mod n`. -/
def lab (T : Strip ι) (h : 0 < T.len) (k : ℕ) : ι :=
  T.β[k % T.len]'(by rw [len_β]; exact Nat.mod_lt _ h)

theorem lab_getElem? (h : 0 < T.len) (k : ℕ) : T.β[k % T.len]? = some (lab T h k) :=
  List.getElem?_eq_getElem _

theorem lab_mem (h : 0 < T.len) (k : ℕ) : lab T h k ∈ T.α :=
  Strip.mem_of_getElem?_β (lab_getElem? h k)

theorem rkB_lab (h : 0 < T.len) (k : ℕ) : T.rkB (lab T h k) = k % T.len :=
  Strip.rkB_eq_of_getElem? (lab_getElem? h k)

theorem eq_lab (h : 0 < T.len) {i : ι} (hi : i ∈ T.α) {k : ℕ} (hk : T.rkB i = k % T.len) :
    i = lab T h k :=
  (Strip.rkB_inj hi (lab_mem h k)).mp (by rw [hk, rkB_lab])

theorem nxt_lab (h : 0 < T.len) (k : ℕ) : T.S11nxt true (lab T h k) = lab T h (k + 1) := by
  have h1 : T.β.idxOf (lab T h k) = k % T.len := rkB_lab h k
  change T.β.getD ((T.β.idxOf (lab T h k) + 1) % T.β.length) _ = _
  rw [h1, len_β, Nat.mod_add_mod, List.getD_eq_getElem?_getD, lab_getElem? h, Option.getD_some]

theorem two_lab (h : 0 < T.len) (k : ℕ) : T.S11two (lab T h k) = lab T h (k + 2) := by
  rw [Strip.S11two, nxt_lab, nxt_lab]

/-! ## One label along the sequence of states -/

/-- The bit of a label changes when the index reaches its rank. -/
theorem bit_at {γ : ℕ → ι → Bool} (hc : T.S11Cycle γ) (h : 0 < T.len) {x : ι} (hx : x ∈ T.α) :
    ∀ j < T.len, γ j x = (γ 0 x != decide (0 < T.rkB x ∧ T.rkB x ≤ j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have : ¬ (0 < T.rkB x ∧ T.rkB x ≤ 0) := by omega
    rw [decide_eq_false this, Bool.bne_false]
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    rw [hc.step j _ (lab_getElem? h (j + 1))]
    by_cases hr : T.rkB x = j + 1
    · have : x = lab T h (j + 1) := eq_lab h hx (by rw [hr, Nat.mod_eq_of_lt hj])
      rw [← this, Function.update_self, ih]
      have h1 : ¬ (0 < T.rkB x ∧ T.rkB x ≤ j) := by omega
      have h2 : 0 < T.rkB x ∧ T.rkB x ≤ j + 1 := by omega
      rw [decide_eq_false h1, decide_eq_true h2, Bool.bne_false, Bool.bne_true]
    · have : x ≠ lab T h (j + 1) := by
        intro he
        have := rkB_lab (T := T) h (j + 1)
        rw [← he, Nat.mod_eq_of_lt hj] at this
        exact hr this
      rw [Function.update_of_ne this, ih]
      have : (0 < T.rkB x ∧ T.rkB x ≤ j) ↔ (0 < T.rkB x ∧ T.rkB x ≤ j + 1) := by omega
      rw [decide_eq_decide.mpr this]

theorem bne_aux (a b : Bool) (P Q Z : Prop) [Decidable P] [Decidable Q] :
    ((a != decide P) ≠ (b != decide Q)) ↔ (((P ↔ Q) ↔ Z) ↔ (a ≠ b ↔ Z)) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hZ : Z <;> cases a <;> cases b <;>
    simp [hP, hQ, hZ]

/-- Two labels of ranks `p < q`: the bits differ exactly for the indices in `[p, q)`, or exactly
for the other ones. -/
theorem pair_at {γ : ℕ → ι → Bool} (hc : T.S11Cycle γ) (h : 0 < T.len) {x y : ι} (hx : x ∈ T.α)
    (hy : y ∈ T.α) (hlt : T.rkB x < T.rkB y) :
    (∀ j < T.len, γ j x ≠ γ j y ↔ T.rkB x ≤ j ∧ j < T.rkB y) ∨
      ∀ j < T.len, γ j x ≠ γ j y ↔ ¬ (T.rkB x ≤ j ∧ j < T.rkB y) := by
  have key : ∀ j < T.len, (γ j x ≠ γ j y ↔
      ((T.rkB x ≤ j ∧ j < T.rkB y) ↔ (γ 0 x ≠ γ 0 y ↔ T.rkB x = 0))) := by
    intro j hj
    rw [bit_at hc h hx j hj, bit_at hc h hy j hj]
    have : (T.rkB x ≤ j ∧ j < T.rkB y) ↔
        (((0 < T.rkB x ∧ T.rkB x ≤ j) ↔ (0 < T.rkB y ∧ T.rkB y ≤ j)) ↔ T.rkB x = 0) := by
      omega
    rw [this]
    exact bne_aux _ _ _ _ _
  by_cases hb : γ 0 x ≠ γ 0 y ↔ T.rkB x = 0
  · exact Or.inl fun j hj ↦ by rw [key j hj]; simp only [hb, iff_true]
  · exact Or.inr fun j hj ↦ by rw [key j hj]; simp only [hb, iff_false]

/-- The number of the first `n` states in which the bits of `x` and `y` differ. -/
def cnt (T : Strip ι) (γ : ℕ → ι → Bool) (x y : ι) : ℕ :=
  ((Finset.range T.len).filter fun j ↦ γ j x ≠ γ j y).card

theorem cnt_comm (γ : ℕ → ι → Bool) (x y : ι) : cnt T γ x y = cnt T γ y x := by
  unfold cnt
  congr 1
  exact Finset.filter_congr fun j _ ↦ ne_comm

theorem cnt_pair {γ : ℕ → ι → Bool} (hc : T.S11Cycle γ) (h : 0 < T.len) {x y : ι} (hx : x ∈ T.α)
    (hy : y ∈ T.α) (hlt : T.rkB x < T.rkB y) :
    (cnt T γ x y = T.rkB y - T.rkB x ∧ γ (T.rkB x) x ≠ γ (T.rkB x) y) ∨
      (cnt T γ x y = T.len - (T.rkB y - T.rkB x) ∧ γ (T.rkB y) x ≠ γ (T.rkB y) y) := by
  have hyl := Strip.rkB_lt hy
  have hI : ((Finset.range T.len).filter fun j ↦ T.rkB x ≤ j ∧ j < T.rkB y).card =
      T.rkB y - T.rkB x := by
    rw [← Nat.card_Ico]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rcases pair_at hc h hx hy hlt with hp | hp
  · refine Or.inl ⟨?_, (hp _ (by omega)).mpr ⟨le_rfl, hlt⟩⟩
    rw [← hI, cnt]
    congr 1
    exact Finset.filter_congr fun j hj ↦ hp j (Finset.mem_range.mp hj)
  · refine Or.inr ⟨?_, (hp _ hyl).mpr (by omega)⟩
    have := Finset.card_filter_add_card_filter_not (s := Finset.range T.len)
      (fun j ↦ T.rkB x ≤ j ∧ j < T.rkB y)
    rw [hI, Finset.card_range] at this
    have h2 : cnt T γ x y =
        ((Finset.range T.len).filter fun j ↦ ¬ (T.rkB x ≤ j ∧ j < T.rkB y)).card := by
      rw [cnt]
      congr 1
      exact Finset.filter_congr fun j hj ↦ hp j (Finset.mem_range.mp hj)
    omega

/-- Labels that are not `B`-adjacent differ in at least two of the states; if they differ in
exactly two, then they are two places apart, and they differ in the state of the first one. -/
theorem cnt_spec {γ : ℕ → ι → Bool} (hc : T.S11Cycle γ) (h : 5 ≤ T.len) {x y : ι}
    (hx : x ∈ T.α) (hy : y ∈ T.α) (hne : x ≠ y) (hB : ¬ T.BAdj x y) :
    2 ≤ cnt T γ x y ∧ (cnt T γ x y = 2 →
      (y = T.S11two x ∧ γ (T.rkB x) x ≠ γ (T.rkB x) y) ∨
      (x = T.S11two y ∧ γ (T.rkB y) y ≠ γ (T.rkB y) x)) := by
  have h0 : 0 < T.len := by omega
  wlog hlt : T.rkB x < T.rkB y generalizing x y
  · have h1 : T.rkB x ≠ T.rkB y := fun he ↦ hne ((Strip.rkB_inj hx hy).mp he)
    have := this hy hx hne.symm (fun hb ↦ hB hb.symm) (by omega)
    rw [cnt_comm]
    exact ⟨this.1, fun h2 ↦ (this.2 h2).symm⟩
  have hyl := Strip.rkB_lt hy
  have hxl := Strip.rkB_lt hx
  have d1 : T.rkB y ≠ T.rkB x + 1 := fun he ↦ hB ((Strip.bAdj_iff T).mpr
    ⟨hx, hy, hne, Or.inl (by rw [he, Nat.mod_eq_of_lt (by omega)])⟩)
  have d2 : ¬ (T.rkB x = 0 ∧ T.rkB y + 1 = T.len) := fun he ↦ hB ((Strip.bAdj_iff T).mpr
    ⟨hx, hy, hne, Or.inr (by rw [he.2, Nat.mod_self, he.1])⟩)
  have ex : x = lab T h0 (T.rkB x) := eq_lab h0 hx (Nat.mod_eq_of_lt hxl).symm
  have ey : y = lab T h0 (T.rkB y) := eq_lab h0 hy (Nat.mod_eq_of_lt hyl).symm
  rcases cnt_pair hc h0 hx hy hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨by omega, fun h3 ↦ Or.inl ⟨?_, h2⟩⟩
    have e : T.S11two x = lab T h0 (T.rkB x + 2) := (congrArg _ ex).trans (two_lab h0 _)
    rw [e]
    exact eq_lab h0 hy (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · refine ⟨by omega, fun h3 ↦ Or.inr ⟨?_, h2.symm⟩⟩
    have e : T.S11two y = lab T h0 (T.rkB y + 2) := (congrArg _ ey).trans (two_lab h0 _)
    rw [e]
    refine eq_lab h0 hx ?_
    have : T.rkB y + 2 = T.rkB x + T.len := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hxl]

/-! ## Counting the marks -/

theorem neg_false (γ : ι → Bool) (i : ι) :
    T.S11neg γ (false, i) = true ↔ γ i ≠ γ (T.S11nxt false i) := by
  simp [Strip.S11neg]

theorem numNeg_false (γ : ι → Bool) :
    T.S11numNeg false γ = (T.labels.filter fun i ↦ γ i ≠ γ (T.S11nxt false i)).card := by
  symm
  refine Finset.card_bij (fun i _ ↦ (false, i)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    simp only [Strip.S11marks, Strip.S11edges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, and_true]
    exact ⟨hi.1, (neg_false γ i).mpr hi.2⟩
  · intro i _ j _ hij
    exact (Prod.mk.inj hij).2
  · rintro ⟨b, i⟩ hi
    simp only [Strip.S11marks, Strip.S11edges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hi
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hi
    exact ⟨i, Finset.mem_filter.mpr ⟨h1, (neg_false γ i).mp h2⟩, rfl⟩

/-- Two marked `B`-edges of a state are equal. -/
theorem mark_unique {γ : ι → Bool} (h1 : T.S11numNeg true γ = 1) {i j : ι} (hi : i ∈ T.α)
    (hj : j ∈ T.α) (mi : T.S11neg γ (true, i) = true) (mj : T.S11neg γ (true, j) = true) :
    i = j := by
  have hm : ∀ k ∈ T.α, T.S11neg γ (true, k) = true →
      (true, k) ∈ (T.S11marks γ).filter fun e ↦ e.1 = true := by
    intro k hk mk
    simp only [Strip.S11marks, Strip.S11edges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, and_true]
    exact ⟨T.mem_labels.mpr hk, mk⟩
  exact (Prod.mk.inj (Finset.card_le_one.mp h1.le _ (hm i hi mi) _ (hm j hj mj))).2

theorem numNeg_state (hF : S11FewStatement) (hG : T.S11Geo) {γ : ι → Bool} (h : T.S11IsState γ) :
    T.S11numNeg false γ = 2 ∧ T.S11numNeg true γ = 1 := by
  have h3 : (T.S11marks γ).card = 3 := h
  have := (hF ι T hG.odd (by have := hG.five; omega) γ).2.2.2 hG.breaks (by omega)
  exact ⟨this.1, this.2.1⟩

/-- Every `A`-edge is marked in exactly two of the first `n` states. -/
theorem cnt_eq_two (hF : S11FewStatement) (hN : S11NeighbourStatement) (hG : T.S11Geo)
    {γ : ℕ → ι → Bool} (hc : T.S11Cycle γ) :
    ∀ i ∈ T.α, cnt T γ i (T.S11nxt false i) = 2 := by
  have hle : ∀ i ∈ T.labels, 2 ≤ cnt T γ i (T.S11nxt false i) := by
    intro i hi
    have hi := T.mem_labels.mp hi
    obtain ⟨h1, h2, -⟩ := hN ι T hG.five hG.simple i hi
    have h1 := h1 false
    exact (cnt_spec hc hG.five hi h1.1 h1.2.2.2.2.1.symm
      (h2 _ ((h1.2.2.2.2.2.2.2 _).mpr (Or.inl rfl)))).1
  have hsum : ∑ i ∈ T.labels, 2 = ∑ i ∈ T.labels, cnt T γ i (T.S11nxt false i) := by
    have e1 : ∑ i ∈ T.labels, cnt T γ i (T.S11nxt false i) =
        ∑ j ∈ Finset.range T.len, T.S11numNeg false (γ j) := by
      simp only [cnt, numNeg_false, Finset.card_filter]
      exact Finset.sum_comm
    rw [e1, Finset.sum_congr rfl fun j _ ↦ (numNeg_state hF hG (hc.state j)).1,
      Finset.sum_const, Finset.sum_const, Strip.card_labels, Finset.card_range]
  intro i hi
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum i (T.mem_labels.mpr hi)).symm

/-! ## The `A`-edges -/

/-- An `A`-edge joins labels two places apart and is marked in the state of the first one. -/
theorem edge_spec (hF : S11FewStatement) (hN : S11NeighbourStatement) (hG : T.S11Geo)
    {γ : ℕ → ι → Bool} (hc : T.S11Cycle γ) {i j : ι} (hij : T.AAdj i j) :
    (j = T.S11two i ∧ γ (T.rkB i) i ≠ γ (T.rkB i) j) ∨
      (i = T.S11two j ∧ γ (T.rkB j) j ≠ γ (T.rkB j) i) := by
  have hi : i ∈ T.α := hij.1
  have hj : j ∈ T.α := hij.2.1
  obtain ⟨h1, h2, -⟩ := hN ι T hG.five hG.simple i hi
  have h1 := h1 false
  refine (cnt_spec hc hG.five hi hj hij.ne (h2 _ hij)).2 ?_
  rcases (h1.2.2.2.2.2.2.2 j).mp hij with rfl | rfl
  · exact cnt_eq_two hF hN hG hc i hi
  · have := cnt_eq_two hF hN hG hc _ hj
    rwa [h1.2.2.1, cnt_comm] at this

theorem two_inj (h : 0 < T.len) {i j : ι} (hi : i ∈ T.α) (hj : j ∈ T.α)
    (hij : T.S11two i = T.S11two j) : i = j := by
  have hil := Strip.rkB_lt hi
  have hjl := Strip.rkB_lt hj
  rw [eq_lab h hi (Nat.mod_eq_of_lt hil).symm, eq_lab h hj (Nat.mod_eq_of_lt hjl).symm,
    two_lab, two_lab] at hij
  have := congrArg T.rkB hij
  rw [rkB_lab, rkB_lab] at this
  have := Nat.ModEq.add_right_cancel' 2 this
  exact (Strip.rkB_inj hi hj).mp (Nat.ModEq.eq_of_lt_of_lt this hil hjl)

theorem two_ne (h : 5 ≤ T.len) {i : ι} (hi : i ∈ T.α) : T.S11two (T.S11two i) ≠ i := by
  have h0 : 0 < T.len := by omega
  have hil := Strip.rkB_lt hi
  intro he
  rw [eq_lab h0 hi (Nat.mod_eq_of_lt hil).symm, two_lab, two_lab] at he
  have := congrArg T.rkB he
  rw [rkB_lab, rkB_lab, Nat.mod_eq_of_lt hil] at this
  rcases Nat.lt_or_ge (T.rkB i + 2 + 2) T.len with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this
    omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- The sequence of states may be started at any multiple of `n`. -/
theorem cycle_shift {γ : ℕ → ι → Bool} (hc : T.S11Cycle γ) (m : ℕ) :
    T.S11Cycle fun j ↦ γ (j + T.len * m) where
  state j := hc.state _
  mark j i hi := hc.mark _ i (by rwa [Nat.add_mul_mod_self_left])
  step j i hi := by
    have := hc.step (j + T.len * m) i
      (by rwa [show j + T.len * m + 1 = j + 1 + T.len * m by omega, Nat.add_mul_mod_self_left])
    rwa [show j + T.len * m + 1 = j + 1 + T.len * m by omega] at this

/-- **Lemma 11.6**, the `A`-edges. -/
theorem s11TwoStepStatement (hF : S11FewStatement) (hN : S11NeighbourStatement) :
    S11TwoStepStatement := by
  intro ι _ T γ hG hc
  have h0 : 0 < T.len := by have := hG.five; omega
  have hA : ∀ i ∈ T.α, T.AAdj i (T.S11two i) := by
    intro i hi
    obtain ⟨h1, -, -⟩ := hN ι T hG.five hG.simple i hi
    have h1 := h1 false
    have a1 : T.AAdj i (T.S11nxt false i) := (h1.2.2.2.2.2.2.2 _).mpr (Or.inl rfl)
    have a2 : T.AAdj i (T.S11prv false i) := (h1.2.2.2.2.2.2.2 _).mpr (Or.inr rfl)
    rcases edge_spec hF hN hG hc a1 with h | h
    · exact h.1 ▸ a1
    rcases edge_spec hF hN hG hc a2 with h' | h'
    · exact h'.1 ▸ a2
    exact absurd (two_inj h0 h1.1 h1.2.1 (h.1.symm.trans h'.1)) h1.2.2.2.2.2.2.1
  refine ⟨⟨hA, fun i j hij ↦ (edge_spec hF hN hG hc hij).imp And.left And.left⟩, ?_⟩
  intro j i hi
  obtain ⟨hi, hr⟩ := (Strip.getElem?_β_iff T).mp hi
  rcases edge_spec hF hN hG (cycle_shift hc (j / T.len)) (hA i hi) with h | h
  · have := h.2
    rwa [hr, Nat.mod_add_div] at this
  · exact absurd h.1.symm (two_ne hG.five hi)

/-! ## The bits -/

/-- **Lemma 11.6.** -/
theorem s11ForcedStatement (hC : S11CycleStatement) (hF : S11FewStatement)
    (hN : S11NeighbourStatement) (hB : S9BreakBitStatement) : S11ForcedStatement := by
  intro ι _ T hG hL hS
  classical
  have h0 : 0 < T.len := by have := hG.five; omega
  obtain ⟨γ, hc⟩ := hC ι T hG hL hS
  obtain ⟨h2, hm⟩ := s11TwoStepStatement hF hN ι T γ hG hc
  have hbr := (hB ι T hG.odd).1
  -- consecutive `B`-edges have the same sign
  have step : ∀ k, (T.bitR (lab T h0 k) = T.bitR (lab T h0 (k + 1)) ↔
      T.bitR (lab T h0 (k + 1)) = T.bitR (lab T h0 (k + 2))) := by
    intro k
    have m1 := hc.mark k _ (lab_getElem? h0 k)
    have m2 : ¬ T.S11neg (γ k) (true, lab T h0 (k + 1)) = true := by
      intro m2
      have := mark_unique (numNeg_state hF hG (hc.state k)).2 (lab_mem h0 k) (lab_mem h0 (k + 1))
        m1 m2
      have h3 := (hN ι T hG.five hG.simple _ (lab_mem h0 k)).1 true
      rw [nxt_lab] at h3
      exact h3.2.2.2.2.1 this.symm
    have m3 := hm k _ (lab_getElem? h0 k)
    rw [two_lab] at m3
    simp only [Strip.S11neg, nxt_lab, Bool.true_and] at m1 m2
    revert m1 m2 m3
    generalize T.bitR (lab T h0 k) = a
    generalize T.bitR (lab T h0 (k + 1)) = b
    generalize T.bitR (lab T h0 (k + 2)) = c
    generalize γ k (lab T h0 k) = x
    generalize γ k (lab T h0 (k + 1)) = y
    generalize γ k (lab T h0 (k + 2)) = z
    revert a b c x y z
    decide
  have all0 : ∀ k, (T.bitR (lab T h0 k) = T.bitR (lab T h0 (k + 1)) ↔
      T.bitR (lab T h0 0) = T.bitR (lab T h0 1)) := by
    intro k
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact (step k).symm.trans ih
  have brk : ∀ k < T.len, (T.IsBreakAt k ↔ T.bitR (lab T h0 k) = T.bitR (lab T h0 (k + 1))) := by
    intro k hk
    have := hbr _ (lab_mem h0 k)
    rw [rkB_lab, Nat.mod_eq_of_lt hk] at this
    rw [this, ← nxt_lab h0 k]
    rfl
  -- there is a break
  have hex : ∃ k < T.len, T.IsBreakAt k := by
    by_contra hno
    have : T.breaks = 0 := by
      rw [Strip.breaks, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun k hk hb ↦ hno ⟨k, Finset.mem_range.mp hk, hb⟩
    have := hG.breaks
    omega
  obtain ⟨k, hk, hb⟩ := hex
  have h01 := (all0 k).mp ((brk k hk).mp hb)
  have hcon : ∀ k, T.bitR (lab T h0 k) = T.bitR (lab T h0 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ((all0 k).mpr h01).symm.trans ih
  refine ⟨h2, ?_, ?_⟩
  · intro i hi j hj
    rw [eq_lab h0 hi (Nat.mod_eq_of_lt (Strip.rkB_lt hi)).symm,
      eq_lab h0 hj (Nat.mod_eq_of_lt (Strip.rkB_lt hj)).symm, hcon, hcon (T.rkB j)]
  · rw [Strip.breaks, Finset.filter_true_of_mem, Finset.card_range]
    exact fun k hk ↦ (brk k (Finset.mem_range.mp hk)).mpr ((all0 k).mpr h01)

end S11For
end SignedPermutationSnarks
end GraphPuzzles
