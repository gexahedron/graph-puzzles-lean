module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The word tests and the inequalities of Lemma 4.5

`TestTwoStatement`, `ForcedStatement`, `RulesStatement` and `FirstStatement`, deduced from the
table of second marks (`TableStatement`) and the adjacent test (`AdjStatement`) at the first and
at the last step of the block.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Rules

variable {n : ℕ}

/-- If `j⁺ = k⁻`, the labels `j, k` are at distance two on the second rim. -/
theorem D_of_p_eq_m {F : Frame n} (A : FrameApi F) (hn : 3 ≤ n) {j k : ℕ}
    (h : F.p j = F.m k) : F.D j k = -2 := by
  have h1 := (A.p_iff j (F.p j)).1 (Nat.mod_eq_of_lt (A.p_lt j)).symm
  have h2 := (A.m_iff k (F.p j)).1 (by rw [Nat.mod_eq_of_lt (A.p_lt j), h])
  have h3 := A.D_anti k (F.p j)
  have h4 := A.D_lt j k
  obtain ⟨q, hq, h5⟩ := A.D_chain j (F.p j) k
  rcases hq with rfl | rfl | rfl <;> omega

/-- The displacements between the labels `0, 1, ℓ - 1, ℓ`. -/
structure Disp (F : Frame n) (ℓ : ℕ) : Prop where
  x0 : F.D 0 1 = F.x 0
  xl : F.D (ℓ - 1) ℓ = F.x (ℓ - 1)
  c1 : ∃ q : ℤ, (q = 0 ∨ q = 1 ∨ q = -1) ∧
    F.D 0 (ℓ - 1) = F.x 0 + F.D 1 (ℓ - 1) + 2 * n * q
  c3 : ∃ q : ℤ, (q = 0 ∨ q = 1 ∨ q = -1) ∧
    F.D 0 ℓ = F.D 0 (ℓ - 1) + F.x (ℓ - 1) + 2 * n * q
  c4 : ∃ q : ℤ, (q = 0 ∨ q = 1 ∨ q = -1) ∧ F.D 0 ℓ = F.x 0 + F.D 1 ℓ + 2 * n * q
  ne : F.x 0 ≠ 0 ∧ F.x (ℓ - 1) ≠ 0 ∧ F.D 0 ℓ ≠ 0
  even : F.x 0 % 2 = 0 ∧ F.x (ℓ - 1) % 2 = 0 ∧ F.D 0 ℓ % 2 = 0 ∧ F.D 1 (ℓ - 1) % 2 = 0

theorem disp {F : Frame n} (A : FrameApi F) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hln : ℓ < n) : Disp F ℓ := by
  have e : ℓ - 1 + 1 = ℓ := by omega
  have xl : F.D (ℓ - 1) ℓ = F.x (ℓ - 1) := by rw [Frame.x, e]
  have ne (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) : F.D a b ≠ 0 := fun h ↦ by
    have := (A.D_eq_zero a b).1 h
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this
  refine ⟨rfl, xl, A.D_chain 0 1 (ℓ - 1), ?_, A.D_chain 0 1 ℓ, ⟨?_, ?_, ?_⟩,
    A.D_even _ _, A.D_even _ _, A.D_even _ _, A.D_even _ _⟩
  · rw [← xl]; exact A.D_chain 0 (ℓ - 1) ℓ
  · exact ne 0 1 (by omega) (by omega) (by omega)
  · rw [← xl]; exact ne _ _ (by omega) (by omega) (by omega)
  · exact ne 0 ℓ (by omega) (by omega) (by omega)

/-- The second mark of `B` differs from those of `A` and `Y`, the second mark of `X` from that
of `A`. -/
theorem marks_ne {F : Frame n} (A : FrameApi F) (hn : 3 ≤ n) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hln : ℓ < n) : F.mA ℓ ≠ F.mB ℓ ∧ F.mX ≠ F.mA ℓ ∧ F.mB ℓ ≠ F.mY ℓ := by
  have d := disp A hℓ hln
  have a0 := A.D_anti 0 ℓ
  have a1 := A.D_anti 0 1
  have a2 := A.D_anti (ℓ - 1) ℓ
  have m0 : 0 % n = 0 := Nat.zero_mod n
  have m1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have ml : ℓ % n = ℓ := Nat.mod_eq_of_lt hln
  have ml' : (ℓ - 1) % n = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
  have x0 := d.x0
  have xl := d.xl
  obtain ⟨n1, n2, n3⟩ := d.ne
  refine ⟨?_, ?_, ?_⟩
  · unfold Frame.mA Frame.mB
    split_ifs <;> intro h
    · have := D_of_p_eq_m A hn h; omega
    · have := D_of_p_eq_m A hn h.symm; omega
  · unfold Frame.mX Frame.mA
    split_ifs <;> intro h
    · have := D_of_p_eq_m A hn h.symm; omega
    · have := A.m_inj _ _ h; omega
    · have := A.p_inj _ _ h; omega
    · have := D_of_p_eq_m A hn h; omega
  · unfold Frame.mB Frame.mY
    split_ifs <;> intro h
    · have := D_of_p_eq_m A hn h.symm; omega
    · have := A.m_inj _ _ h; omega
    · have := A.p_inj _ _ h; omega
    · have := D_of_p_eq_m A hn h; omega

/-- The second marks of `A` and `Y` differ. -/
theorem mA_ne_mY {F : Frame n} (A : FrameApi F) (hn : 3 ≤ n) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hln : ℓ < n) (hY : ℓ < F.mY ℓ) : F.mA ℓ ≠ F.mY ℓ := by
  have d := disp A hℓ hln
  have a0 := A.D_anti 0 (ℓ - 1)
  have ml : ℓ % n = ℓ := Nat.mod_eq_of_lt hln
  have ml' : (ℓ - 1) % n = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
  have xl := d.xl
  have b0 := A.D_lt 0 ℓ
  have b1 := A.D_lt (ℓ - 1) ℓ
  have ev := d.even
  have cp := (A.p_iff (ℓ - 1) ℓ).2
  have cm := (A.m_iff (ℓ - 1) ℓ).2
  obtain ⟨q, hq, c3⟩ := d.c3
  unfold Frame.mA Frame.mY at *
  split_ifs at * <;> intro h
  · have := A.p_inj _ _ h; rw [ml', Nat.zero_mod] at this; omega
  · have := D_of_p_eq_m A hn h
    have := fun h ↦ cm h
    rcases hq with rfl | rfl | rfl <;> omega
  · have := D_of_p_eq_m A hn h.symm
    rcases hq with rfl | rfl | rfl <;> omega
  · have := A.m_inj _ _ h; rw [ml', Nat.zero_mod] at this; omega

/-- The second marks of `X` and `B` differ. -/
theorem mX_ne_mB {F : Frame n} (A : FrameApi F) (hn : 3 ≤ n) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hln : ℓ < n) (hX : ℓ < F.mX) : F.mX ≠ F.mB ℓ := by
  have d := disp A hℓ hln
  have a0 := A.D_anti 1 ℓ
  have a1 := A.D_anti 0 1
  have m0 : 0 % n = 0 := Nat.zero_mod n
  have m1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have ml : ℓ % n = ℓ := Nat.mod_eq_of_lt hln
  have x0 := d.x0
  have b0 := A.D_lt 0 ℓ
  have b1 := A.D_lt 0 1
  have ev := d.even
  have cp := (A.p_iff 1 0).2
  have cm := (A.m_iff 1 0).2
  obtain ⟨q, hq, c4⟩ := d.c4
  unfold Frame.mX Frame.mB at *
  split_ifs at * <;> intro h
  · have := A.m_inj _ _ h; omega
  · have := D_of_p_eq_m A hn h.symm
    rcases hq with rfl | rfl | rfl <;> omega
  · have := D_of_p_eq_m A hn h
    rcases hq with rfl | rfl | rfl <;> omega
  · have := A.p_inj _ _ h; omega

theorem chain3 {v : Fin 3 → ℕ} {i j k : Fin 3} (h : v i < v j) (h' : v j < v k) :
    ∀ t : Fin 2, v ((![i, j, k] : Fin 3 → Fin 3) t.castSucc) <
      v ((![i, j, k] : Fin 3 → Fin 3) t.succ) := by
  intro t
  fin_cases t
  · exact h
  · exact h'

theorem chain4 {v : Fin 4 → ℕ} {i j k l : Fin 4} (h : v i < v j) (h' : v j < v k)
    (h'' : v k < v l) :
    ∀ t : Fin 3, v ((![i, j, k, l] : Fin 4 → Fin 4) t.castSucc) <
      v ((![i, j, k, l] : Fin 4 → Fin 4) t.succ) := by
  intro t
  fin_cases t
  · exact h
  · exact h'
  · exact h''

/-- **The second word test.** -/
theorem testTwoStatement (hF : FrameStatement) (hT : TableStatement) : TestTwoStatement := by
  intro n F ℓ h hℓ hln hd
  have A := hF n F h.1 h.2.1
  obtain ⟨t0, t1, t2, -⟩ := hT n F ℓ h hℓ hln hd
  obtain ⟨n1, n2, n3⟩ := marks_ne A h.2.1 (ℓ := ℓ) (by omega) hln
  constructor
  · intro hX
    have hY := t0.resolve_left hX
    have n4 := mA_ne_mY A h.2.1 (by omega) hln (hd.2.2.2 hY)
    have t := t1 hX hY
    by_contra hc
    have hBY : F.mB ℓ < F.mY ℓ := by omega
    rcases lt_or_gt_of_ne n1 with h1 | h1
    · exact absurd (t ![0, 1, 2] (chain3 h1 hBY)) (by decide)
    rcases lt_or_gt_of_ne n4 with h2 | h2
    · exact absurd (t ![1, 0, 2] (chain3 h1 h2)) (by decide)
    · exact absurd (t ![1, 2, 0] (chain3 hBY h2)) (by decide)
  · intro hY
    have hX := t0.resolve_right hY
    have n4 := mX_ne_mB A h.2.1 (by omega) hln (hd.2.2.1 hX)
    have t := t2 hX hY
    by_contra hc
    have hXA : F.mX < F.mA ℓ := by omega
    rcases lt_or_gt_of_ne n1 with h1 | h1
    · exact absurd (t ![0, 1, 2] (chain3 hXA h1)) (by decide)
    rcases lt_or_gt_of_ne n4 with h2 | h2
    · exact absurd (t ![0, 2, 1] (chain3 h2 h1)) (by decide)
    · exact absurd (t ![2, 0, 1] (chain3 h2 hXA)) (by decide)

/-- The second marks of `X` and `Y` differ. -/
theorem mX_ne_mY {F : Frame n} (A : FrameApi F) (hn : 3 ≤ n) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hln : ℓ < n) (hY : F.Yext ℓ) (hX' : ℓ < F.mX) :
    F.mX ≠ F.mY ℓ := by
  have d := disp A hℓ hln
  have a0 := A.D_anti 1 (ℓ - 1)
  have a1 := A.D_anti 0 1
  have m0 : 0 % n = 0 := Nat.zero_mod n
  have m1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have ml : ℓ % n = ℓ := Nat.mod_eq_of_lt hln
  have ml' : (ℓ - 1) % n = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
  have x0 := d.x0
  have xl := d.xl
  have b0 := A.D_lt 0 ℓ
  have b1 := A.D_lt 0 1
  have b2 := A.D_lt (ℓ - 1) ℓ
  have b3 := A.D_lt 0 (ℓ - 1)
  have ev := d.even
  have cp := (A.p_iff 1 0).2
  have cm := (A.m_iff 1 0).2
  have cp' := (A.p_iff (ℓ - 1) ℓ).2
  have cm' := (A.m_iff (ℓ - 1) ℓ).2
  obtain ⟨q, hq, c1⟩ := d.c1
  obtain ⟨r, hr, c3⟩ := d.c3
  unfold Frame.Yext at hY
  unfold Frame.mX at *
  unfold Frame.mY
  split_ifs at * <;> intro h
  · have := D_of_p_eq_m A hn h.symm
    rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> omega
  · have := A.m_inj _ _ h; omega
  · have := A.p_inj _ _ h; omega
  · have := D_of_p_eq_m A hn h
    rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> omega

/-- **The forced order** `X ≺ A ≺ B ≺ Y`. -/
theorem forcedStatement (hF : FrameStatement) (hT : TableStatement) : ForcedStatement := by
  intro n F ℓ h hℓ hln hd hX hY hXA hBY
  have A := hF n F h.1 h.2.1
  obtain ⟨-, -, -, t3⟩ := hT n F ℓ h hℓ hln hd
  have t := t3 hX hY
  have hX' := hd.2.2.1 hX
  have hY' := hd.2.2.2 hY
  obtain ⟨n1, -, -⟩ := marks_ne A h.2.1 (ℓ := ℓ) (by omega) hln
  have n2 := mX_ne_mB A h.2.1 (by omega) hln hX'
  have n3 := mA_ne_mY A h.2.1 (by omega) hln hY'
  have n4 := mX_ne_mY A h.2.1 (by omega) hln hY hX'
  by_contra hc
  have hBA : F.mB ℓ < F.mA ℓ := by omega
  rcases lt_or_gt_of_ne n2 with h1 | h1 <;> rcases lt_or_gt_of_ne n3 with h2 | h2
  · exact absurd (t ![0, 2, 1, 3] (chain4 h1 hBA h2)) (by decide)
  · exact absurd (t ![0, 2, 3, 1] (chain4 h1 hBY h2)) (by decide)
  · exact absurd (t ![2, 0, 1, 3] (chain4 h1 hXA h2)) (by decide)
  · rcases lt_or_gt_of_ne n4 with h3 | h3
    · exact absurd (t ![2, 0, 3, 1] (chain4 h1 h3 h2)) (by decide)
    · exact absurd (t ![2, 3, 0, 1] (chain4 hBY h3 hXA)) (by decide)

/-- `X ≺ A` when the first step has the sign of the full displacement. -/
theorem mX_lt_mA (hA : AdjStatement) {F : Frame n} (h : Hyp F) {ℓ : ℕ}
    (hx : F.x 0 ≠ 0) (hs : 0 < F.D 0 ℓ ↔ 0 < F.x 0) : F.mX < F.mA ℓ := by
  obtain ⟨-, -, h1, h2⟩ := hA n F h
  unfold Frame.mX Frame.mA
  split_ifs
  · exact (h1 (by omega)).2
  · omega
  · omega
  · exact (h2 (by omega)).2

/-- `B ≺ Y` when the last step has the sign of the full displacement. -/
theorem mB_lt_mY (hF : FrameStatement) (hA : AdjStatement) {F : Frame n} (h : Hyp F) {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hln : ℓ < n) (hx : F.x (ℓ - 1) ≠ 0) (hs : 0 < F.D 0 ℓ ↔ 0 < F.x (ℓ - 1))
    (hB : ℓ < F.mB ℓ) (hY : ℓ < F.mY ℓ) : F.mB ℓ < F.mY ℓ := by
  have A := hF n F h.1 h.2.1
  obtain ⟨-, -, h1, h2⟩ := hA n (F.shift (ℓ - 1)) h
  have e : ℓ - 1 + 1 = ℓ := by omega
  rw [A.shift_x, A.shift_m, A.shift_p, Nat.mod_eq_of_lt (show ℓ - 1 < n by omega), e,
    Nat.add_zero] at h1 h2
  unfold Frame.mB Frame.mY at *
  unfold rel at h1 h2
  split_ifs at hB hY ⊢
  · have := (h1 (by omega)).2
    split_ifs at this <;> omega
  · omega
  · omega
  · have := (h2 (by omega)).2
    split_ifs at this <;> omega

/-- The sign cases of the first two word tests: an end whose step has the sign of the full
displacement forces the other end to have an exterior second mark. -/
theorem ext_of_sign (hF : FrameStatement) (hA : AdjStatement) (hT : TableStatement)
    {F : Frame n} (h : Hyp F) {ℓ : ℕ} (hℓ : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) (hln : ℓ < n)
    (hd : F.NoDbl ℓ) :
    (F.Xext ℓ ∨ F.Yext ℓ) ∧ ((0 < F.D 0 ℓ ↔ 0 < F.x 0) → F.Yext ℓ) ∧
      ((0 < F.D 0 ℓ ↔ 0 < F.x (ℓ - 1)) → F.Xext ℓ) := by
  have A := hF n F h.1 h.2.1
  have d := disp A (ℓ := ℓ) (by omega) hln
  have t0 := (hT n F ℓ h hℓ hln hd).1
  obtain ⟨t1, t2⟩ := testTwoStatement hF hT n F ℓ h hℓ hln hd
  refine ⟨t0, fun hs ↦ ?_, fun hs ↦ ?_⟩
  · by_contra hY
    exact absurd (t2 hY) (mX_lt_mA hA h d.ne.1 hs).asymm
  · by_contra hX
    exact absurd (t1 hX) (mB_lt_mY hF hA h (by omega) hln d.ne.2.1 hs hd.2.1
      (hd.2.2.2 (t0.resolve_left hX))).asymm

/-- The bounds for the full displacement given by the first two word tests. -/
def Bounds (n : ℕ) (α β τ : ℤ) : Prop :=
  (0 < τ → 0 < α → 0 < β → τ < α ∧ τ < β) ∧ (0 < τ → 0 < α → β < 0 → τ < n + β) ∧
    (0 < τ → α < 0 → 0 < β → τ < n + α) ∧ (0 < τ → α < 0 → β < 0 → τ < n + α ∨ τ < n + β) ∧
    (τ < 0 → α < 0 → β < 0 → α < τ ∧ β < τ) ∧ (τ < 0 → α < 0 → 0 < β → -τ < n - β) ∧
    (τ < 0 → 0 < α → β < 0 → -τ < n - α) ∧
    (τ < 0 → 0 < α → 0 < β → -τ < n - α ∨ -τ < n - β)

theorem bounds_of_ext {F : Frame n} {ℓ : ℕ} (e0 : F.Xext ℓ ∨ F.Yext ℓ)
    (e1 : (0 < F.D 0 ℓ ↔ 0 < F.x 0) → F.Yext ℓ)
    (e2 : (0 < F.D 0 ℓ ↔ 0 < F.x (ℓ - 1)) → F.Xext ℓ) :
    Bounds n (F.x 0) (F.x (ℓ - 1)) (F.D 0 ℓ) := by
  unfold Frame.Xext at e0 e2
  unfold Frame.Yext at e0 e1
  generalize F.D 0 ℓ = τ at *
  generalize F.x 0 = α at *
  generalize F.x (ℓ - 1) = β at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h1 h2 h3
  · have := e1 (by omega); have := e2 (by omega); omega
  · have := e1 (by omega); omega
  · have := e2 (by omega); omega
  · omega
  · have := e1 (by omega); have := e2 (by omega); omega
  · have := e1 (by omega); omega
  · have := e2 (by omega); omega
  · omega

/-- The arithmetic of Lemma 4.5 for `ρ > 0`. Here `σ = [0, ℓ - 1]`. The equalities
at the thresholds are excluded by the parity of `n` and by the strict inequalities of
`Bounds`. -/
theorem rules_pos {α β ρ σ τ q s : ℤ} (hodd : n % 2 = 1) (hk : Bounds n α β τ)
    (hρ : 0 < ρ) (bα : -(n : ℤ) < α ∧ α < n) (bβ : -(n : ℤ) < β ∧ β < n) (bρ : ρ < n)
    (bσ : -(n : ℤ) < σ ∧ σ < n) (bτ : -(n : ℤ) < τ ∧ τ < n)
    (vα : α % 2 = 0) (vβ : β % 2 = 0) (vρ : ρ % 2 = 0)
    (hq : q = 0 ∨ q = 1 ∨ q = -1) (hs : s = 0 ∨ s = 1 ∨ s = -1)
    (c1 : σ = α + ρ + 2 * n * q) (c3 : τ = σ + β + 2 * n * s) :
    (0 < α → 0 < β → n < ρ + max α β) ∧ (0 < α → β < 0 → α + ρ < n) ∧
      (α < 0 → 0 < β → β + ρ < n) ∧ (α < 0 → β < 0 → max (-α) (-β) < ρ) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h1 h3 <;>
    simp only [h1, h3, forall_const, h1.not_gt, h3.not_gt, false_imp_iff, implies_true]
      at k1 k2 k3 k4 k5 k6 k7 k8 <;>
    rcases hq with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> omega

/-- **Lemma 4.5 (the inequalities for a clean trial).** The case `ρ < 0` is the case `ρ > 0` after
the change of all signs. -/
theorem rulesStatement (hF : FrameStatement) (hA : AdjStatement) (hT : TableStatement) :
    RulesStatement := by
  have main : ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), Hyp F → (ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n →
      F.NoDbl ℓ → ∃ σ τ q s : ℤ, Bounds n (F.x 0) (F.x (ℓ - 1)) τ ∧
        (-(n : ℤ) < F.x 0 ∧ F.x 0 < n) ∧ (-(n : ℤ) < F.x (ℓ - 1) ∧ F.x (ℓ - 1) < n) ∧
        (-(n : ℤ) < F.D 1 (ℓ - 1) ∧ F.D 1 (ℓ - 1) < n) ∧ (-(n : ℤ) < σ ∧ σ < n) ∧
        (-(n : ℤ) < τ ∧ τ < n) ∧
        (F.x 0 % 2 = 0 ∧ F.x (ℓ - 1) % 2 = 0 ∧ F.D 1 (ℓ - 1) % 2 = 0) ∧
        (q = 0 ∨ q = 1 ∨ q = -1) ∧ (s = 0 ∨ s = 1 ∨ s = -1) ∧
        σ = F.x 0 + F.D 1 (ℓ - 1) + 2 * n * q ∧ τ = σ + F.x (ℓ - 1) + 2 * n * s := by
    intro n F ℓ h hℓ hln hd
    have A := hF n F h.1 h.2.1
    have d := disp A (ℓ := ℓ) (by omega) hln
    obtain ⟨e0, e1, e2⟩ := ext_of_sign hF hA hT h hℓ hln hd
    obtain ⟨v1, v2, -, v4⟩ := d.even
    obtain ⟨q, hq, c1⟩ := d.c1
    obtain ⟨s, hs, c3⟩ := d.c3
    exact ⟨_, _, q, s, bounds_of_ext e0 e1 e2, A.D_lt 0 1, d.xl ▸ A.D_lt (ℓ - 1) ℓ,
      A.D_lt 1 (ℓ - 1), A.D_lt 0 (ℓ - 1), A.D_lt 0 ℓ, ⟨v1, v2, v4⟩,
      hq, hs, c1, c3⟩
  intro n F ℓ h hℓ hln hd
  obtain ⟨σ, τ, q, s, hb, b1, b2, b3, b4, b6, ⟨v1, v2, v4⟩, hq, hs, c1, c3⟩ := main n F ℓ h hℓ hln hd
  generalize F.x 0 = α at *
  generalize F.x (ℓ - 1) = β at *
  generalize F.D 1 (ℓ - 1) = ρ at *
  rcases lt_trichotomy ρ 0 with hρ | hρ | hρ
  · have hb' : Bounds n (-α) (-β) (-τ) := by
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h1 h2 h3
      · have := k5 (by omega) (by omega) (by omega); omega
      · have := k6 (by omega) (by omega) (by omega); omega
      · have := k7 (by omega) (by omega) (by omega); omega
      · have := k8 (by omega) (by omega) (by omega); omega
      · have := k1 (by omega) (by omega) (by omega); omega
      · have := k2 (by omega) (by omega) (by omega); omega
      · have := k3 (by omega) (by omega) (by omega); omega
      · have := k4 (by omega) (by omega) (by omega); omega
    obtain ⟨r1, r2, r3, r4⟩ := rules_pos (ρ := -ρ) (σ := -σ) (q := -q) (s := -s) h.1 hb'
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by rw [c1]; ring) (by rw [c3]; ring)
    rw [neg_neg, neg_neg] at r4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h1 h2 h3
    · omega
    · omega
    · omega
    · omega
    · exact r1 (by omega) (by omega)
    · have := r2 (by omega) (by omega); omega
    · have := r3 (by omega) (by omega); omega
    · exact r4 (by omega) (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h1 h2 h3 <;> omega
  · obtain ⟨r1, r2, r3, r4⟩ := rules_pos h.1 hb hρ b1 b2 b3.2 b4 b6 v1 v2 v4 hq hs c1 c3
    refine ⟨fun h1 _ h3 ↦ r1 h1 h3, fun h1 _ h3 ↦ r2 h1 h3, fun h1 _ h3 ↦ r3 h1 h3,
      fun h1 _ h3 ↦ r4 h1 h3, ?_, ?_, ?_, ?_⟩ <;> intro h1 h2 h3 <;> omega

/-- **The first exterior mark.** -/
theorem firstStatement (hF : FrameStatement) (hA : AdjStatement) (hT : TableStatement) :
    FirstStatement := by
  intro n F ℓ h hℓ hln hd hs ⟨hBA, hBX, hBY⟩
  have A := hF n F h.1 h.2.1
  have d := disp A (ℓ := ℓ) (by omega) hln
  have hXA := mX_lt_mA hA h d.ne.1 hs
  have hY := (ext_of_sign hF hA hT h hℓ hln hd).2.1 hs
  by_cases hX : F.Xext ℓ
  · exact absurd (forcedStatement hF hT n F ℓ h hℓ hln hd hX hY hXA (hBY hY)) hBA.asymm
  · exact absurd ((testTwoStatement hF hT n F ℓ h hℓ hln hd).1 hX) (hBY hY).asymm

end Rules
end BergeFulkersonPermutation
end GraphPuzzles
