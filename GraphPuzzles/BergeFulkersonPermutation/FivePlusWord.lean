module

public import GraphPuzzles.BergeFulkersonPermutation.FivePlusBase

@[expose] public section

/-!
# Five consecutive positive steps: the word tests

The four paths of the trial on `0, 5` end at marks; `Mark F v q` says that `v` is a vertex of `H`
at the position `q` which is not a start. The word tests of the paper are stated for the positions
of the marks.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace FivePlus

variable {n : ℕ}

/-- The trial of a frame fails under the standing hypothesis. -/
theorem not_succeeds {F : Frame n} (h : Hyp F) (hn : 5 < n) : ¬ Succeeds F.π (F.mult 5) := by
  unfold Frame.mult
  split_ifs
  · exact h.2.2.1 _ 5 (by omega) hn
  · exact h.2.2.1 _ 5 (by omega) hn

/-- A vertex of `H` at the position `q` which is not a start. -/
def Mark (F : Frame n) (v : Bool × Fin n) (q : ℕ) : Prop :=
  F.onH 5 v ∧ (∀ k, v ≠ F.start 5 k) ∧ F.hpos 5 v = q

theorem ne_start {F : Frame n} {j : Fin n} (h0 : j ≠ F.lab 0) (hl : j ≠ F.lab 5)
    (k : Fin 4) : (false, j) ≠ F.start 5 k ∧ (true, F.π j) ≠ F.start 5 k := by
  fin_cases k <;> simp [Frame.start, Frame.uv, Frame.vv, h0, hl]

/-- An exterior label of the first rim is a mark. -/
theorem mark_u {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) {w : Fin n} (hw : 5 < F.num w) :
    Mark F (false, w) (2 + (F.D 0 5).natAbs + (F.num w - 5)) := by
  have n0 : F.num (F.lab 0) = 0 := by rw [A.num_lab, Nat.zero_mod]
  have n5 : F.num (F.lab 5) = 5 := by rw [A.num_lab, Nat.mod_eq_of_lt (by omega)]
  have h0 : w ≠ F.lab 0 := fun e ↦ by rw [e, n0] at hw; omega
  have h5 : w ≠ F.lab 5 := fun e ↦ by rw [e, n5] at hw; omega
  exact ⟨Or.inr hw.le, fun k ↦ (ne_start h0 h5 k).1, by simp [Frame.hpos, h0]⟩

/-- The position of the label `5` on the second rim. -/
theorem fd_five {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) :
    (F.fd (F.lab 5) : ℤ) = if F.D 0 5 < 0 then -F.D 0 5 else n - F.D 0 5 :=
  A.fdn_eq 5 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-- A block label on the even arc of the second rim is a mark between `A` and `B`. -/
theorem mark_v {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) {j : ℕ} (h0 : 0 < j) (h5 : j < 5)
    (hj : F.onH 5 (F.vv j)) :
    ∃ q, Mark F (F.vv j) q ∧ 1 < q ∧ q < 1 + (F.D 0 5).natAbs ∧
      (q : ℤ) = if 0 < F.D 0 5 then 1 + (n - F.fd (F.lab j)) else 1 + F.fd (F.lab j) := by
  have l0 := lab_ne A (a := j) (b := 0) (by omega) (by omega) (by omega)
  have l5 := lab_ne A (a := j) (b := 5) (by omega) (by omega) (by omega)
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have g0 : F.fd (F.lab j) ≠ 0 := fun e ↦ l0 (A.fd_inj _ _ (e.trans f0.symm))
  have g5 : F.fd (F.lab j) ≠ F.fd (F.lab 5) := fun e ↦ l5 (A.fd_inj _ _ e)
  have gl := A.fd_lt (F.lab j)
  have e5 := fd_five A hn
  refine ⟨F.hpos 5 (F.vv j), ⟨hj, fun k ↦ (ne_start l0 l5 k).2, rfl⟩, ?_⟩
  simp only [Frame.vv, Frame.onH, Equiv.symm_apply_apply, l0, false_or] at hj
  simp only [Frame.vv, Frame.hpos, Equiv.symm_apply_apply, l0, ↓reduceIte]
  split_ifs at e5 ⊢ <;> refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega

/-- The marks of the trial in a given order `o` with a good word: impossible. -/
theorem order_fail (hG : GenFourStatement) {F : Frame n} (A : FrameApi F) (h : Hyp F)
    (hn : 9 ≤ n) {X' A' B' Y' : Bool × Fin n} {x a b y : ℕ}
    (jX : DJoin F.π (F.mult 5) (F.uv 0) X') (jA : DJoin F.π (F.mult 5) (F.vv 0) A')
    (jB : DJoin F.π (F.mult 5) (F.vv 5) B') (jY : DJoin F.π (F.mult 5) (F.uv 5) Y')
    (mX : Mark F X' x) (mA : Mark F A' a) (mB : Mark F B' b) (mY : Mark F Y' y)
    (o : Fin 8 → Fin 8)
    (hgood : goodWord (List.ofFn fun k ↦
      (⟨(o k).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)) = true)
    (hlt : ∀ k : Fin 7, (![0, 1, 1 + (F.D 0 5).natAbs, 2 + (F.D 0 5).natAbs, x, a, b, y] :
      Fin 8 → ℕ) (o k.castSucc) < (![0, 1, 1 + (F.D 0 5).natAbs, 2 + (F.D 0 5).natAbs,
        x, a, b, y] : Fin 8 → ℕ) (o k.succ)) : False := by
  have l50 := lab_ne A (a := 5) (b := 0) (by omega) (by omega) (by omega)
  have e5 := fd_five A hn
  have hz : F.D 0 5 ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero 0 5).1 e
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have gl := A.fd_lt (F.lab 5)
  have n5 : F.num (F.lab 5) = 5 := by rw [A.num_lab, Nat.mod_eq_of_lt (by omega)]
  have hB : F.hpos 5 (F.vv 5) = 1 + (F.D 0 5).natAbs := by
    simp only [Frame.vv, Frame.hpos, Equiv.symm_apply_apply, l50, ↓reduceIte]
    split_ifs at e5 ⊢ <;> omega
  have hq : ∀ k, F.hpos 5 (F.marks8 5 ![X', A', B', Y'] k) =
      (![0, 1, 1 + (F.D 0 5).natAbs, 2 + (F.D 0 5).natAbs, x, a, b, y] : Fin 8 → ℕ) k := by
    intro k
    fin_cases k
    · simp [Frame.marks8, Frame.start, Frame.uv, Frame.hpos]
    · simp [Frame.marks8, Frame.start, Frame.vv, Frame.hpos]
    · exact hB
    · simp [Frame.marks8, Frame.start, Frame.uv, Frame.hpos, l50, n5]
    · exact mX.2.2
    · exact mA.2.2
    · exact mB.2.2
    · exact mY.2.2
  refine not_succeeds h (by omega) (hG n F 5 h.1 (by omega) (by omega) ![X', A', B', Y']
    ?_ ?_ ?_ o ?_ hgood)
  · intro k
    fin_cases k
    exacts [jX, jA, jB, jY]
  · intro k
    fin_cases k
    exacts [mX.1, mA.1, mB.1, mY.1]
  · intro k
    fin_cases k
    exacts [mX.2.1, mA.2.1, mB.2.1, mY.2.1]
  · intro k
    rw [hq, hq]
    exact hlt k

/-- **The word tests.** `T + 1` and `T + 2` are the positions of `B` and `Y`; a mark before
`T + 1` is fixed, a mark after `T + 2` exterior. -/
theorem words (hG : GenFourStatement) {F : Frame n} (A : FrameApi F) (h : Hyp F)
    (hn : 9 ≤ n) {X' A' B' Y' : Bool × Fin n} {x a b y : ℕ}
    (jX : DJoin F.π (F.mult 5) (F.uv 0) X') (jA : DJoin F.π (F.mult 5) (F.vv 0) A')
    (jB : DJoin F.π (F.mult 5) (F.vv 5) B') (jY : DJoin F.π (F.mult 5) (F.uv 5) Y')
    (mX : Mark F X' x) (mA : Mark F A' a) (mB : Mark F B' b) (mY : Mark F Y' y)
    (ha : 2 + (F.D 0 5).natAbs < a) (hb : 2 + (F.D 0 5).natAbs < b) (hab : a ≠ b)
    (hx : 1 < x ∧ x < 1 + (F.D 0 5).natAbs ∨ 2 + (F.D 0 5).natAbs < x ∧ x < a ∧ x ≠ b)
    (hy : 1 < y ∧ y < 1 + (F.D 0 5).natAbs ∨ 2 + (F.D 0 5).natAbs < y ∧ b < y ∧ y ≠ a)
    (hxy : x ≠ y) (hboth : 2 + (F.D 0 5).natAbs < x → 2 + (F.D 0 5).natAbs < y → y < x) :
    False := by
  have key := order_fail hG A h hn jX jA jB jY mX mA mB mY
  have hT : 0 < (F.D 0 5).natAbs := by
    refine Int.natAbs_pos.2 fun e ↦ ?_
    have := (A.D_eq_zero 0 5).1 e
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  generalize (F.D 0 5).natAbs = T at *
  have lt (o : Fin 8 → Fin 8) (q : Fin 8 → ℕ)
      (h0 : q (o 0) < q (o 1)) (h1 : q (o 1) < q (o 2)) (h2 : q (o 2) < q (o 3))
      (h3 : q (o 3) < q (o 4)) (h4 : q (o 4) < q (o 5)) (h5 : q (o 5) < q (o 6))
      (h6 : q (o 6) < q (o 7)) : ∀ k : Fin 7, q (o k.castSucc) < q (o k.succ) := by
    intro k
    fin_cases k
    exacts [h0, h1, h2, h3, h4, h5, h6]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rcases lt_or_gt_of_ne hxy with c | c <;> rcases lt_or_gt_of_ne hab with d | d
    · refine key ![0, 1, 4, 7, 2, 3, 5, 6] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        simp <;> omega
    · refine key ![0, 1, 4, 7, 2, 3, 6, 5] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        simp <;> omega
    · refine key ![0, 1, 7, 4, 2, 3, 5, 6] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        simp <;> omega
    · refine key ![0, 1, 7, 4, 2, 3, 6, 5] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        simp <;> omega
  · rcases lt_or_gt_of_ne hab with d | d
    · refine key ![0, 1, 4, 2, 3, 5, 6, 7] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        simp <;> omega
    · rcases lt_or_gt_of_ne hy.2.2 with c | c
      · refine key ![0, 1, 4, 2, 3, 6, 7, 5] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
          simp <;> omega
      · refine key ![0, 1, 4, 2, 3, 6, 5, 7] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
          simp <;> omega
  · rcases lt_or_gt_of_ne hab with d | d
    · refine key ![0, 1, 7, 2, 3, 4, 5, 6] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        simp <;> omega
    · rcases lt_or_gt_of_ne hx.2.2 with c | c
      · refine key ![0, 1, 7, 2, 3, 4, 6, 5] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
          simp <;> omega
      · refine key ![0, 1, 7, 2, 3, 6, 4, 5] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
          simp <;> omega
  · have := hboth hx.1 hy.1
    refine key ![0, 1, 2, 3, 6, 7, 4, 5] (by decide) (lt _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp <;> omega

end FivePlus
end BergeFulkersonPermutation
end GraphPuzzles
