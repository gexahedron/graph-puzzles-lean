module

public import GraphPuzzles.BergeFulkersonPermutation.FlankBase

@[expose] public section

/-!
# The trial on `0, 5` beside a run of four with the contact `4⁺ = 2`

The displacement `[0, 5]` is negative. The second mark of `X` is `v_1`. The path from `Y` is
`u_5 u_4 v_4 v_2 u_2 u_3 v_3` and stops at `v_3` on the even arc; the second marks of `A, B` are
the exterior labels `0⁻, 5⁺`. The word is `XAXYBY` followed by `A, B` in some order.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Flank

variable {n : ℕ}

theorem lab_ne {F : Frame n} (A : FrameApi F) {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    F.lab a ≠ F.lab b := fun e ↦ by
  have := (A.lab_inj a b).1 e
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

/-- The trial of a frame fails under the standing hypothesis. -/
theorem not_succeeds {F : Frame n} (h : Hyp F) (hn : 5 < n) : ¬ Succeeds F.π (F.mult 5) := by
  unfold Frame.mult
  split_ifs
  · exact h.2.2.1 _ 5 (by omega) hn
  · exact h.2.2.1 _ 5 (by omega) hn

theorem dAdj_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem ne_start {F : Frame n} {j : Fin n} (h0 : j ≠ F.lab 0) (hl : j ≠ F.lab 5)
    (k : Fin 4) : (false, j) ≠ F.start 5 k ∧ (true, F.π j) ≠ F.start 5 k := by
  fin_cases k <;> simp [Frame.start, Frame.uv, Frame.vv, h0, hl]

/-- The forward position of a label with negative displacement from `0`. -/
theorem fd_neg {F : Frame n} (A : FrameApi F) {j : ℕ} (h0 : 0 < j) (hj : j < n)
    (h : F.D 0 j < 0) : (F.fd (F.lab j) : ℤ) = -F.D 0 j := by
  have := A.fdn_eq j (by rw [Nat.mod_eq_of_lt hj]; omega)
  rwa [ite_eq_left_of_eq_true _ _ (eq_true h)] at this

/-- The forward position of a label with positive displacement from `0`. -/
theorem fd_pos {F : Frame n} (A : FrameApi F) {j : ℕ} (h0 : 0 < j) (hj : j < n)
    (h : 0 < F.D 0 j) : (F.fd (F.lab j) : ℤ) = n - F.D 0 j := by
  have := A.fdn_eq j (by rw [Nat.mod_eq_of_lt hj]; omega)
  rwa [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at this

/-- A block label on the even arc: a vertex of `H` which is not a start, and its position. -/
theorem mark_v {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) (hτ : F.D 0 5 < 0) {j : ℕ}
    (h0 : 0 < j) (h5 : j < 5) (hj : (F.fd (F.lab j) : ℤ) < -F.D 0 5) :
    F.onH 5 (F.vv j) ∧ (∀ k, F.vv j ≠ F.start 5 k) ∧
      F.hpos 5 (F.vv j) = 1 + F.fd (F.lab j) := by
  have l0 := lab_ne A (a := j) (b := 0) (by omega) (by omega) (by omega)
  have l5 := lab_ne A (a := j) (b := 5) (by omega) (by omega) (by omega)
  have : ¬ 0 < F.D 0 5 := by omega
  exact ⟨Or.inr (Or.inr ⟨hτ, by rw [Equiv.symm_apply_apply]; omega⟩),
    fun k ↦ (ne_start l0 l5 k).2, by simp [Frame.vv, Frame.hpos, l0, this]⟩

/-- An exterior label: a vertex of `H` which is not a start, and its position. -/
theorem mark_u {F : Frame n} (A : FrameApi F) {j : ℕ} (h5 : 5 < j) (hj : j < n) :
    F.onH 5 (F.uv j) ∧ (∀ k, F.uv j ≠ F.start 5 k) ∧
      F.hpos 5 (F.uv j) = 2 + (F.D 0 5).natAbs + (j - 5) := by
  have l0 := lab_ne A (a := j) (b := 0) (by omega) (by omega) (by omega)
  have l5 := lab_ne A (a := j) (b := 5) (by omega) (by omega) (by omega)
  have np : F.num (F.lab j) = j := by rw [A.num_lab, Nat.mod_eq_of_lt hj]
  exact ⟨Or.inr (by rw [np]; omega), fun k ↦ (ne_start l0 l5 k).1,
    by simp [Frame.uv, Frame.hpos, l0, np]⟩

/-- The positions of the starts for a negative displacement. -/
theorem starts {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) (hτ : F.D 0 5 < 0) :
    F.hpos 5 (F.uv 0) = 0 ∧ F.hpos 5 (F.vv 0) = 1 ∧
      F.hpos 5 (F.vv 5) = 1 + (F.D 0 5).natAbs ∧ F.hpos 5 (F.uv 5) = 2 + (F.D 0 5).natAbs := by
  have l50 := lab_ne A (a := 5) (b := 0) (by omega) (by omega) (by omega)
  have n5 : F.num (F.lab 5) = 5 := by rw [A.num_lab, Nat.mod_eq_of_lt (by omega)]
  have : ¬ 0 < F.D 0 5 := by omega
  have e := fd_neg A (j := 5) (by omega) (by omega) hτ
  refine ⟨by simp [Frame.uv, Frame.hpos], by simp [Frame.vv, Frame.hpos], ?_,
    by simp [Frame.uv, Frame.hpos, l50, n5]⟩
  simp only [Frame.vv, Frame.hpos, Equiv.symm_apply_apply, l50, this, ↓reduceIte]
  omega

/-- The doubled edge from `v_j` to the label before it, on the selected arc. -/
theorem edge_dn (hD : DAdjStatement) {F : Frame n} (A : FrameApi F) (hodd : n % 2 = 1)
    (hn : 9 ≤ n) (hτ : F.D 0 5 < 0) {j k : ℕ} (hk : F.m j = k)
    (hj : j = 0 ∨ 0 < F.fd (F.lab j) ∧ -F.D 0 5 < F.fd (F.lab j) ∧ F.fd (F.lab j) % 2 = 1) :
    DAdj F.π (F.mult 5) (F.vv j) (F.vv k) := by
  obtain ⟨-, -, -, d4⟩ := hD n F 5 hodd (by omega) (by omega)
  have lt := A.D_lt 0 5
  have e : F.lab k = F.dn (F.lab j) := by rw [← hk]; exact A.lab_num _
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have r : (n - F.fd (F.lab j)) % n = if j = 0 then 0 else n - F.fd (F.lab j) := by
    split_ifs with h0
    · rw [h0, f0, Nat.sub_zero, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have fl := A.fd_lt (F.lab j)
  have := d4 (F.lab j) hτ (by rw [r]; split_ifs <;> omega) (by rw [r]; split_ifs <;> omega)
  rwa [← e] at this

/-- The word `XAXYBY` followed by `A, B` in some order. -/
theorem trial (hD : DAdjStatement) (hG : GenFourStatement) {F : Frame n} (A : FrameApi F)
    (h : Hyp F) (hn : 9 ≤ n) (hτ : F.D 0 5 < 0) (hm : 5 < F.m 0) (hp : 5 < F.p 5)
    (h24 : F.m 2 = 4) (h2 : -F.D 0 5 < F.fd (F.lab 2) ∧ F.fd (F.lab 2) % 2 = 1)
    (h13 : F.fd (F.lab 1) < F.fd (F.lab 3)) (h3 : (F.fd (F.lab 3) : ℤ) < -F.D 0 5) : False := by
  have hodd := h.1
  obtain ⟨d1, d2, -, -⟩ := hD n F 5 hodd (by omega) (by omega)
  have sp (j : ℕ) (h0 : j ≠ 0) (h5 : j ≠ 5) (hj : j < n) :
      DAdj F.π (F.mult 5) (F.uv j) (F.vv j) :=
    d1 _ (lab_ne A hj (by omega) h0) (lab_ne A hj (by omega) h5)
  have hpl := A.p_lt 5
  have hml := A.m_lt 0
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have g1 : F.fd (F.lab 1) ≠ 0 := fun e ↦
    lab_ne A (a := 1) (b := 0) (by omega) (by omega) (by omega) (A.fd_inj _ _ (e.trans f0.symm))
  have f5 := fd_neg A (j := 5) (by omega) (by omega) hτ
  have ev := A.D_even 0 5
  have lt := A.D_lt 0 5
  have h05 : F.D 0 5 ≠ 1 - n := fun e ↦ by
    have := (m_eq A (i := 0) (j := 5) (by omega)).2 e
    omega
  have fu : F.fd (F.lab (F.p 5)) = F.fd (F.lab 5) + 1 := by
    have e : F.lab (F.p 5) = F.up (F.lab 5) := A.lab_num _
    rw [e, A.fd_up, Nat.mod_eq_of_lt (by omega)]
  have back : F.m (F.p 5) = 5 := by
    have := (A.p_m 5 (F.p 5)).1 (Nat.mod_eq_of_lt hpl).symm
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hne : F.m 0 ≠ F.p 5 := fun e ↦ by
    rw [← e] at back
    have k := (A.p_m 0 (F.m 0)).2
    have k' := (m_eq A (i := F.m 0) (j := 5) (by omega)).1 back
    have k0 := (m_eq A (i := 0) (j := F.m 0) hml).1 rfl
    obtain ⟨q, hq, c⟩ := A.D_chain 0 (F.m 0) 5
    rcases hq with rfl | rfl | rfl <;> omega
  have jX : DJoin F.π (F.mult 5) (F.uv 0) (F.vv 1) :=
    (Relation.ReflTransGen.single (d2 0 (by omega))).tail (sp 1 (by omega) (by omega) (by omega))
  have jA : DJoin F.π (F.mult 5) (F.vv 0) (F.uv (F.m 0)) :=
    (Relation.ReflTransGen.single (edge_dn hD A hodd hn hτ rfl (Or.inl rfl))).tail
      (dAdj_symm (sp _ (by omega) (by omega) hml))
  have jB : DJoin F.π (F.mult 5) (F.vv 5) (F.uv (F.p 5)) :=
    (Relation.ReflTransGen.single
      (dAdj_symm (edge_dn hD A hodd hn hτ back (Or.inr (by omega))))).tail
      (dAdj_symm (sp _ (by omega) (by omega) hpl))
  have jY : DJoin F.π (F.mult 5) (F.uv 5) (F.vv 3) :=
    (((((Relation.ReflTransGen.single (dAdj_symm (d2 2 (by omega)))).tail
      (sp 4 (by omega) (by omega) (by omega))).tail
      (dAdj_symm (edge_dn hD A hodd hn hτ h24 (Or.inr (by omega))))).tail
      (dAdj_symm (sp 2 (by omega) (by omega) (by omega)))).tail (d2 1 (by omega))).tail
      (sp 3 (by omega) (by omega) (by omega))
  obtain ⟨x1, x2, x3⟩ := mark_v A hn hτ (j := 1) (by omega) (by omega) (by omega)
  obtain ⟨y1, y2, y3⟩ := mark_v A hn hτ (j := 3) (by omega) (by omega) h3
  obtain ⟨a1, a2, a3⟩ := mark_u A hm hml
  obtain ⟨b1, b2, b3⟩ := mark_u A hp hpl
  obtain ⟨s0, s1, s2, s3⟩ := starts A hn hτ
  have fin := hG n F 5 hodd (by omega) (by omega)
    ![F.vv 1, F.uv (F.m 0), F.uv (F.p 5), F.vv 3]
    (by intro i; fin_cases i; exacts [jX, jA, jB, jY])
    (by intro i; fin_cases i; exacts [x1, a1, b1, y1])
    (by intro i; fin_cases i; exacts [x2, a2, b2, y2])
  refine not_succeeds h (by omega) ?_
  rcases lt_or_gt_of_ne hne with hh | hh
  · refine fin ![0, 1, 4, 7, 2, 3, 5, 6] ?_ (by decide)
    intro i
    fin_cases i
    · change F.hpos 5 (F.uv 0) < F.hpos 5 (F.vv 0); omega
    · change F.hpos 5 (F.vv 0) < F.hpos 5 (F.vv 1); omega
    · change F.hpos 5 (F.vv 1) < F.hpos 5 (F.vv 3); omega
    · change F.hpos 5 (F.vv 3) < F.hpos 5 (F.vv 5); omega
    · change F.hpos 5 (F.vv 5) < F.hpos 5 (F.uv 5); omega
    · change F.hpos 5 (F.uv 5) < F.hpos 5 (F.uv (F.m 0)); omega
    · change F.hpos 5 (F.uv (F.m 0)) < F.hpos 5 (F.uv (F.p 5)); omega
  · refine fin ![0, 1, 4, 7, 2, 3, 6, 5] ?_ (by decide)
    intro i
    fin_cases i
    · change F.hpos 5 (F.uv 0) < F.hpos 5 (F.vv 0); omega
    · change F.hpos 5 (F.vv 0) < F.hpos 5 (F.vv 1); omega
    · change F.hpos 5 (F.vv 1) < F.hpos 5 (F.vv 3); omega
    · change F.hpos 5 (F.vv 3) < F.hpos 5 (F.vv 5); omega
    · change F.hpos 5 (F.vv 5) < F.hpos 5 (F.uv 5); omega
    · change F.hpos 5 (F.uv 5) < F.hpos 5 (F.uv (F.p 5)); omega
    · change F.hpos 5 (F.uv (F.p 5)) < F.hpos 5 (F.uv (F.m 0)); omega

end Flank
end BergeFulkersonPermutation
end GraphPuzzles
