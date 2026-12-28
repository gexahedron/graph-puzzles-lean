module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The adjacent test and direct contacts

`AdjStatement` and `DirectStatement`: the two-label trials whose even paths have the marks
`A, B` (labels `0, 1`), respectively `X, Y` (the labels `0, ℓ` adjacent on the second rim). Both
are proved for one orientation of the second rim and transferred by `Frame.flip`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Adj

variable {n : ℕ}

/-- The trial of a frame fails under the standing hypothesis. -/
theorem not_succeeds {F : Frame n} (h : Hyp F) {ℓ : ℕ} (hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7)
    (hn : ℓ < n) : ¬ Succeeds F.π (F.mult ℓ) := by
  unfold Frame.mult
  split_ifs
  · exact h.2.2.1 _ ℓ hℓ hn
  · exact h.2.2.1 _ ℓ hℓ hn

theorem dAdj_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem dJoin_two {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {u v w : Bool × Fin n}
    (h : DAdj π m u v) (h' : DAdj π m v w) : DJoin π m u w :=
  (Relation.ReflTransGen.single h).tail h'

/-- A vertex whose label is neither `0` nor `ℓ` is not a start. -/
theorem ne_start {F : Frame n} {ℓ : ℕ} {j : Fin n} (h0 : j ≠ F.lab 0) (hl : j ≠ F.lab ℓ)
    (k : Fin 4) : (false, j) ≠ F.start ℓ k ∧ (true, F.π j) ≠ F.start ℓ k := by
  fin_cases k <;> simp [Frame.start, Frame.uv, Frame.vv, h0, hl]

/-- The adjacent test for a positive step. -/
theorem adj_pos (hF : FrameStatement) (hD : DAdjStatement) (h0 : GenZeroStatement)
    (h2 : GenTwoStatement) (F : Frame n) (h : Hyp F) (hx : 0 < F.x 0) :
    F.x 0 ≤ (n : ℤ) - 3 ∧ 2 ≤ F.m 1 ∧ F.m 1 < F.p 0 := by
  have hodd := h.1
  have hn := h.2.1
  have A := hF n F hodd hn
  have hfail := not_succeeds h (ℓ := 1) (Or.inl rfl) (by omega)
  obtain ⟨d1, d2, d3, -⟩ := hD n F 1 hodd (by omega) (by omega)
  have hx' : F.x 0 = F.D 0 1 := rfl
  have hev := A.D_even 0 1
  have hlt := A.D_lt 0 1
  have m1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have m0 : 0 % n = 0 := Nat.zero_mod n
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have f1 : (F.fd (F.lab 1) : ℤ) = n - F.D 0 1 := by
    have := A.fdn_eq 1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at this
    exact this
  have hXY : DJoin F.π (F.mult 1) (F.start 1 0) (F.start 1 3) :=
    .single (d2 0 (by omega))
  have hYX : DJoin F.π (F.mult 1) (F.start 1 3) (F.start 1 0) :=
    .single (dAdj_symm (d2 0 (by omega)))
  have e0 := d3 (F.lab 0) (by omega) (by rw [f0]; omega) (by rw [f0])
  have lp : F.lab (F.p 0) = F.up (F.lab 0) := A.lab_num _
  have lm : F.lab (F.m 1) = F.dn (F.lab 1) := A.lab_num _
  by_cases hc : F.D 0 1 = n - 1
  · exfalso
    have hp := (A.p_iff 0 1).2 hc
    rw [m1] at hp
    rw [← lp, hp] at e0
    refine hfail (h0 n F 1 hodd (Or.inl rfl) (by omega) fun k ↦ ?_)
    fin_cases k
    · exact ⟨3, by decide, hXY⟩
    · exact ⟨2, by decide, .single e0⟩
    · exact ⟨1, by decide, .single (dAdj_symm e0)⟩
    · exact ⟨0, by decide, hYX⟩
  have hp1 : F.p 0 ≠ 1 := fun e ↦ hc ((A.p_iff 0 1).1 (by omega))
  have hp0 : F.p 0 ≠ 0 := fun e ↦ by
    have := (A.p_iff 0 0).1 (by omega)
    have := (A.D_eq_zero 0 0).2 rfl
    omega
  have hm0 : F.m 1 ≠ 0 := fun e ↦ by
    have := (A.p_m 0 1).2 (by omega)
    omega
  have hm1 : F.m 1 ≠ 1 := fun e ↦ by
    have := (A.m_iff 1 1).1 (by omega)
    have := (A.D_eq_zero 1 1).2 rfl
    omega
  have hpl := A.p_lt 0
  have hml := A.m_lt 1
  refine ⟨by omega, by omega, ?_⟩
  by_contra hcon
  have ne (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) : F.lab a ≠ F.lab b := fun e ↦ by
    have := (A.lab_inj a b).1 e
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this
  have p0 := ne (F.p 0) 0 hpl (by omega) hp0
  have p1 := ne (F.p 0) 1 hpl (by omega) hp1
  have q0 := ne (F.m 1) 0 hml (by omega) hm0
  have q1 := ne (F.m 1) 1 hml (by omega) hm1
  have l10 := ne 1 0 (by omega) (by omega) (by omega)
  -- the doubled edge arriving at `v_1`
  have fm : F.fd (F.lab (F.m 1)) = F.fd (F.lab 1) - 1 := by
    rw [lm, A.fd_dn]
    have : F.fd (F.lab 1) + (n - 1) = (F.fd (F.lab 1) - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := A.fd_lt (F.lab 1); omega)]
  have um : F.up (F.lab (F.m 1)) = F.lab 1 := by
    apply A.fd_inj
    rw [A.fd_up, fm]
    have := A.fd_lt (F.lab 1)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have e1 := d3 (F.lab (F.m 1)) (by omega) (by rw [fm]; omega) (by rw [fm]; omega)
  rw [um] at e1
  rw [← lp] at e0
  have np : F.num (F.lab (F.p 0)) = F.p 0 := by rw [A.num_lab, Nat.mod_eq_of_lt hpl]
  have nm : F.num (F.lab (F.m 1)) = F.m 1 := by rw [A.num_lab, Nat.mod_eq_of_lt hml]
  have hA : F.hpos 1 (F.start 1 1) = 1 := by simp [Frame.start, Frame.vv, Frame.hpos]
  have hB : F.hpos 1 (F.start 1 2) = 1 + (n - F.fd (F.lab 1)) := by
    have : 0 < F.D 0 1 := by omega
    simp [Frame.start, Frame.vv, Frame.hpos, l10, this]
  have hP : F.hpos 1 (false, F.lab (F.p 0)) = 2 + (F.D 0 1).natAbs + (F.p 0 - 1) := by
    simp [Frame.hpos, p0, np]
  have hM : F.hpos 1 (false, F.lab (F.m 1)) = 2 + (F.D 0 1).natAbs + (F.m 1 - 1) := by
    simp [Frame.hpos, q0, nm]
  refine hfail (h2 n F 1 hodd (Or.inl rfl) (by omega) 1 2 0 3 (by decide) hXY
    (false, F.lab (F.p 0)) (false, F.lab (F.m 1))
    (dJoin_two e0 (dAdj_symm (d1 _ p0 p1))) (dJoin_two (dAdj_symm e1) (dAdj_symm (d1 _ q0 q1)))
    (Or.inr (by rw [np]; omega)) (Or.inr (by rw [nm]; omega))
    (fun k ↦ (ne_start p0 p1 k).1) (fun k ↦ (ne_start q0 q1 k).1) ?_)
  rw [hA, hB, hP, hM]
  unfold Interleave
  omega

/-- **The adjacent test.** -/
theorem adjStatement (hF : FrameStatement) (hD : DAdjStatement) (h0 : GenZeroStatement)
    (h2 : GenTwoStatement) : AdjStatement := by
  intro n F h
  have hn := h.2.1
  have A := hF n F h.1 hn
  have hev : F.x 0 % 2 = 0 := A.D_even 0 1
  have hne : F.x 0 ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero 0 1).1 e
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  rcases lt_or_gt_of_ne hne with hx | hx
  · have := adj_pos hF hD h0 h2 F.flip h (by rw [A.flip_x]; omega)
    rw [A.flip_x, A.flip_m, A.flip_p] at this
    rw [abs_of_neg hx]
    exact ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ this.2⟩
  · have := adj_pos hF hD h0 h2 F h hx
    rw [abs_of_pos hx]
    exact ⟨by omega, by omega, fun _ ↦ this.2, fun _ ↦ by omega⟩

/-- Direct contacts, for the contact `0⁺ = ℓ`. -/
theorem direct_pos (hF : FrameStatement) (hD : DAdjStatement) (h2 : GenTwoStatement)
    (F : Frame n) (h : Hyp F) (ℓ : ℕ) (hℓ : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) (hln : ℓ < n)
    (hp : F.p 0 = ℓ) : F.fdn (ℓ - 1) < F.fdn 1 := by
  have hodd := h.1
  have A := hF n F hodd h.2.1
  have hfail := not_succeeds h (ℓ := ℓ) (Or.inr hℓ) hln
  obtain ⟨d1, d2, d3, -⟩ := hD n F ℓ hodd (by omega) hln
  have hτ : F.D 0 ℓ = n - 1 := (A.p_iff 0 ℓ).1 (by rw [Nat.mod_eq_of_lt hln, hp])
  have ne (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) : F.lab a ≠ F.lab b := fun e ↦ by
    have := (A.lab_inj a b).1 e
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this
  have p0 := ne 1 0 (by omega) (by omega) (by omega)
  have p1 := ne 1 ℓ (by omega) hln (by omega)
  have q0 := ne (ℓ - 1) 0 (by omega) (by omega) (by omega)
  have q1 := ne (ℓ - 1) ℓ (by omega) hln (by omega)
  have l0 := ne ℓ 0 hln (by omega) (by omega)
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have lp : F.lab (F.p 0) = F.up (F.lab 0) := A.lab_num _
  have e0 := d3 (F.lab 0) (by omega) (by rw [f0]; omega) (by rw [f0])
  rw [← lp, hp] at e0
  have eX := d2 0 (by omega)
  have eY := d2 ((ℓ - 1) / 2) (by omega)
  have r1 : 2 * ((ℓ - 1) / 2) = ℓ - 1 := by omega
  have r2 : ℓ - 1 + 1 = ℓ := by omega
  rw [r1, r2] at eY
  have g1 := A.fd_lt (F.lab 1)
  have g2 := A.fd_lt (F.lab (ℓ - 1))
  have hne : F.fd (F.lab 1) ≠ 0 := fun e ↦ p0 (A.fd_inj _ _ (e.trans f0.symm))
  have hne' : F.fd (F.lab (ℓ - 1)) ≠ 0 := fun e ↦ q0 (A.fd_inj _ _ (e.trans f0.symm))
  have hτ0 : 0 < F.D 0 ℓ := by omega
  change F.fd (F.lab (ℓ - 1)) < F.fd (F.lab 1)
  by_contra hcon
  -- for `ℓ = 3` the labels `1` and `ℓ - 1 = 2` are still distinct
  have hdiff : F.fd (F.lab 1) ≠ F.fd (F.lab (ℓ - 1)) := fun e ↦
    ne 1 (ℓ - 1) (by omega) (by omega) (by omega) (A.fd_inj _ _ e)
  have hX : F.hpos ℓ (F.start ℓ 0) = 0 := by simp [Frame.start, Frame.uv, Frame.hpos]
  have hY : F.hpos ℓ (F.start ℓ 3) = 2 + (F.D 0 ℓ).natAbs := by
    simp [Frame.start, Frame.uv, Frame.hpos, l0, A.num_lab, Nat.mod_eq_of_lt hln]
  have hP : F.hpos ℓ (true, F.π (F.lab 1)) = 1 + (n - F.fd (F.lab 1)) := by
    simp [Frame.hpos, p0, hτ0]
  have hQ : F.hpos ℓ (true, F.π (F.lab (ℓ - 1))) = 1 + (n - F.fd (F.lab (ℓ - 1))) := by
    simp [Frame.hpos, q0, hτ0]
  refine hfail (h2 n F ℓ hodd (Or.inr hℓ) hln 0 3 1 2 (by decide) (.single e0)
    (true, F.π (F.lab 1)) (true, F.π (F.lab (ℓ - 1)))
    (dJoin_two eX (d1 _ p0 p1)) (dJoin_two (dAdj_symm eY) (d1 _ q0 q1))
    (Or.inr (Or.inl ⟨hτ0, by rw [Equiv.symm_apply_apply]; omega⟩))
    (Or.inr (Or.inl ⟨hτ0, by rw [Equiv.symm_apply_apply]; omega⟩))
    (fun k ↦ (ne_start p0 p1 k).2) (fun k ↦ (ne_start q0 q1 k).2) ?_)
  rw [hX, hY, hP, hQ]
  unfold Interleave
  omega

/-- The forward distances after the change of orientation of the second rim. -/
theorem flip_fdn (hF : FrameStatement) (F : Frame n) (h : Hyp F) (k : ℕ) (hk : k % n ≠ 0) :
    (F.flip.fdn k : ℤ) = n - F.fdn k := by
  have A := hF n F h.1 h.2.1
  have B := hF n F.flip h.1 h.2.1
  have hz : F.D 0 k ≠ 0 := fun e ↦ hk (by rw [← (A.D_eq_zero 0 k).1 e, Nat.zero_mod])
  rw [B.fdn_eq k hk, A.fdn_eq k hk, A.flip_D]
  split_ifs <;> omega

/-- **Direct contacts.** -/
theorem directStatement (hF : FrameStatement) (hD : DAdjStatement) (h2 : GenTwoStatement) :
    DirectStatement := by
  intro n F ℓ h hℓ hln
  refine ⟨direct_pos hF hD h2 F h ℓ hℓ hln, fun hm ↦ ?_⟩
  have A := hF n F h.1 h.2.1
  have := direct_pos hF hD h2 F.flip h ℓ hℓ hln (by rw [A.flip_p, hm])
  have a := flip_fdn hF F h 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have b := flip_fdn hF F h (ℓ - 1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  omega

end Adj
end BergeFulkersonPermutation
end GraphPuzzles
