module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Comparisons across a large pair

`SsStatement` (Lemma 5.3). For two large pairs the order on the second rim is `0, 3, 1, 2`.
Without contacts the four-label comparison applies; with the contact `02` the trial on the
labels `0, 3` is analysed directly, and the contact `13` is its reversal. For a small first pair
and the contact `13` the four-label trial with one circuit applies.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Ss

variable {n : ℕ}

/-- The trial of a frame on the labels `0, 3` fails under the standing hypothesis. -/
theorem not_succeeds {F : Frame n} (h : Hyp F) (hn : 3 < n) : ¬ Succeeds F.π (F.mult 3) := by
  unfold Frame.mult
  split_ifs
  · exact h.2.2.1 _ 3 (by omega) hn
  · exact h.2.2.1 _ 3 (by omega) hn

theorem dAdj_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem dJoin_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DJoin π m v w) : DJoin π m w v := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (dAdj_symm e) ih

/-- A vertex of the first rim whose label is neither `0` nor `ℓ` is not a start. -/
theorem ne_start {F : Frame n} {ℓ : ℕ} {j : Fin n} (h0 : j ≠ F.lab 0) (hl : j ≠ F.lab ℓ)
    (k : Fin 4) : (false, j) ≠ F.start ℓ k := by
  fin_cases k <;> simp [Frame.start, Frame.uv, Frame.vv, h0, hl]

/-- The displacements across two and three steps when both pairs are large. -/
theorem large_disp {F : Frame n} (A : FrameApi F) (h1 : (n : ℤ) < F.x 0 + F.x 1)
    (h2 : (n : ℤ) < F.x 1 + F.x 2) :
    F.D 0 2 = F.x 0 + F.x 1 - 2 * n ∧ F.D 1 3 = F.x 1 + F.x 2 - 2 * n ∧
      F.D 0 3 = F.x 0 + F.x 1 + F.x 2 - 2 * n := by
  have x0 : F.x 0 = F.D 0 1 := rfl
  have x1 : F.x 1 = F.D 1 2 := rfl
  have x2 : F.x 2 = F.D 2 3 := rfl
  obtain ⟨q, hq, e⟩ := A.D_chain 0 1 2
  obtain ⟨r, hr, f⟩ := A.D_chain 1 2 3
  obtain ⟨s, hs, g⟩ := A.D_chain 0 1 3
  have b1 := A.D_lt 0 1
  have b2 := A.D_lt 1 2
  have b3 := A.D_lt 2 3
  have b4 := A.D_lt 0 2
  have b5 := A.D_lt 1 3
  have b6 := A.D_lt 0 3
  have k1 : F.D 0 2 = F.x 0 + F.x 1 - 2 * n := by rcases hq with rfl | rfl | rfl <;> omega
  have k2 : F.D 1 3 = F.x 1 + F.x 2 - 2 * n := by rcases hr with rfl | rfl | rfl <;> omega
  exact ⟨k1, k2, by rcases hs with rfl | rfl | rfl <;> omega⟩

/-- Both pairs large and the contact `02`: the trial on the labels `0, 3`. -/
theorem contact (hF : FrameStatement) (hD : DAdjStatement) (g0 : GenZeroStatement)
    (g2 : GenTwoStatement) (F : Frame n) (h : Hyp F) (hn : 5 ≤ n) (ha : 0 < F.x 0)
    (ha' : F.x 0 ≤ (n : ℤ) - 3) (hc : 0 < F.x 2)
    (h1 : (n : ℤ) < F.x 0 + F.x 1) (h2 : (n : ℤ) < F.x 1 + F.x 2)
    (h3 : F.x 0 + F.x 1 + F.x 2 < 2 * n) (hm : F.m 0 = 2) :
    F.m 1 ≠ 3 ∧ 3 < F.p 3 ∧ F.p 3 < F.m 1 := by
  have hodd := h.1
  have A := hF n F hodd h.2.1
  obtain ⟨t2, t13, t3⟩ := large_disp A h1 h2
  have hfail := not_succeeds h (by omega)
  obtain ⟨d1, d2, -, d4⟩ := hD n F 3 hodd (by omega) (by omega)
  have x0 : F.x 0 = F.D 0 1 := rfl
  have x1 : F.x 1 = F.D 1 2 := rfl
  have x2 : F.x 2 = F.D 2 3 := rfl
  have m0 : 0 % n = 0 := Nat.zero_mod n
  have m1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
  have m3 : 3 % n = 3 := Nat.mod_eq_of_lt (by omega)
  have v0 := A.D_even 0 1
  have v1 := A.D_even 1 2
  have v2 := A.D_even 2 3
  have w0 := A.D_lt 2 3
  have w1 := A.D_lt 1 2
  have z1 := (A.D_eq_zero 1 1).2 rfl
  have z3 := (A.D_eq_zero 3 3).2 rfl
  have hsum : F.x 0 + F.x 1 = n + 1 := by
    have := (A.m_iff 0 2).1 (by omega)
    omega
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have f1 : (F.fd (F.lab 1) : ℤ) = n - F.D 0 1 := by
    have := A.fdn_eq 1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at this
    exact this
  have f3 : (F.fd (F.lab 3) : ℤ) = -F.D 0 3 := by
    have := A.fdn_eq 3 (by omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at this
    exact this
  have ne (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) : F.lab a ≠ F.lab b := fun e ↦ by
    have := (A.lab_inj a b).1 e
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this
  have lm0 : F.lab (F.m 0) = F.dn (F.lab 0) := A.lab_num _
  have lm1 : F.lab (F.m 1) = F.dn (F.lab 1) := A.lab_num _
  have lp3 : F.lab (F.p 3) = F.up (F.lab 3) := A.lab_num _
  -- the doubled edges of the second rim at `v_0`, `v_1`, `v_3`
  have e0 := d4 (F.lab 0) (by omega) (by rw [f0, Nat.sub_zero, Nat.mod_self]; omega)
    (by rw [f0, Nat.sub_zero, Nat.mod_self])
  rw [← lm0, hm] at e0
  have r1 : (n - F.fd (F.lab 1)) % n = n - F.fd (F.lab 1) := Nat.mod_eq_of_lt (by omega)
  have e1 := d4 (F.lab 1) (by omega) (by rw [r1]; omega) (by rw [r1]; omega)
  rw [← lm1] at e1
  have fu : F.fd (F.lab (F.p 3)) = F.fd (F.lab 3) + 1 := by
    rw [lp3, A.fd_up, Nat.mod_eq_of_lt (by omega)]
  have du : F.dn (F.lab (F.p 3)) = F.lab 3 := by
    apply A.fd_inj
    rw [A.fd_dn, fu]
    have : F.fd (F.lab 3) + 1 + (n - 1) = F.fd (F.lab 3) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (A.fd_lt _)]
  have r3 : (n - F.fd (F.lab (F.p 3))) % n = n - F.fd (F.lab (F.p 3)) :=
    Nat.mod_eq_of_lt (by omega)
  have e3 := d4 (F.lab (F.p 3)) (by omega) (by rw [r3]; omega) (by rw [r3]; omega)
  rw [du] at e3
  -- the paths
  have hAY : DJoin F.π (F.mult 3) (F.start 3 1) (F.start 3 3) :=
    ((Relation.ReflTransGen.single e0).tail
      (dAdj_symm (d1 (F.lab 2) (ne 2 0 (by omega) (by omega) (by omega))
        (ne 2 3 (by omega) (by omega) (by omega))))).tail (d2 1 (by omega))
  have hX : DJoin F.π (F.mult 3) (F.start 3 0) (true, F.π (F.lab (F.m 1))) :=
    ((Relation.ReflTransGen.single (d2 0 (by omega))).tail
      (d1 (F.lab 1) (ne 1 0 (by omega) (by omega) (by omega))
        (ne 1 3 (by omega) (by omega) (by omega)))).tail e1
  have hm13 : F.m 1 ≠ 3 := fun e ↦ by
    rw [e] at hX
    refine hfail (g0 n F 3 hodd (by omega) (by omega) fun k ↦ ?_)
    fin_cases k
    · exact ⟨2, by decide, hX⟩
    · exact ⟨3, by decide, hAY⟩
    · exact ⟨0, by decide, dJoin_symm hX⟩
    · exact ⟨1, by decide, dJoin_symm hAY⟩
  have a01 := A.D_anti 0 1
  have a03 := A.D_anti 0 3
  have a13 := A.D_anti 1 3
  have a23 := A.D_anti 2 3
  have hm10 : F.m 1 ≠ 0 := fun e ↦ by have := (A.m_iff 1 0).1 (by omega); omega
  have hm11 : F.m 1 ≠ 1 := fun e ↦ by have := (A.m_iff 1 1).1 (by omega); omega
  have hm12 : F.m 1 ≠ 2 := fun e ↦ by have := (A.m_iff 1 2).1 (by omega); omega
  have hp30 : F.p 3 ≠ 0 := fun e ↦ by have := (A.p_iff 3 0).1 (by omega); omega
  have hp31 : F.p 3 ≠ 1 := fun e ↦ hm13 (by have := (A.p_m 3 1).1 (by omega); omega)
  have hp32 : F.p 3 ≠ 2 := fun e ↦ by have := (A.p_iff 3 2).1 (by omega); omega
  have hp33 : F.p 3 ≠ 3 := fun e ↦ by have := (A.p_iff 3 3).1 (by omega); omega
  have hml := A.m_lt 1
  have hpl := A.p_lt 3
  -- the two second marks differ
  have hne : F.p 3 ≠ F.m 1 := fun e ↦ by
    have c1 := (A.p_iff 3 (F.p 3)).1 (Nat.mod_eq_of_lt hpl).symm
    have c2 := (A.m_iff 1 (F.p 3)).1 (by rw [Nat.mod_eq_of_lt hpl, e])
    have c3 := A.D_anti 3 (F.p 3)
    obtain ⟨q, hq, c4⟩ := A.D_chain 1 (F.p 3) 3
    rcases hq with rfl | rfl | rfl <;> omega
  refine ⟨hm13, by omega, ?_⟩
  by_contra hcon
  have p0 := ne (F.p 3) 0 hpl (by omega) hp30
  have p3 := ne (F.p 3) 3 hpl (by omega) hp33
  have q0 := ne (F.m 1) 0 hml (by omega) hm10
  have q3 := ne (F.m 1) 3 hml (by omega) hm13
  have l30 := ne 3 0 (by omega) (by omega) (by omega)
  have np : F.num (F.lab (F.p 3)) = F.p 3 := by rw [A.num_lab, Nat.mod_eq_of_lt hpl]
  have nm : F.num (F.lab (F.m 1)) = F.m 1 := by rw [A.num_lab, Nat.mod_eq_of_lt hml]
  have hX0 : F.hpos 3 (F.start 3 0) = 0 := by simp [Frame.start, Frame.uv, Frame.hpos]
  have hB : F.hpos 3 (F.start 3 2) = 1 + F.fd (F.lab 3) := by
    have : ¬ 0 < F.D 0 3 := by omega
    simp [Frame.start, Frame.vv, Frame.hpos, l30, this]
  have hP : F.hpos 3 (false, F.lab (F.p 3)) = 2 + (F.D 0 3).natAbs + (F.p 3 - 3) := by
    simp [Frame.hpos, p0, np]
  have hM : F.hpos 3 (false, F.lab (F.m 1)) = 2 + (F.D 0 3).natAbs + (F.m 1 - 3) := by
    simp [Frame.hpos, q0, nm]
  refine hfail (g2 n F 3 hodd (by omega) (by omega) 0 2 1 3 (by decide) hAY
    (false, F.lab (F.m 1)) (false, F.lab (F.p 3))
    (hX.tail (dAdj_symm (d1 _ q0 q3)))
    ((Relation.ReflTransGen.single (dAdj_symm e3)).tail (dAdj_symm (d1 _ p0 p3)))
    (Or.inr (by rw [nm]; omega)) (Or.inr (by rw [np]; omega))
    (fun k ↦ ne_start q0 q3 k) (fun k ↦ ne_start p0 p3 k) ?_)
  rw [hX0, hB, hP, hM]
  unfold Interleave
  omega

/-- **Lemma 5.3 (comparisons across a large pair).** -/
theorem ssStatement (hF : FrameStatement) (hD : DAdjStatement) (g0 : GenZeroStatement)
    (g2 : GenTwoStatement) (hB : FourCmpBStatement) (hC : FourChainStatement)
    (hA : AdjStatement) (hT : ThreeStatement) : SsStatement := by
  intro n F h ha hb hc
  have hodd := h.1
  have A := hF n F hodd h.2.1
  obtain ⟨a1, a2, -, -⟩ := hA n F h
  rw [abs_of_pos ha] at a1 a2
  have hn : 5 ≤ n := by omega
  have x0 : F.x 0 = F.D 0 1 := rfl
  have x1 : F.x 1 = F.D 1 2 := rfl
  have x2 : F.x 2 = F.D 2 3 := rfl
  have m0 : 0 % n = 0 := Nat.zero_mod n
  have m1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
  have m3 : 3 % n = 3 := Nat.mod_eq_of_lt (by omega)
  have v0 := A.D_even 0 1
  have v1 := A.D_even 1 2
  have v2 := A.D_even 2 3
  have w0 := A.D_lt 0 1
  have w1 := A.D_lt 1 2
  have w2 := A.D_lt 2 3
  have f1 := A.fdn_eq 1 (by omega)
  have f2 := A.fdn_eq 2 (by omega)
  have f3 := A.fdn_eq 3 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at f1
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h13 ↦ ?_⟩
  · have h3 := ((hT n F h).1 ha hb hc).2.2
    obtain ⟨t2, t13, t3⟩ := large_disp A h1 h2
    have key := contact hF hD g0 g2 F h hn ha a2 hc h1 h2 h3
    refine ⟨fun hh ↦ (key hh.1).1 hh.2, fun c02 c13 ↦ ?_, fun c02 ↦ (key c02).2, fun c13 ↦ ?_⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at f2 f3
      have k2 : F.D 0 2 ≠ 1 - n := fun e ↦ c02 (by have := (A.m_iff 0 2).2 e; omega)
      have k13 : F.D 1 3 ≠ 1 - n := fun e ↦ c13 (by have := (A.m_iff 1 3).2 e; omega)
      exact hB n F h hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · -- reversal
      have R0 := A.rev_x 3 0 (by omega)
      have R1 := A.rev_x 3 1 (by omega)
      have R2 := A.rev_x 3 2 (by omega)
      have M0 := A.rev_m 3 0 (by omega) (by omega)
      have M1 := A.rev_m 3 1 (by omega) (by omega)
      have P3 := A.rev_p 3 3 (by omega) (by omega)
      simp only [Nat.reduceSub] at R0 R1 R2 M0 M1 P3
      have c2 := (hA n (F.shift 2) h).2.1
      rw [A.shift_x, Nat.add_zero, abs_of_pos hc] at c2
      have p31 : F.p 3 = 1 := by have := (A.p_m 3 1).2 (by omega); omega
      have := contact hF hD g0 g2 (F.rev 3) h hn (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by rw [M0, p31]; simp [revnum])
      rw [M1, P3] at this
      have hpl := A.p_lt 2
      have hml := A.m_lt 0
      unfold revnum at this
      split_ifs at this <;> omega
  · have t13 := (A.m_iff 1 3).1 (by omega)
    obtain ⟨q, hq, e⟩ := A.D_chain 0 1 2
    obtain ⟨r, hr, f⟩ := A.D_chain 1 2 3
    obtain ⟨s, hs, g⟩ := A.D_chain 0 1 3
    have b4 := A.D_lt 0 2
    have b6 := A.D_lt 0 3
    have t2 : F.D 0 2 = F.x 0 + F.x 1 := by rcases hq with rfl | rfl | rfl <;> omega
    have t3 : F.D 0 3 = F.x 0 + 1 - n := by rcases hs with rfl | rfl | rfl <;> omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at f2
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at f3
    -- `02` is not a contact
    have k2 : F.D 0 2 ≠ n - 1 := fun e ↦ by
      have p2 := (A.p_iff 0 2).2 e
      have := ((hT n F.flip h).2.2.2.1 (by rw [A.flip_m]; omega)).1
      rw [A.flip_x] at this
      omega
    exact hC n F h hn (by omega) (by omega) (by omega) (by omega)

end Ss
end BergeFulkersonPermutation
end GraphPuzzles
