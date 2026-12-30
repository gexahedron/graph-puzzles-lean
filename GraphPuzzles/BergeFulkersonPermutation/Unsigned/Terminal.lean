module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.TerminalOrder
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Geometry

@[expose] public section

/-!
# Soundness of terminal and order tests
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

open Terminal

variable {n k r i j : ℕ} {F : Frame n}

namespace Terminal

/-- Absence of the corresponding adjacency code in the window puts this slot outside. -/
theorem rank_bounds (T : TrialData F k r i j) {e : ℕ} (h : outsideB k r e = true) :
    k ≤ rank F e ∧ rank F e < n := by
  simp only [outsideB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  have hn := T.hyp.2.1
  have ho := T.hyp.1
  have hz : dis F (e/2) (e/2) = 0 := by simp [dis, rel]
  unfold rank
  split
  next he =>
    refine ⟨le_of_not_gt fun hlt ↦ ?_, F.num_lt' _⟩
    have hne : e / 2 ≠ F.p (e/2) := by
      intro hx
      have hd := dis_p F hn (e/2)
      rw [← hx] at hd
      omega
    apply h.2 _ hlt
    rw [ite_eq_left he]
    exact (T.model.three hn ho h.1 hlt hne).mpr (dis_p F hn _)
  next he =>
    refine ⟨le_of_not_gt fun hlt ↦ ?_, F.num_lt' _⟩
    have hne : e / 2 ≠ F.m (e/2) := by
      intro hx
      have hd := dis_m F hn (e/2)
      rw [← hx] at hd
      omega
    apply h.2 _ hlt
    rw [ite_eq_right he]
    exact (T.model.two hn ho h.1 hlt hne).mpr (dis_m F hn _)

private theorem vLess (T : TrialData F k r i j) {a b : ℕ} (ha : a < k) (hb : b < k)
    (hai : a ≠ i) (hbi : b ≠ i) (h : vLessB r i j a b = true) :
    vStep F r i j a < vStep F r i j b := by
  rw [vLessB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hab, h⟩ := h
  have hi := T.ij.trans T.jk
  unfold vStep
  split at h
  next he =>
    have hlt := (T.model.between T.hyp.1 T.kn hi hb ha hbi.symm hab.symm hai.symm).mp h
    have := dis_lt F i a
    rw [ite_eq_left he, ite_eq_left he]
    omega
  next he =>
    rw [ite_eq_right he, ite_eq_right he]
    exact (T.model.between T.hyp.1 T.kn hi ha hb hai.symm hab hbi.symm).mp h

private theorem vArc (T : TrialData F k r i j) :
    (edge r i j % 2 = 1 ↔ 0 < (F.shift i).D 0 (j-i)) ∧
    vStep F r i j j = ((F.shift i).D 0 (j-i)).natAbs := by
  have ij := T.ij
  have jk := T.jk
  have kn := T.kn
  have ho := T.hyp.1
  have hd := (F.shift i).fdn_eq' ho (j-i)
  rw [dis_shift, show i + (j-i) = j by omega] at hd
  have hp := T.model.parity (ij.trans jk) jk ij.ne
  have he := (F.shift i).D_even' ho 0 (j-i)
  have hz : (F.shift i).D 0 (j-i) ≠ 0 := by
    rw [Ne, (F.shift i).D_eq_zero' ho, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold vStep
  split_ifs at hd ⊢ <;> omega

private theorem fd_at (F : Frame n) (i a : ℕ) :
    (F.shift i).fd (F.lab a) = dis F i a := by
  apply Frame.nat_unique ((F.shift i).fd_lt' _) (dis_lt _ _ _)
  rw [cast_dis]
  unfold Frame.fdn
  rw [Frame.cast_fd, Frame.cast_fd, Frame.cast_fd, F.shift_lab', Nat.add_zero]
  change F.eV * (F.pos (F.lab a) - F.pos (F.lab i)) = _
  ring

private theorem lab_ne (F : Frame n) {a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    F.lab a ≠ F.lab b :=
  fun hx ↦ hne (Frame.nat_unique ha hb ((F.lab_eq_iff _ _).mp hx))

private theorem num_at (F : Frame n) {i a : ℕ} (hi : i < n) (ha : a < n) :
    (F.shift i).num (F.lab a) = rel n i a := by
  rw [Frame.shift_num', (F.num_eq_iff _ _).mpr rfl, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ha]

/-- The non-initial terminals of V follow the orientation of its even arc. -/
private theorem second (T : TrialData F k r i j) {a : ℕ} (ha : a < k) (hai : a ≠ i)
    (h : (if a = j then true else vLessB r i j a j) = true) :
    (F.shift i).onH (j-i) (true, F.π (F.lab a)) ∧
    (F.shift i).hpos (j-i) (true, F.π (F.lab a)) = 1 + vStep F r i j a ∧
    0 < vStep F r i j a ∧ vStep F r i j a ≤ ((F.shift i).D 0 (j-i)).natAbs := by
  have hi := (T.ij.trans T.jk).trans_le T.kn
  have hn := ha.trans_le T.kn
  have he := lab_ne F hn hi hai
  have hlo : 0 < vStep F r i j a := by
    have := dis_lt F i a
    have := dis_pos F hi hn hai.symm
    unfold vStep
    split <;> omega
  obtain ⟨hd, hj⟩ := vArc T
  have hup : vStep F r i j a ≤ ((F.shift i).D 0 (j-i)).natAbs := by
    rw [← hj]
    split at h
    next hj' => rw [hj']
    next => exact (vLess T ha T.jk hai T.ij.ne.symm h).le
  have hz : (F.shift i).D 0 (j-i) ≠ 0 := by omega
  change (F.shift i).onH (j-i) (true, (F.shift i).π (F.lab a)) ∧
    (F.shift i).hpos (j-i) (true, (F.shift i).π (F.lab a)) = _ ∧ _
  simp only [Frame.onH, Frame.hpos, Equiv.symm_apply_apply, Frame.shift_lab', Nat.add_zero,
    he, false_or, ite_false, fd_at]
  refine ⟨?_, ?_, hlo, hup⟩
  · unfold vStep at hup
    split at hup <;> omega
  · unfold vStep
    split_ifs <;> omega

private theorem valid (T : TrialData F k r i j) {t : ℕ} (h : validB k r i j t = true) :
    (F.shift i).onH (j-i) (token F k t) ∧
    Placed F k r i j ((F.shift i).D 0 (j-i)).natAbs t (piece k i t)
      ((F.shift i).hpos (j-i) (token F k t)) := by
  have ij := T.ij
  have jk := T.jk
  have kn := T.kn
  have hi := (ij.trans jk).trans_le kn
  unfold validB at h
  dsimp only at h
  split at h
  next ha =>
    have hn := ha.trans_le kn
    split at h
    next hai =>
      by_cases ht : t % 2 = 0
      · simp [token, label, piece, ht, hai, ij.trans jk, Frame.onH, Frame.hpos, Frame.shift_lab']
        exact .firstU
      · have hv : t % 2 = 1 := by omega
        have pi : F.π = (F.shift i).π := rfl
        simp [token, label, piece, hv, hai, ij.trans jk, pi, Frame.onH, Frame.hpos, Frame.shift_lab']
        exact .firstV
    next hai =>
      split at h
      next ht =>
        rw [decide_eq_true_eq] at h
        have he := lab_ne F hn hi hai
        simp only [token, label, piece, ht, ha, hai, ite_true, ite_false, ne_eq, not_true,
          not_le.mpr ha, Frame.onH, Frame.hpos, Frame.shift_lab', Nat.add_zero, he, false_or,
          num_at F hi hn, rel]
        rcases h with hj | hl
        · rw [ite_eq_left (show i ≤ t / 2 by omega), ite_eq_right (show ¬ t / 2 < i by omega),
            show t / 2 - i - (j-i) = t / 2 - j by omega]
          exact ⟨by omega, .late hj ha⟩
        · rw [ite_eq_right (not_le.mpr hl), ite_eq_left hl,
            show t / 2 + n - i - (j-i) = t / 2 + n - j by omega]
          exact ⟨by omega, .early⟩
      next ht =>
        obtain ⟨hon, hp, hlo, hup⟩ := second T ha hai h
        simp only [token, label, piece, ht, ha, hai, ite_true, ite_false, ite_eq_left ht, hp]
        exact ⟨hon, .second ha hai hlo hup⟩
  next ha =>
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht, ho⟩ := h
    obtain ⟨hl, hn⟩ := rank_bounds T ho
    have he := lab_ne F hn hi (by omega)
    simp only [token, label, piece, ht, ha, show t / 2 ≠ i by omega, ite_true, ite_false,
      ne_eq, not_true, le_of_not_gt ha, Frame.onH, Frame.hpos, Frame.shift_lab', Nat.add_zero,
      he, false_or, num_at F hi hn, rel, show i ≤ rank F (t / 2 - k) by omega]
    rw [show rank F (t / 2 - k) - i - (j-i) = rank F (t / 2 - k) - j by omega]
    exact ⟨by omega, .outside hl hn⟩

end Terminal

/-- The vertex certified as a second mark is on H and distinct from every start. -/
theorem TrialData.mark (T : TrialData F k r i j) {t : ℕ} (ht : markB k r i j t = true) :
    (F.shift i).onH (j-i) (token F k t) ∧
    ∀ a, token F k t ≠ (F.shift i).start (j-i) a := by
  rw [markB, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hti, htj⟩, hv⟩ := ht
  refine ⟨(valid T hv).1, ?_⟩
  have ij := T.ij
  have jk := T.jk
  have kn := T.kn
  have hne : label F k (t / 2) ≠ F.lab i ∧ label F k (t / 2) ≠ F.lab j := by
    unfold label
    split
    next ha =>
      exact ⟨lab_ne F (ha.trans_le kn) (by omega) hti, lab_ne F (ha.trans_le kn) (by omega) htj⟩
    next ha =>
      simp only [validB, ha, ite_false, Bool.and_eq_true] at hv
      obtain ⟨hl, hn⟩ := rank_bounds T hv.2
      exact ⟨lab_ne F hn (by omega) (by omega), lab_ne F hn (by omega) (by omega)⟩
  have di : i + (j-i) = j := by omega
  have pi : (F.shift i).π = F.π := rfl
  intro a
  unfold token
  split <;> fin_cases a <;>
    simp [Frame.start, Frame.uv, Frame.vv, Frame.shift_lab', di, pi, hne.1, hne.2]

/-- Every checked comparison in the recorded order holds on the actual circuit. -/
theorem TrialData.before (T : TrialData F k r i j) {R : List (ℕ × ℕ)} {s t : ℕ}
    (hr : ∀ e ∈ R, rank F e.1 < rank F e.2)
    (hst : beforeB k r i j R s t = true) :
    (F.shift i).hpos (j-i) (token F k s) < (F.shift i).hpos (j-i) (token F k t) := by
  rw [beforeB, Bool.and_eq_true, Bool.and_eq_true] at hst
  obtain ⟨⟨hs, ht⟩, h⟩ := hst
  have ps := (valid T hs).2
  have pt := (valid T ht).2
  split at h
  next he =>
    rw [← he] at pt
    exact ps.within pt hr (vLess T) h T.jk T.kn
  next =>
    exact ps.ordered pt (of_decide_eq_true h) T.jk T.kn

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
