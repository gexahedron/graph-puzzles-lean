module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Geometry
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.PathCore
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.PathDefs

@[expose] public section

/-!
# Reading doubled paths in a finite window

The verifier can use a label known by its number or a neighbour slot on V.
A slot need not be outside the window. An equality or inequality with an
active label must be justified by the adjacency bits of the record.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n k r i j a b s t : ℕ} {F : Frame n}

private theorem slot_iff (T : TrialData F k r i j) {e : ℕ} (he : e / 2 < k) (hb : b < k) :
    rank F e = b ↔ edge r (e/2) b = 3 - e % 2 := by
  have hn := T.hyp.2.1
  have ho := T.hyp.1
  have hbn := hb.trans_le T.kn
  by_cases hab : e / 2 = b
  · have hz : dis F b b = 0 := by simp [dis, rel]
    unfold rank
    rw [hab]
    split_ifs
    · rw [p_dis F hn hbn, hz]
      simp [edge]
      omega
    · rw [m_dis F hn hbn, hz]
      simp [edge]
      omega
  unfold rank
  split_ifs with h
  · rw [p_dis F hn hbn, h, Nat.sub_zero, T.model.three hn ho he hb hab]
  · rw [m_dis F hn hbn, show e % 2 = 1 by omega, show 3 - 1 = 2 by decide,
      T.model.two hn ho he hb hab]

private theorem label_ne (T : TrialData F k r i j) (ha : pathInactive k r i j a = true) :
    label F k a ≠ F.lab i ∧ label F k a ≠ F.lab j := by
  have A := Frame.frameStatement n F T.hyp.1 T.hyp.2.1
  have ik := T.ij.trans T.jk
  have jk := T.jk
  have kn := T.kn
  have ne {x y : ℕ} (hx : x < n) (hy : y < k) (h : x ≠ y) : F.lab x ≠ F.lab y := by
    intro he
    have := (A.lab_inj x y).mp he
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (hy.trans_le kn)] at this
    exact h this
  by_cases hk : a < k
  · simp only [pathInactive, hk, ↓reduceIte, decide_eq_true_eq] at ha
    rw [label, ite_eq_left hk]
    exact ⟨ne (by omega) ik ha.1, ne (by omega) jk ha.2⟩
  · simp only [pathInactive, hk, ↓reduceIte, decide_eq_true_eq] at ha
    have hr : rank F (a-k) < n := by unfold rank; split <;> exact F.num_lt' _
    rw [label, ite_eq_right hk]
    exact ⟨ne hr ik (mt (slot_iff T ha.1 ik).mp ha.2.1),
      ne hr jk (mt (slot_iff T ha.1 jk).mp ha.2.2)⟩

private theorem path_spoke (hD : DAdjStatement) (T : TrialData F k r i j)
    (h : pathInactive k r i j a = true) :
    DAdj F.π ((F.shift i).mult (j-i)) (false, label F k a) (true, F.π (label F k a)) := by
  have hl := T.len
  have hn := T.jk.trans_le T.kn
  have ij := T.ij
  obtain ⟨h₁, h₂⟩ := label_ne T h
  apply (hD n (F.shift i) (j-i) T.hyp.1 (by omega) (by omega)).1
  · rwa [F.shift_lab', Nat.add_zero]
  · rwa [F.shift_lab', Nat.add_sub_of_le ij.le]

private theorem path_u (hD : DAdjStatement) (T : TrialData F k r i j)
    (h : pathU i j a b = true) :
    DAdj F.π ((F.shift i).mult (j-i)) (false, label F k a) (false, label F k b) := by
  rw [pathU, decide_eq_true_eq] at h
  obtain ⟨hi, hj, he, rfl⟩ := h
  have hl := T.len
  have hn := T.jk.trans_le T.kn
  have jk := T.jk
  have e := (hD n (F.shift i) (j-i) T.hyp.1 (by omega) (by omega)).2.1
    ((a-i)/2) (by omega)
  simp only [Frame.uv, F.shift_lab', show i + 2 * ((a-i)/2) = a by omega,
    show i + (2 * ((a-i)/2) + 1) = a+1 by omega] at e
  simp only [label, show a < k by omega, show a+1 < k by omega, ↓reduceIte]
  exact e

private theorem path_target (T : TrialData F k r i j) (ha : a < k) (dir : Bool)
    (h : let d := if dir then 0 else 1
         (b < k ∧ a ≠ b ∧ edge r a b = 3 - d) ∨ b = k + (2*a + d)) :
    label F k b = nextV F (F.lab a) dir := by
  let d : ℕ := if dir then 0 else 1
  have hd : d ≤ 1 := by unfold d; split <;> omega
  have hh : label F k b = F.lab (rank F (2*a + d)) := by
    rcases h with ⟨hb, -, he⟩ | he
    · have hq : (2*a+d)/2 = a := by omega
      have hr : rank F (2*a+d) = b := by
        rw [slot_iff T (by omega) hb, hq, show (2*a+d)%2 = d by omega]
        exact he
      rw [hr, label, ite_eq_left hb]
    · change b = k + (2*a + d) at he
      rw [label, ite_eq_right (by omega), he, Nat.add_sub_cancel_left]
  rw [hh]
  cases dir <;> simp [rank, d, nextV, Frame.p, Frame.m, F.lab_num',
    show (2*a+1)%2 = 1 by omega, show (2*a+1)/2 = a by omega]

private theorem path_arc (T : TrialData F k r i j) (ha : a < k)
    (h : a = i ∨ a = j ∨ betweenB r i a j = decide (edge r i j % 2 = 1)) :
    inArc (dis F i j) (dis F i a) := by
  have hi := T.ij.trans T.jk
  by_cases hai : a = i
  · exact Or.inl (by simp [hai, dis, rel])
  apply Or.inr
  by_cases haj : a = j
  · simp [haj]
  have hx := (h.resolve_left hai).resolve_left haj
  have he := T.model.between T.hyp.1 T.kn hi ha T.jk (Ne.symm hai) haj T.ij.ne
  rw [hx, decide_eq_true_eq, T.model.parity hi T.jk T.ij.ne] at he
  split
  · exact (he.mp (by assumption)).le
  · exact le_of_not_gt (mt he.mpr (by assumption))

private theorem path_dir (T : TrialData F k r i j) (ha : a < k) :
    goUp (dis F i j) (dis F i a) = pathDir r i j a := by
  have hi := T.ij.trans T.jk
  by_cases hai : a = i
  · simp [goUp, pathDir, hai, T.model.parity hi T.jk T.ij.ne, show dis F i i = 0 by simp [dis, rel]]
  · have hp := dis_pos F (hi.trans_le T.kn) (ha.trans_le T.kn) (Ne.symm hai)
    simp [goUp, pathDir, hai, hp.ne', T.model.parity hi ha (Ne.symm hai)]

private theorem path_v (hD : DAdjStatement) (T : TrialData F k r i j)
    (h : pathV k r i j a b = true) :
    DAdj F.π ((F.shift i).mult (j-i)) (true, F.π (label F k a)) (true, F.π (label F k b)) := by
  simp only [pathV, decide_eq_true_eq] at h
  obtain ⟨hi, hj, hx, ht⟩ := h
  have ha := hj.trans_lt T.jk
  have hl := T.len
  have hn := T.jk.trans_le T.kn
  have ij := T.ij
  have hd : (F.shift i).fdn (j-i) = dis F i j := by
    rw [dis_shift, Nat.add_sub_of_le ij.le]
  have hda : (F.shift i).fd (F.lab a) = dis F i a := by
    have e := dis_shift F i (a-i)
    rwa [Frame.fdn, F.shift_lab', Nat.add_sub_of_le hi] at e
  have hh : inArc ((F.shift i).fdn (j-i)) ((F.shift i).fd (F.lab a)) := by
    rw [hd, hda]
    exact path_arc T ha hx
  have e := arcDAdj (F.shift i) hD T.hyp.1 T.hyp.2.1 (by omega) (by omega) (F.lab a) hh
  rw [hd, hda, path_dir T ha] at e
  rw [path_target T ha (pathDir r i j a) ht, label, ite_eq_left ha]
  exact e

theorem pathStep_sound (hD : DAdjStatement) (T : TrialData F k r i j)
    (h : pathStep k r i j s t = true) :
    DAdj F.π ((F.shift i).mult (j-i)) (token F k s) (token F k t) := by
  simp only [pathStep] at h
  unfold token
  split_ifs at h ⊢
  · exact path_u hD T h
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← h.1]
    exact path_spoke hD T h.2
  · exact path_v hD T h

theorem pathTail_sound (hD : DAdjStatement) {ps : List ℕ} (T : TrialData F k r i j)
    (h : pathTail k r i j t s ps = true) :
    DJoin F.π ((F.shift i).mult (j-i)) (token F k s) (token F k t) := by
  induction ps generalizing s with
  | nil =>
    rw [pathTail, decide_eq_true_eq] at h
    subst s
    exact .refl
  | cons u us ih =>
    rw [pathTail, Bool.and_eq_true, Bool.or_eq_true] at h
    refine Relation.ReflTransGen.head ?_ (ih h.2)
    rcases h.1 with h | h
    · exact pathStep_sound hD T h
    · exact reverseDAdj (pathStep_sound hD T h)

/-- Every accepted list joins its two specified vertices by doubled edges. -/
theorem path_sound (hD : DAdjStatement) {ps : List ℕ} (T : TrialData F k r i j)
    (h : pathB k r i j s t ps = true) :
    DJoin F.π ((F.shift i).mult (j-i)) (token F k s) (token F k t) := by
  cases ps with
  | nil => simp [pathB] at h
  | cons u us =>
    rw [pathB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]
    exact pathTail_sound hD T h.2

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
