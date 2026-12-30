module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Code

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n : ℕ}

/-- The first k−1 labels occupy the low bits. -/
def pref (k r : ℕ) : ℕ := r % 2 ^ ((k-1) * (k-2))

/-- Drop the first digit of each row. -/
def shave (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => shave r j +
      ((((r >>> ((j+1)*j + 2)) % 2 ^ (2*j))) <<< (j*(j-1)))

/-- Code on the last k−1 labels, numbered anew from zero. -/
def suff (k r : ℕ) : ℕ := shave r (k-1)

/-- The last row contains the new digit followed by the last row of the suffix. -/
def extend (k p s e : ℕ) : ℕ :=
  p + ((e + 4 * (s >>> ((k-1)*(k-2)))) <<< (k*(k-1)))

/-- Digits for all pairs with given larger index, least significant first. -/
def frRow (F : Frame n) : ℕ → ℕ
  | 0 => 0
  | j+1 => tag n (dis F 0 (j+1)) + 4 * frRow (F.shift 1) j

/-- Concatenation of the rows in order of increasing larger index. -/
def record (F : Frame n) : ℕ → ℕ
  | 0 => 0
  | j+1 => record F j + (frRow F j <<< (j*(j-1)))

theorem shift_shift (F : Frame n) (i j : ℕ) :
    (F.shift i).shift j = F.shift (i+j) := by
  change ({ F.shift i with i := (F.shift i).lab j } : Frame n) = _
  rw [F.shift_lab']
  rfl

theorem shift_n (F : Frame n) : F.shift n = F := by
  have hn : F.lab n = F.i := by
    apply Frame.fin_unique
    rw [F.cast_lab]
    simp
  unfold Frame.shift
  rw [hn]

theorem shift_zero (F : Frame n) : F.shift 0 = F := by
  have h : F.lab 0 = F.i := by
    apply Frame.fin_unique
    rw [F.cast_lab]
    simp
  unfold Frame.shift
  rw [h]

private theorem tag_bound (n d : ℕ) : tag n d < 4 := by
  unfold tag
  split <;> omega

private theorem width_succ (j : ℕ) :
    (j+1) * (j+1-1) = j * (j-1) + 2*j := by
  cases j with
  | zero => rfl
  | succ j => simp only [Nat.add_sub_cancel]; ring

theorem frRow_lt (F : Frame n) (j : ℕ) : frRow F j < 2 ^ (2*j) := by
  induction j generalizing F with
  | zero => simp [frRow]
  | succ j ih =>
    rw [frRow, Nat.mul_add, Nat.mul_one, pow_add, show 2 ^ 2 = (4:ℕ) by decide]
    have := tag_bound n (dis F 0 (j+1))
    have := ih (F.shift 1)
    omega

theorem record_lt (F : Frame n) (k : ℕ) : record F k < 2 ^ (k * (k-1)) := by
  induction k with
  | zero => simp [record]
  | succ j ih =>
    rw [record, Nat.shiftLeft_eq, width_succ, Nat.add_comm (j*(j-1)), pow_add]
    have h := Nat.mul_le_mul_right (2^(j*(j-1))) (frRow_lt F j)
    rw [Nat.succ_mul] at h
    omega

theorem pref_record (F : Frame n) (k : ℕ) :
    pref (k+1) (record F (k+1)) = record F k := by
  unfold pref
  rw [record, Nat.shiftLeft_eq, Nat.add_sub_cancel,
      show k+1-2 = k-1 by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (record_lt F k)]

theorem record_last (F : Frame n) (k : ℕ) :
    record F (k+1) >>> (k*(k-1)) = frRow F k := by
  rw [record, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (record_lt F k), zero_add]

theorem record_mod (F : Frame n) {j k : ℕ} (hj : j ≤ k) :
    record F k % 2 ^ (j*(j-1)) = record F j := by
  induction k, hj using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (record_lt F j)
  | succ k h ih =>
    have hd := Nat.pow_dvd_pow 2 (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
    have hp : record F (k+1) % 2 ^ (k*(k-1)) = record F k := by
      simpa only [pref, Nat.add_sub_cancel, show k+1-2 = k-1 by omega] using pref_record F k
    rw [← Nat.mod_mod_of_dvd _ hd, hp, ih]

theorem record_row (F : Frame n) {j k : ℕ} (hj : j < k) :
    (record F k >>> (j*(j-1))) % 2 ^ (2*j) = frRow F j := by
  rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add,
      ← width_succ, record_mod F (Nat.succ_le_of_lt hj), ← Nat.shiftRight_eq_div_pow, record_last]


private theorem shaveDigit (F : Frame n) (k j : ℕ) (h : j+1 < k) :
    (record F k >>> ((j+1)*j + 2)) % 2 ^ (2*j) = frRow (F.shift 1) j := by
  have hr := record_row F h
  rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.add_comm (2*j),
      pow_add, show 2 ^ 2 = (4:ℕ) by decide, frRow] at hr
  rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 2,
      show 2 ^ 2 = (4:ℕ) by decide, ← Nat.mod_mul_right_div_self, hr,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (tag_bound _ _), zero_add]

theorem shave_record (F : Frame n) {k j : ℕ} (hj : j < k) :
    shave (record F k) j = record (F.shift 1) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [shave, ih (by omega), shaveDigit F k j hj, record]

theorem suff_record (F : Frame n) (k : ℕ) :
    suff (k+1) (record F (k+1)) = record (F.shift 1) k := by
  rw [suff, Nat.add_sub_cancel, shave_record F (Nat.lt_succ_self k)]

theorem overlap_record (F : Frame n) (k : ℕ) :
    suff k (record F k) = pref k (record (F.shift 1) k) := by
  cases k with
  | zero => rfl
  | succ k => rw [suff_record, pref_record]

theorem edge_record_zero (F : Frame n) {k : ℕ} (hk : 0 < k) :
    edge (record F (k+1)) 0 k = tag n (dis F 0 k) := by
  simp only [edge, hk, ↓reduceIte, Nat.mul_zero, Nat.add_zero, record_last]
  cases k with
  | zero => omega
  | succ k =>
    rw [frRow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (tag_bound _ _)]

theorem extend_record (F : Frame n) (k : ℕ) (hk : 0 < k) :
    record F (k+1) = extend k (record F k) (record (F.shift 1) k)
      (edge (record F (k+1)) 0 k) := by
  rw [edge_record_zero F hk, record, extend]
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel, show k+1-2 = k-1 by omega, record_last, frRow]

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
