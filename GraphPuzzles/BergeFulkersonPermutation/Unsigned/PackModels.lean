module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Pack
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Geometry

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n : ℕ}
private theorem digit_mod (r a b : ℕ) (h : a < b) :
    ((r % 2 ^ (2*b)) >>> (2*a)) % 4 = (r >>> (2*a)) % 4 := by
  have hd : 2^(2*a) * 4 ∣ 2^(2*b) := by
    rw [show (4:ℕ) = 2 ^ 2 by decide, ← pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

private theorem digit_succ (x y a : ℕ) (hx : x < 4) :
    ((x + 4*y) >>> (2*(a+1))) % 4 = (y >>> (2*a)) % 4 := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2*a), Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow _ 2, show 2 ^ 2 = (4:ℕ) by decide,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx, zero_add]

private theorem row_digit (F : Frame n) {a b : ℕ} (h : a < b) :
    (frRow F b >>> (2*a)) % 4 = tag n (dis F a b) := by
  induction a generalizing F b with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      rw [frRow, Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by unfold tag; split <;> omega)]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [frRow, digit_succ _ _ _ (by unfold tag; split <;> omega), ih (F.shift 1) (by omega),
          shift_dis, Nat.add_comm 1 a, Nat.add_comm 1 b]

theorem edge_record_lt (F : Frame n) {k a b : ℕ} (h : a < b) (hb : b < k) :
    edge (record F k) a b = tag n (dis F a b) := by
  rw [edge, ite_eq_left h, Nat.shiftRight_add, ← digit_mod _ a b h,
      record_row F hb, row_digit F h]

theorem models_record (F : Frame n) (k : ℕ) (hn : n % 2 = 1) (hk : k ≤ n) :
    Models F k (record F k) := by
  intro a b ha hb hab
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact edge_record_lt F h hb
  · have hh : edge (record F k) a b = edge (record F k) b a ^^^ 1 := by
      simp only [edge, h, Nat.not_lt_of_ge h.le, ↓reduceIte]
    rw [hh, edge_record_lt F h ha, tag_reverse F hn (lt_of_lt_of_le hb hk)
        (lt_of_lt_of_le ha hk) hab.symm]

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
