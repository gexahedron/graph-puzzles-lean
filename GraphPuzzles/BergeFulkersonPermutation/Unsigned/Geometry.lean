module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Code

@[expose] public section

/-!
# Forward distances and the two-bit code

A change of base subtracts the old position of the new base modulo the rim length.
Since the rim is odd, passing that base changes the parity of the sum of two distances.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n k r a b c : ℕ}

section Distances

variable (F : Frame n)

theorem fdn_lt (a : ℕ) : F.fdn a < n := F.fd_lt' _

theorem fdn_inj (ha : a < n) (hb : b < n) (h : F.fdn a = F.fdn b) : a = b :=
  Frame.nat_unique ha hb ((F.lab_eq_iff a b).mp (F.fd_inj' _ _ h))

theorem dis_lt (a b : ℕ) : dis F a b < n :=
  Frame.rel_lt (fdn_lt F a) (fdn_lt F b)

theorem cast_dis (a b : ℕ) :
    (dis F a b : ZMod n) = (F.fdn b : ZMod n) - F.fdn a :=
  Frame.cast_rel (fdn_lt F a)

theorem dis_inj (a : ℕ) (hb : b < n) (hc : c < n)
    (h : dis F a b = dis F a c) : b = c := by
  have t := cast_dis F a b
  rw [h, cast_dis] at t
  exact fdn_inj F hb hc (Frame.nat_unique (fdn_lt F _) (fdn_lt F _) (sub_left_inj.mp t).symm)

theorem dis_pos (ha : a < n) (hb : b < n) (hab : a ≠ b) : 0 < dis F a b := by
  have ne : F.fdn a ≠ F.fdn b := fun h => hab (fdn_inj F ha hb h)
  have := fdn_lt F a
  unfold dis rel
  split <;> omega

theorem dis_sum (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    dis F a b + dis F b a = n := by
  have ne : F.fdn a ≠ F.fdn b := fun h => hab (fdn_inj F ha hb h)
  have := fdn_lt F a
  have := fdn_lt F b
  unfold dis rel
  split_ifs <;> omega

theorem dis_rel (a b c : ℕ) :
    dis F b c = rel n (dis F a b) (dis F a c) := by
  apply Frame.nat_unique (dis_lt F _ _) (Frame.rel_lt (dis_lt F _ _) (dis_lt F _ _))
  rw [cast_dis, Frame.cast_rel (dis_lt F a b), cast_dis, cast_dis]
  ring

theorem dis_shift (a b : ℕ) : (F.shift a).fdn b = dis F a (a + b) := by
  apply Frame.nat_unique (fdn_lt _ _) (dis_lt _ _ _)
  rw [cast_dis]
  unfold Frame.fdn
  rw [Frame.cast_fd, Frame.cast_fd, Frame.cast_fd, F.shift_lab', F.shift_lab', Nat.add_zero]
  change F.eV * (F.pos (F.lab (a + b)) - F.pos (F.lab a)) = _
  ring

theorem shift_dis (s a b : ℕ) :
    dis (F.shift s) a b = dis F (s + a) (s + b) := by
  change rel n _ _ = _
  rw [dis_shift, dis_shift, ← dis_rel]

theorem dis_flip (a b : ℕ) : dis F.flip a b = dis F b a := by
  have hv : F.flip.eV = -F.eV := by
    unfold Frame.eV Frame.flip
    cases F.fwdV <;> simp
  apply Frame.nat_unique (dis_lt _ _ _) (dis_lt _ _ _)
  rw [cast_dis, cast_dis]
  unfold Frame.fdn
  rw [Frame.cast_fd, Frame.cast_fd, Frame.cast_fd, Frame.cast_fd, hv]
  change -F.eV * (F.pos (F.lab b) - F.pos (F.lab 0)) -
    -F.eV * (F.pos (F.lab a) - F.pos (F.lab 0)) = _
  ring

theorem flip_fdn (a : ℕ) : F.flip.fdn a = dis F a 0 := by
  have hz : F.flip.fdn 0 = 0 := by
    apply Frame.nat_unique (fdn_lt _ _) F.i.pos
    rw [Frame.fdn, Frame.cast_fd, sub_self, mul_zero, Nat.cast_zero]
  have h := dis_flip F 0 a
  unfold dis at h
  simpa only [hz, dis, rel, zero_le, ite_true, Nat.sub_zero] using h

theorem tag_reverse (ho : n % 2 = 1) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (tag n (dis F a b) ^^^ 1) = tag n (dis F b a) := by
  have h := dis_sum F ha hb hab
  have hpar : dis F a b % 2 = 0 ∨ dis F a b % 2 = 1 := by omega
  unfold tag
  have hiff : dis F a b = 1 ∨ dis F a b = n - 1 ↔
      dis F b a = 1 ∨ dis F b a = n - 1 := by omega
  rw [if_congr hiff rfl rfl]
  rcases hpar with hpar | hpar <;> rw [hpar] <;> split
  all_goals first | rw [show dis F b a % 2 = 1 by omega]; decide
                  | rw [show dis F b a % 2 = 0 by omega]; decide

theorem dis_p (hn : 3 ≤ n) (a : ℕ) : dis F a (F.p a) = 1 := by
  apply Frame.nat_unique (dis_lt _ _ _) (by omega)
  rw [cast_dis]
  unfold Frame.fdn Frame.p
  rw [F.lab_num', F.fd_up', ZMod.natCast_mod, Nat.cast_add]
  ring

theorem dis_m (hn : 3 ≤ n) (a : ℕ) : dis F a (F.m a) = n - 1 := by
  apply Frame.nat_unique (dis_lt _ _ _) (by omega)
  rw [cast_dis]
  unfold Frame.fdn Frame.m
  rw [F.lab_num', F.fd_dn', ZMod.natCast_mod, Nat.cast_add]
  ring

theorem p_dis (hn : 3 ≤ n) (hb : b < n) : F.p a = b ↔ dis F a b = 1 := by
  constructor
  · rintro rfl
    exact dis_p F hn a
  · intro h
    exact dis_inj F a (F.num_lt' _) hb ((dis_p F hn a).trans h.symm)

theorem m_dis (hn : 3 ≤ n) (hb : b < n) : F.m a = b ↔ dis F a b = n - 1 := by
  constructor
  · rintro rfl
    exact dis_m F hn a
  · intro h
    exact dis_inj F a (F.num_lt' _) hb ((dis_m F hn a).trans h.symm)

end Distances

namespace Models

variable {F : Frame n} (hM : Models F k r)
include hM

theorem parity (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    edge r a b % 2 = dis F a b % 2 := by
  rw [hM a b ha hb hab]
  unfold tag
  split <;> omega

theorem three (hn : 3 ≤ n) (ho : n % 2 = 1) (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    edge r a b = 3 ↔ dis F a b = 1 := by
  rw [hM a b ha hb hab]
  unfold tag
  split <;> omega

theorem two (hn : 3 ≤ n) (ho : n % 2 = 1) (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    edge r a b = 2 ↔ dis F a b = n - 1 := by
  rw [hM a b ha hb hab]
  unfold tag
  split <;> omega

theorem between (ho : n % 2 = 1) (hk : k ≤ n) (ha : a < k) (hb : b < k) (hc : c < k)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    betweenB r a b c = true ↔ dis F a b < dis F a c := by
  have h1 := hM.parity ha hb hab
  have h2 := hM.parity hb hc hbc
  have h3 := hM.parity ha hc hac
  have ne : dis F a b ≠ dis F a c :=
    fun h => hbc (dis_inj F a (hb.trans_le hk) (hc.trans_le hk) h)
  have h4 := dis_lt F a b
  rw [dis_rel F a b c] at h2
  rw [betweenB, decide_eq_true_eq]
  unfold rel at h2
  split at h2 <;> omega

theorem triangle (ho : n % 2 = 1) (hk : k ≤ n) (ha : a < k) (hb : b < k) (hc : c < k)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hbetween : betweenB r a b c = true) : edge r a c ≠ 3 := by
  have h := (hM.between ho hk ha hb hc hab hbc hac).mp hbetween
  have hp := dis_pos F (ha.trans_le hk) (hb.trans_le hk) hab
  intro hx
  have hc' := (hM.three (by omega) ho ha hc hac).mp hx
  omega

end Models

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
