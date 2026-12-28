module

public import GraphPuzzles.BergeFulkersonPermutation.FrameBasic

@[expose] public section

/-!
# Frames: the calculus

`frameStatement`: every field of `FrameApi` holds for rims of odd length. Each identity is
checked on residues modulo `n` and then lifted by the uniqueness lemmas of `FrameBasic`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Frame

variable {n : ℕ} (F : Frame n)

/-! ### Displacements and neighbours -/

theorem D_anti' (hn : n % 2 = 1) (j k : ℕ) : F.D k j = -F.D j k := by
  have h1 := F.D_even' hn j k
  have h2 := F.D_lt' j k
  apply F.D_eq_of_cast hn _ _ (by omega) (by omega)
  rw [Int.cast_neg, cast_D]; ring

theorem D_eq_zero' (hn : n % 2 = 1) (j k : ℕ) : F.D j k = 0 ↔ j % n = k % n := by
  rw [← ZMod.natCast_eq_natCast_iff', ← lab_eq_iff F]
  constructor
  · intro h
    have h' := F.cast_D j k
    rw [h, Int.cast_zero] at h'
    apply F.pos_inj
    linear_combination -F.eV * h' - (F.pos (F.lab j) - F.pos (F.lab k)) * F.eV_sq
  · intro h
    apply F.D_eq_of_cast hn _ _ (by omega) (by omega)
    rw [h]; simp

theorem D_chain' (hn : n % 2 = 1) (j k l : ℕ) : ∃ q : ℤ, (q = 0 ∨ q = 1 ∨ q = -1) ∧
    F.D j l = F.D j k + F.D k l + 2 * n * q := by
  have h1 := F.D_even' hn j k
  have h2 := F.D_even' hn k l
  have h3 := F.D_even' hn j l
  have b1 := F.D_lt' j k
  have b2 := F.D_lt' k l
  have b3 := F.D_lt' j l
  obtain ⟨q, hq⟩ := int_diff (n := n) (a := F.D j k + F.D k l) (b := F.D j l) (by
    rw [Int.cast_add, cast_D, cast_D, cast_D]; ring)
  have hs := small_mul (n := n) (q := q) (c := 2) (by omega) (by linarith) (by linarith)
  obtain h | h | h | h | h : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by omega
  · exact ⟨-1, by omega, by subst h; omega⟩
  · subst h; omega
  · exact ⟨0, by omega, by subst h; omega⟩
  · subst h; omega
  · exact ⟨1, by omega, by subst h; omega⟩

theorem up_eq_iff (hn : n % 2 = 1) (j k : ℕ) : F.up (F.lab j) = F.lab k ↔ F.D j k = n - 1 := by
  constructor
  · intro h
    apply F.D_eq_of_cast hn _ _ (by omega) (by omega)
    rw [← h, pos_up]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, Int.cast_one]
    linear_combination F.eV_sq
  · intro h
    have h' := F.cast_D j k
    rw [h] at h'
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, Int.cast_one] at h'
    apply F.pos_inj
    rw [pos_up]
    linear_combination -F.eV * h' - (F.pos (F.lab j) - F.pos (F.lab k)) * F.eV_sq

theorem p_iff' (hn : n % 2 = 1) (j k : ℕ) : F.p j = k % n ↔ F.D j k = n - 1 := by
  rw [p, num_eq_iff, up_eq_iff F hn]

theorem dn_eq_iff (j k : Fin n) : F.dn j = k ↔ F.up k = j := by
  constructor
  · rintro rfl
    apply F.pos_inj
    rw [pos_up, pos_dn]; ring
  · rintro rfl
    apply F.pos_inj
    rw [pos_dn, pos_up]; ring

theorem p_m' (j k : ℕ) : F.p j = k % n ↔ F.m k = j % n := by
  rw [p, m, num_eq_iff, num_eq_iff, dn_eq_iff]

theorem m_iff' (hn : n % 2 = 1) (j k : ℕ) : F.m j = k % n ↔ F.D j k = 1 - n := by
  rw [← p_m', p_iff' F hn, D_anti' F hn]
  omega

theorem num_inj {j k : Fin n} (h : F.num j = F.num k) : j = k := by
  rw [← F.lab_num' j, h, lab_num']

theorem up_ne_dn (hn : n % 2 = 1) (h3 : 3 ≤ n) (j : Fin n) : F.up j ≠ F.dn j := by
  intro h
  have h' : F.pos (F.up j) = F.pos (F.dn j) := by rw [h]
  rw [pos_up, pos_dn] at h'
  have h2 : ((2 : ℕ) : ZMod n) = (0 : ℕ) := by
    push_cast
    linear_combination F.eV * h' - 2 * F.eV_sq
  have := nat_unique (by omega) (by omega) h2
  omega

theorem p_inj' (j k : ℕ) (h : F.p j = F.p k) : j % n = k % n := by
  have h1 : F.up (F.lab j) = F.up (F.lab k) := F.num_inj h
  have h2 : F.lab j = F.lab k := by
    apply F.pos_inj
    have h3 := F.pos_up (F.lab j)
    rw [h1, pos_up] at h3
    exact (add_right_cancel h3).symm
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 ((F.lab_eq_iff j k).1 h2)

theorem m_inj' (j k : ℕ) (h : F.m j = F.m k) : j % n = k % n := by
  have h1 : F.dn (F.lab j) = F.dn (F.lab k) := F.num_inj h
  have h2 : F.lab j = F.lab k := by
    rw [← (F.dn_eq_iff (F.lab j) _).1 h1, (F.dn_eq_iff (F.lab k) _).1 rfl]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 ((F.lab_eq_iff j k).1 h2)

/-! ### Forward distances on the second rim -/

theorem fdn_eq' (hn : n % 2 = 1) (k : ℕ) : (F.fdn k : ℤ) =
    if F.D 0 k = 0 then 0 else if F.D 0 k < 0 then -F.D 0 k else n - F.D 0 k := by
  have b := F.D_lt' 0 k
  have hf : F.fdn k < n := F.fd_lt' _
  obtain ⟨q, hq⟩ := int_diff (n := n) (a := (F.fdn k : ℤ)) (b := -F.D 0 k) (by
    rw [Int.cast_neg, cast_D, Int.cast_natCast, fdn, cast_fd]; ring)
  have hs := small_mul (n := n) (q := q) (c := 1) (by omega) (by linarith) (by linarith)
  obtain h | h | h : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  all_goals subst h; split_ifs <;> omega

theorem fdn_zero' (hn : n % 2 = 1) : F.fdn 0 = 0 := by
  have h := F.fdn_eq' hn 0
  rw [(F.D_eq_zero' hn 0 0).2 rfl] at h
  simpa using h

theorem fd_inj' (j j' : Fin n) (h : F.fd j = F.fd j') : j = j' := by
  have h1 := F.cast_fd j
  rw [h, cast_fd] at h1
  apply F.pos_inj
  linear_combination -F.eV * h1 - (F.pos j - F.pos j') * F.eV_sq

theorem fd_up' (j : Fin n) : F.fd (F.up j) = (F.fd j + 1) % n := by
  apply nat_unique (F.fd_lt' _) (Nat.mod_lt _ j.pos)
  rw [ZMod.natCast_mod, Nat.cast_add, cast_fd, cast_fd, pos_up, Nat.cast_one]
  linear_combination F.eV_sq

theorem fd_dn' (j : Fin n) : F.fd (F.dn j) = (F.fd j + (n - 1)) % n := by
  apply nat_unique (F.fd_lt' _) (Nat.mod_lt _ j.pos)
  rw [ZMod.natCast_mod, Nat.cast_add, cast_fd, cast_fd, pos_dn, cast_pred j.pos]
  linear_combination -F.eV_sq

/-! ### Shift of the base -/

theorem shift_lab' (s k : ℕ) : (F.shift s).lab k = F.lab (s + k) := by
  apply fin_unique
  rw [cast_lab, cast_lab]
  change ((F.lab s).val : ZMod n) + F.eU * k = _
  rw [cast_lab, Nat.cast_add]; ring

theorem shift_D' (s j k : ℕ) : (F.shift s).D j k = F.D (s + j) (s + k) := by
  unfold D
  rw [shift_lab', shift_lab']
  rfl

theorem shift_num' (s : ℕ) (j : Fin n) : (F.shift s).num j = rel n (s % n) (F.num j) := by
  have hs : s % n < n := Nat.mod_lt _ j.pos
  apply nat_unique (num_lt' _ _) (rel_lt hs (num_lt' _ _))
  rw [cast_num, cast_rel hs, cast_num, ZMod.natCast_mod]
  change F.eU * ((j.val : ZMod n) - (F.lab s).val) = _
  rw [cast_lab]
  linear_combination -(s : ZMod n) * F.eU_sq

theorem shift_p' (s k : ℕ) : (F.shift s).p k = rel n (s % n) (F.p (s + k)) := by
  rw [p, shift_num', shift_lab']
  rfl

theorem shift_m' (s k : ℕ) : (F.shift s).m k = rel n (s % n) (F.m (s + k)) := by
  rw [m, shift_num', shift_lab']
  rfl

/-! ### Change of orientation of the second rim -/

theorem flip_D' (j k : ℕ) : F.flip.D j k = -F.D j k := by
  have h : F.flip.sg = -F.sg := by
    unfold sg flip
    cases F.fwdV <;> simp
  change F.flip.sg * ed F.π (F.lab j) (F.lab k) = _
  rw [h, D]; ring

theorem flip_up (j : Fin n) : F.flip.up j = F.dn j := by
  unfold up dn flip
  cases F.fwdV <;> simp

theorem flip_dn (j : Fin n) : F.flip.dn j = F.up j := by
  unfold up dn flip
  cases F.fwdV <;> simp

/-! ### Reversal -/

theorem rev_eU (l : ℕ) : (F.rev l).eU = -F.eU := by
  unfold eU rev
  cases F.fwdU <;> simp

theorem cast_rev_lab (l k : ℕ) :
    (((F.rev l).lab k).val : ZMod n) = F.i.val + F.eU * (l - k) := by
  rw [cast_lab, rev_eU]
  change ((F.lab l).val : ZMod n) + _ = _
  rw [cast_lab]; ring

theorem rev_lab' (l k : ℕ) (h : k ≤ l) : (F.rev l).lab k = F.lab (l - k) := by
  apply fin_unique
  rw [cast_rev_lab, cast_lab, Nat.cast_sub h]

theorem rev_lab_beyond' (l k : ℕ) : (F.rev l).lab (l + k) = F.lab (k * (n - 1)) := by
  apply fin_unique
  rw [cast_rev_lab, cast_lab, Nat.cast_mul, cast_pred F.i.pos, Nat.cast_add]; ring

theorem rev_D_of (hn : n % 2 = 1) (l : ℕ) {j k j' k' : ℕ} (hj : (F.rev l).lab j = F.lab j')
    (hk : (F.rev l).lab k = F.lab k') : (F.rev l).D j k = F.D k' j' := by
  rw [D_anti' F hn, ← flip_D']
  unfold D
  rw [hj, hk]
  rfl

theorem rev_num' (l : ℕ) (j : Fin n) (hl : l < n) :
    (F.rev l).num j = revnum n l (F.num j) := by
  apply nat_unique (num_lt' _ _) (revnum_lt hl (num_lt' _ _))
  rw [cast_num, cast_revnum (num_lt' _ _), cast_num, rev_eU]
  change -F.eU * ((j.val : ZMod n) - (F.lab l).val) = _
  rw [cast_lab]
  linear_combination (l : ZMod n) * F.eU_sq

theorem rev_p' (l k : ℕ) (hl : l < n) (hk : k ≤ l) :
    (F.rev l).p k = revnum n l (F.m (l - k)) := by
  rw [p, rev_num' F l _ hl, rev_lab' F l k hk]
  change revnum n l (F.num (F.flip.up (F.lab (l - k)))) = _
  rw [flip_up, m]

theorem rev_m' (l k : ℕ) (hl : l < n) (hk : k ≤ l) :
    (F.rev l).m k = revnum n l (F.p (l - k)) := by
  rw [m, rev_num' F l _ hl, rev_lab' F l k hk]
  change revnum n l (F.num (F.flip.dn (F.lab (l - k)))) = _
  rw [flip_dn, p]

/-! ### The contract -/

/-- The calculus of frames holds for rims of odd length. -/
theorem frameStatement : FrameStatement := by
  intro n F hn h3
  have lab_mod : ∀ j k : ℕ, F.lab j = F.lab k ↔ j % n = k % n := fun j k ↦ by
    rw [lab_eq_iff, ZMod.natCast_eq_natCast_iff']
  exact {
    lab_add := fun k ↦ (lab_mod _ _).2 (Nat.add_mod_right k n)
    lab_inj := lab_mod
    num_lab := fun k ↦ (F.num_eq_iff _ k).2 rfl
    num_lt := F.num_lt'
    lab_num := F.lab_num'
    D_anti := F.D_anti' hn
    D_mod := fun j k j' k' hj hk ↦ by
      unfold D
      rw [(lab_mod j j').2 hj, (lab_mod k k').2 hk]
    D_even := F.D_even' hn
    D_lt := F.D_lt'
    D_eq_zero := F.D_eq_zero' hn
    D_chain := F.D_chain' hn
    p_lt := fun _ ↦ F.num_lt' _
    m_lt := fun _ ↦ F.num_lt' _
    p_iff := F.p_iff' hn
    m_iff := F.m_iff' hn
    p_m := F.p_m'
    p_ne_m := fun _ h ↦ F.up_ne_dn hn h3 _ (F.num_inj h)
    p_inj := F.p_inj'
    m_inj := F.m_inj'
    fdn_zero := F.fdn_zero' hn
    fdn_eq := fun k hk ↦ by
      have h0 : F.D 0 k ≠ 0 := fun h ↦ hk (by
        rw [← (F.D_eq_zero' hn 0 k).1 h, Nat.zero_mod])
      rw [F.fdn_eq' hn k]
      simp only [h0, ↓reduceIte]
    fd_lt := F.fd_lt'
    fd_inj := F.fd_inj'
    fd_up := F.fd_up'
    fd_dn := F.fd_dn'
    shift_lab := F.shift_lab'
    shift_D := F.shift_D'
    shift_x := fun s k ↦ F.shift_D' s k (k + 1)
    shift_p := F.shift_p'
    shift_m := F.shift_m'
    shift_num := F.shift_num'
    shift_fdn := fun s k ↦ (F.shift s).fdn_eq' hn k
    flip_lab := fun _ ↦ rfl
    flip_D := F.flip_D'
    flip_x := fun k ↦ F.flip_D' k (k + 1)
    flip_p := fun k ↦ congrArg F.num (F.flip_up (F.lab k))
    flip_m := fun k ↦ congrArg F.num (F.flip_dn (F.lab k))
    rev_lab := F.rev_lab'
    rev_lab_beyond := F.rev_lab_beyond'
    rev_D := fun l j k hj hk ↦ F.rev_D_of hn l (F.rev_lab' l j hj) (F.rev_lab' l k hk)
    rev_x := fun l k hk ↦ by
      have h := F.rev_D_of hn l (F.rev_lab' l k hk.le) (F.rev_lab' l (k + 1) hk)
      rw [show l - (k + 1) = l - 1 - k by omega, show l - k = l - 1 - k + 1 by omega] at h
      exact h
    rev_x_beyond := fun l k ↦ by
      apply F.rev_D_of hn l _ (F.rev_lab_beyond' l (k + 1))
      rw [rev_lab_beyond', lab_eq_iff]
      push_cast [cast_pred F.i.pos]
      ring
    rev_p := F.rev_p'
    rev_m := F.rev_m'
    rev_num := F.rev_num' }

end Frame
end BergeFulkersonPermutation
end GraphPuzzles
