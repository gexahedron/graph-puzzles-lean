module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Frames: residues

Every function of a frame is described by its residue modulo `n` (an element of `ZMod n`)
together with its range; two values with the same residue in the same range are equal.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Frame

variable {n : ℕ}

/-! ### Uniqueness -/

theorem nat_unique {a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b := by
  have h' := (ZMod.natCast_eq_natCast_iff' a b n).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

theorem fin_unique {a b : Fin n} (h : (a.val : ZMod n) = b.val) : a = b :=
  Fin.ext (nat_unique a.isLt b.isLt h)

/-- Integers with the same residue differ by a multiple of `n`. -/
theorem int_diff {a b : ℤ} (h : (a : ZMod n) = b) : ∃ q : ℤ, b = a + n * q := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).1 h
  exact ⟨q, by linarith⟩

theorem small_mul {q : ℤ} {c : ℤ} (hn : 0 < n)
    (h1 : -((n : ℤ) * (c + 1)) < n * q) (h2 : (n : ℤ) * q < n * (c + 1)) : -c ≤ q ∧ q ≤ c := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  constructor
  · by_contra hq
    have : (n : ℤ) * q ≤ n * (-(c + 1)) := mul_le_mul_of_nonneg_left (by omega) hn'.le
    linarith
  · by_contra hq
    have : (n : ℤ) * (c + 1) ≤ n * q := mul_le_mul_of_nonneg_left (by omega) hn'.le
    linarith

theorem even_unique {a b : ℤ} (hn : n % 2 = 1) (ha : a % 2 = 0) (hb : b % 2 = 0)
    (ha' : -(n : ℤ) < a ∧ a < n) (hb' : -(n : ℤ) < b ∧ b < n) (h : (a : ZMod n) = b) :
    a = b := by
  obtain ⟨q, hq⟩ := int_diff h
  have hs := small_mul (n := n) (q := q) (c := 1) (by omega) (by linarith) (by linarith)
  obtain h | h | h : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  all_goals subst h; omega

/-! ### Residues of the basic functions -/

theorem cast_off (i j : Fin n) : ((off i j : ℕ) : ZMod n) = j.val - i.val := by
  have := i.isLt
  simp only [off, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub this.le, ZMod.natCast_self]
  ring

theorem off_lt (i j : Fin n) : off i j < n := Nat.mod_lt _ i.pos

theorem cast_sh (i : Fin n) (k : ℕ) : ((sh i k).val : ZMod n) = i.val + k := by
  simp only [sh, ZMod.natCast_mod, Nat.cast_add]

theorem cast_pred (hn : 0 < n) : ((n - 1 : ℕ) : ZMod n) = -1 := by
  rw [Nat.cast_sub hn, ZMod.natCast_self]; simp

theorem cast_ed (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((ed π i j : ℤ) : ZMod n) = (π i).val - (π j).val := by
  unfold ed; split_ifs <;> simp

theorem ed_even (hn : n % 2 = 1) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    ed π i j % 2 = 0 := by
  unfold ed; split_ifs <;> omega

theorem ed_lt (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    -(n : ℤ) < ed π i j ∧ ed π i j < n := by
  have := (π i).isLt
  have := (π j).isLt
  unfold ed; split_ifs <;> omega

theorem cast_up' (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ((π (BergeFulkersonPermutation.up π j)).val : ZMod n) = (π j).val + 1 := by
  simp [BergeFulkersonPermutation.up, cast_sh]

theorem cast_dn' (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ((π (BergeFulkersonPermutation.dn π j)).val : ZMod n) = (π j).val - 1 := by
  simp only [BergeFulkersonPermutation.dn, Equiv.apply_symm_apply, cast_sh, cast_pred j.pos]
  ring

/-! ### Residues of the functions of a frame -/

variable (F : Frame n)

/-- The sign of the direction of the first rim, as a residue. -/
def eU : ZMod n := if F.fwdU then 1 else -1

/-- The sign of the orientation of the second rim, as a residue. -/
def eV : ZMod n := if F.fwdV then 1 else -1

/-- The position on the second rim, as a residue. -/
def pos (j : Fin n) : ZMod n := (F.π j).val

theorem eU_sq : F.eU * F.eU = 1 := by unfold eU; split_ifs <;> simp

theorem eV_sq : F.eV * F.eV = 1 := by unfold eV; split_ifs <;> simp

theorem pos_inj {j k : Fin n} (h : F.pos j = F.pos k) : j = k := F.π.injective (fin_unique h)

theorem cast_lab (k : ℕ) : ((F.lab k).val : ZMod n) = F.i.val + F.eU * k := by
  unfold lab eU
  split_ifs
  · rw [cast_sh]; ring
  · rw [cast_sh, Nat.cast_sub (Nat.mod_lt _ F.i.pos).le, ZMod.natCast_self, ZMod.natCast_mod]; ring

theorem cast_num (j : Fin n) : ((F.num j : ℕ) : ZMod n) = F.eU * (j.val - F.i.val) := by
  unfold num eU
  split_ifs <;> rw [cast_off] <;> ring

theorem num_lt' (j : Fin n) : F.num j < n := by
  unfold num; split_ifs <;> exact off_lt _ _

theorem cast_D (j k : ℕ) :
    ((F.D j k : ℤ) : ZMod n) = F.eV * (F.pos (F.lab j) - F.pos (F.lab k)) := by
  unfold D sg eV pos
  split_ifs <;> simp [cast_ed]

theorem D_even' (hn : n % 2 = 1) (j k : ℕ) : F.D j k % 2 = 0 := by
  have := ed_even hn F.π (F.lab j) (F.lab k)
  unfold D sg; split_ifs <;> omega

theorem D_lt' (j k : ℕ) : -(n : ℤ) < F.D j k ∧ F.D j k < n := by
  have := ed_lt F.π (F.lab j) (F.lab k)
  unfold D sg; split_ifs <;> omega

theorem pos_up (j : Fin n) : F.pos (F.up j) = F.pos j + F.eV := by
  unfold pos up eV
  split_ifs
  · exact cast_up' _ _
  · rw [cast_dn']; ring

theorem pos_dn (j : Fin n) : F.pos (F.dn j) = F.pos j - F.eV := by
  unfold pos dn eV
  split_ifs
  · exact cast_dn' _ _
  · rw [cast_up']; ring

theorem cast_fd (j : Fin n) :
    ((F.fd j : ℕ) : ZMod n) = F.eV * (F.pos j - F.pos (F.lab 0)) := by
  unfold fd eV pos
  split_ifs <;> rw [cast_off] <;> ring

theorem fd_lt' (j : Fin n) : F.fd j < n := by
  unfold fd; split_ifs <;> exact off_lt _ _

/-! ### Labels and numbers -/

theorem lab_eq_iff (j k : ℕ) : F.lab j = F.lab k ↔ (j : ZMod n) = k := by
  constructor
  · intro h
    have h' : ((F.lab j).val : ZMod n) = (F.lab k).val := by rw [h]
    rw [cast_lab, cast_lab] at h'
    linear_combination F.eU * h' - ((j : ZMod n) - k) * F.eU_sq
  · intro h
    apply fin_unique
    rw [cast_lab, cast_lab, h]

theorem lab_num' (j : Fin n) : F.lab (F.num j) = j := by
  apply fin_unique
  rw [cast_lab, cast_num]
  linear_combination ((j.val : ZMod n) - F.i.val) * F.eU_sq

theorem num_eq_iff (j : Fin n) (k : ℕ) : F.num j = k % n ↔ j = F.lab k := by
  have key : F.lab (F.num j) = F.lab k ↔ F.num j % n = k % n := by
    rw [lab_eq_iff, ZMod.natCast_eq_natCast_iff']
  rw [lab_num', Nat.mod_eq_of_lt (F.num_lt' j)] at key
  exact key.symm

/-- The displacement is determined by its residue. -/
theorem D_eq_of_cast (hn : n % 2 = 1) (j k : ℕ) {a : ℤ} (ha : a % 2 = 0)
    (ha' : -(n : ℤ) < a ∧ a < n) (h : (a : ZMod n) = F.eV * (F.pos (F.lab j) - F.pos (F.lab k))) :
    F.D j k = a :=
  even_unique hn (F.D_even' hn j k) ha (F.D_lt' j k) ha' (by rw [cast_D, h])

/-! ### Relative numbers -/

theorem rel_lt {s a : ℕ} (hs : s < n) (ha : a < n) : rel n s a < n := by
  unfold rel; split_ifs <;> omega

theorem cast_rel {s a : ℕ} (hs : s < n) : ((rel n s a : ℕ) : ZMod n) = a - s := by
  unfold rel
  split_ifs with h
  · rw [Nat.cast_sub h]
  · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

theorem revnum_lt {l a : ℕ} (hl : l < n) (ha : a < n) : revnum n l a < n := by
  unfold revnum; split_ifs <;> omega

theorem cast_revnum {l a : ℕ} (ha : a < n) : ((revnum n l a : ℕ) : ZMod n) = l - a := by
  unfold revnum
  split_ifs with h
  · rw [Nat.cast_sub h]
  · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]

end Frame
end BergeFulkersonPermutation
end GraphPuzzles
