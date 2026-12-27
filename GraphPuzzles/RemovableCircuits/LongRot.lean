module

public import GraphPuzzles.Core.Tactics
public import GraphPuzzles.RemovableCircuits.ChainDefs
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Long chains: rotations of a rim

`rot n k r` is the position `k` steps after `r`. Positions are compared through `k` modulo `n`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Long

variable {n : ℕ}

theorem rot_zero (i : Fin n) : rot n 0 i = i := by simp [rot]

theorem rot_rot (k l : ℤ) (i : Fin n) : rot n k (rot n l i) = rot n (k + l) i := by
  simp [rot, zpow_add]

theorem rotate_rot (k : ℤ) (i : Fin n) : finRotate n (rot n k i) = rot n (k + 1) i := by
  have h : finRotate n (rot n k i) = rot n 1 (rot n k i) := by simp [rot]
  rw [h, rot_rot, add_comm]

theorem rotate_val (i : Fin n) : ((finRotate n i).val : ℤ) = (i.val + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  rw [coe_finRotate]
  have := i.2
  split_ifs with h
  · subst h
    simp
  · have h' : i.val ≠ m := fun h' ↦ h (Fin.ext h')
    rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    simp

theorem rot_val (k : ℤ) (i : Fin n) : ((rot n k i).val : ℤ) = (i.val + k) % n := by
  have hn : (0 : ℤ) < n := by have := i.2; omega
  have hv : ∀ j : Fin n, (j.val : ℤ) % n = j.val := fun j ↦
    Int.emod_eq_of_lt (by omega) (by have := j.2; omega)
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [← rotate_rot, rotate_val, ih, Int.emod_add_emod, add_assoc]
  | pred k ih =>
    have h := rotate_val (rot n (-(k : ℤ) - 1) i)
    rw [rotate_rot, sub_add_cancel, ih] at h
    have h2 : (i.val + -(k : ℤ)) % n - 1 ≡ ((rot n (-(k : ℤ) - 1) i).val : ℤ) [ZMOD n] := by
      rw [h]
      have := ((Int.mod_modEq ((rot n (-(k : ℤ) - 1) i).val + 1 : ℤ) n)).sub_right 1
      simpa using this
    rw [← hv (rot n (-(k : ℤ) - 1) i), ← h2]
    have h3 := (Int.mod_modEq (i.val + -(k : ℤ)) n).sub_right 1
    rw [h3]
    congr 1
    ring

theorem rot_eq_iff (k l : ℤ) (i : Fin n) : rot n k i = rot n l i ↔ (n : ℤ) ∣ l - k := by
  rw [← Fin.val_inj, ← Int.natCast_inj, rot_val, rot_val]
  change (i.val + k) ≡ (i.val + l) [ZMOD n] ↔ _
  rw [Int.modEq_iff_dvd]
  congr! 1
  ring

theorem rot_inj {k l : ℤ} {i : Fin n} (h : rot n k i = rot n l i) (h1 : l - k < n)
    (h2 : k - l < n) : k = l := by
  obtain ⟨q, hq⟩ := (rot_eq_iff k l i).1 h
  have hn : (0 : ℤ) < n := by have := i.2; omega
  rcases lt_trichotomy q 0 with h0 | h0 | h0
  · nlinarith
  · subst h0
    omega
  · nlinarith

theorem rot_period (k : ℤ) (i : Fin n) : rot n (k + n) i = rot n k i :=
  (rot_eq_iff _ _ _).2 ⟨-1, by ring⟩

theorem exists_rot (a : ℤ) (r i : Fin n) : ∃ k : ℤ, a ≤ k ∧ k < a + n ∧ rot n k r = i := by
  have hn : (0 : ℤ) < n := by have := i.2; omega
  refine ⟨a + ((i.val : ℤ) - r.val - a) % n, ?_, ?_, ?_⟩
  · have := Int.emod_nonneg ((i.val : ℤ) - r.val - a) hn.ne'
    omega
  · have := Int.emod_lt_of_pos ((i.val : ℤ) - r.val - a) hn
    omega
  · rw [← Fin.val_inj, ← Int.natCast_inj, rot_val, ← add_assoc, Int.add_emod_emod]
    rw [show (r.val : ℤ) + a + (i.val - r.val - a) = i.val by ring]
    exact Int.emod_eq_of_lt (by omega) (by have := i.2; omega)

/-- The same with the direction `ε`. -/
theorem exists_rot_dir {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (r i : Fin n) :
    ∃ k : ℤ, 0 ≤ k ∧ k < n ∧ rot n (ε * k) r = i := by
  rcases hε with rfl | rfl
  · obtain ⟨k, h1, h2, h3⟩ := exists_rot 0 r i
    exact ⟨k, h1, by omega, by simpa using h3⟩
  · obtain ⟨k, h1, h2, h3⟩ := exists_rot (1 - n) r i
    exact ⟨-k, by omega, by omega, by simpa using h3⟩

end Long
end RemovableCircuits
end GraphPuzzles
