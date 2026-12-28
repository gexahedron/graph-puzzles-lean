module

public import GraphPuzzles.FrankPermutation.FrankStatementsRoot
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.RemovableCircuits.TaitMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Distances on the reversed rims

The arithmetic of `off`, `sh`, `up`, `dn` under `Fin.rev`, and the values of the three arrangements
of the table (6) (`fr:turns`).
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FTurn

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation Cover

variable {n : ℕ}

/-! ### Positions -/

theorem off_eq (r i : Fin n) :
    off r i = if r.val ≤ i.val then i.val - r.val else i.val + n - r.val :=
  Tait.offset_eq r i

theorem off_lt (r i : Fin n) : off r i < n := Nat.mod_lt _ r.pos

theorem off_rev (x y : Fin n) : off (Fin.rev x) (Fin.rev y) = off y x := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [off_eq, Fin.val_rev]
  split_ifs <;> omega

/-- The two distances between distinct positions add up to `n`. -/
theorem off_swap {x y : Fin n} (h : x ≠ y) : off x y + off y x = n := by
  have hx := x.isLt
  have hy := y.isLt
  have h' : x.val ≠ y.val := fun e ↦ h (Fin.ext e)
  simp only [off_eq]
  split_ifs <;> omega

theorem sh_n (x : Fin n) : sh x n = x := by
  apply Fin.ext
  simp [sh, Nat.mod_eq_of_lt x.isLt]

theorem sh_pred (x : Fin n) : sh (sh x (n - 1)) 1 = x := by
  rw [sh_sh, Nat.sub_add_cancel x.pos, sh_n]

theorem sh_succ (x : Fin n) : sh (sh x 1) (n - 1) = x := by
  rw [sh_sh, Nat.add_sub_cancel' x.pos, sh_n]

theorem sh_one_inj {x y : Fin n} (h : sh x 1 = sh y 1) : x = y := by
  rw [← sh_succ x, h, sh_succ]

theorem sh_rev (x : Fin n) : sh (Fin.rev x) 1 = Fin.rev (sh x (n - 1)) := by
  have h (y : Fin n) : sh (Fin.rev (sh y 1)) 1 = Fin.rev y := by
    have hy := y.isLt
    apply Fin.ext
    simp only [← finRotate_eq_sh, Tait.rotate_val, Fin.val_rev]
    split_ifs <;> omega
  have := h (sh x (n - 1))
  rwa [sh_pred] at this

theorem sh_rev' (x : Fin n) : sh (Fin.rev x) (n - 1) = Fin.rev (sh x 1) := by
  apply sh_one_inj
  rw [sh_pred, sh_rev, sh_succ]

theorem sh_ne (hn : 2 ≤ n) (x : Fin n) : sh x 1 ≠ x := by
  intro h
  have := (sh_inj x (a := 1) (b := 0) (by omega) (by omega)).mp (by rw [h, sh_zero])
  omega

/-! ### Labels -/

variable (π : Equiv.Perm (Fin n))

theorem app_up (u : Fin n) : π (up π u) = sh (π u) 1 := π.apply_symm_apply _

theorem app_dn (u : Fin n) : π (dn π u) = sh (π u) (n - 1) := π.apply_symm_apply _

theorem up_eq {u v : Fin n} (h : π v = sh (π u) 1) : up π u = v := by
  rw [up, ← h, Equiv.symm_apply_apply]

theorem dn_eq {u v : Fin n} (h : π v = sh (π u) (n - 1)) : dn π u = v := by
  rw [dn, ← h, Equiv.symm_apply_apply]

theorem up_dn (u : Fin n) : up π (dn π u) = u := up_eq π (by rw [app_dn, sh_pred])

theorem dn_up (u : Fin n) : dn π (up π u) = u := dn_eq π (by rw [app_up, sh_succ])

theorem up_ne (hn : 2 ≤ n) (u : Fin n) : up π u ≠ u := by
  intro h
  have := app_up π u
  rw [h] at this
  exact sh_ne hn _ this.symm

/-! ### The arrangements of the table -/

theorem one_apply (u : Fin n) : (Fin.revPerm * π⁻¹ : Equiv.Perm (Fin n)) (π u) = Fin.rev u :=
  congrArg Fin.rev (π.symm_apply_apply u)

theorem two_apply (u : Fin n) : (π⁻¹ * Fin.revPerm : Equiv.Perm (Fin n)) (Fin.rev (π u)) = u := by
  change π.symm (Fin.rev (Fin.rev (π u))) = u
  rw [Fin.rev_rev, Equiv.symm_apply_apply]

theorem three_apply (u : Fin n) :
    (Fin.revPerm * π * Fin.revPerm : Equiv.Perm (Fin n)) (Fin.rev u) = Fin.rev (π u) := by
  change Fin.rev (π (Fin.rev (Fin.rev u))) = _
  rw [Fin.rev_rev]

end FTurn
end FrankPermutation
end GraphPuzzles
