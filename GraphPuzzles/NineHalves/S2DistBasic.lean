module

public import GraphPuzzles.NineHalves.S2Defs

@[expose] public section

/-!
# Frames: successor, predecessor, forward distance

Single facts on `F.succ`, `F.pred`, `F.dist`, `F.fwd` for all later lanes. The two main rules are
`dist_fwd` (`dist u (fwd u i) = i` for `i < n`) and `fwd_dist` (`fwd u (dist u v) = v`): they
identify the labels with the distances `0, …, n - 1` from a fixed label `u`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S2Dist

variable {n : ℕ} [NeZero n] (F : Frame n) (c : Bool)

/-! ### Residues -/

theorem ofNat_val (x : Fin n) : Fin.ofNat n x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem ofNat_add (i j : ℕ) : Fin.ofNat n (i + j) = Fin.ofNat n i + Fin.ofNat n j :=
  Fin.ext (by simp [Fin.val_add, Fin.ofNat])

theorem ofNat_one : Fin.ofNat n 1 = 1 := rfl

theorem ofNat_zero : Fin.ofNat n 0 = 0 := rfl

/-! ### Positions -/

theorem pos_succ (u : Fin n) : F.pos c (F.succ c u) = F.pos c u + 1 :=
  Equiv.apply_symm_apply _ _

theorem pos_pred (u : Fin n) : F.pos c (F.pred c u) = F.pos c u - 1 :=
  Equiv.apply_symm_apply _ _

theorem pos_fwd (u : Fin n) (i : ℕ) : F.pos c (F.fwd c u i) = F.pos c u + Fin.ofNat n i :=
  Equiv.apply_symm_apply _ _

/-! ### Successor and predecessor -/

theorem succ_pred (u : Fin n) : F.succ c (F.pred c u) = u :=
  (F.pos c).injective (by rw [pos_succ, pos_pred, sub_add_cancel])

theorem pred_succ (u : Fin n) : F.pred c (F.succ c u) = u :=
  (F.pos c).injective (by rw [pos_pred, pos_succ, add_sub_cancel_right])

theorem succ_injective : Function.Injective (F.succ c) :=
  Function.LeftInverse.injective (pred_succ F c)

theorem pred_injective : Function.Injective (F.pred c) :=
  Function.LeftInverse.injective (succ_pred F c)

theorem succ_eq_iff {u v : Fin n} : F.succ c u = v ↔ u = F.pred c v :=
  ⟨fun h ↦ by rw [← h, pred_succ], fun h ↦ by rw [h, succ_pred]⟩

/-! ### Labels at a given forward distance -/

theorem fwd_zero (u : Fin n) : F.fwd c u 0 = u :=
  (F.pos c).injective (by rw [pos_fwd, ofNat_zero, add_zero])

theorem fwd_one (u : Fin n) : F.fwd c u 1 = F.succ c u := rfl

theorem fwd_add (u : Fin n) (i j : ℕ) : F.fwd c u (i + j) = F.fwd c (F.fwd c u i) j :=
  (F.pos c).injective (by rw [pos_fwd, pos_fwd, pos_fwd, ofNat_add, add_assoc])

theorem succ_fwd (u : Fin n) (i : ℕ) : F.succ c (F.fwd c u i) = F.fwd c u (i + 1) := by
  rw [fwd_add, fwd_one]

theorem pred_fwd (u : Fin n) (i : ℕ) : F.pred c (F.fwd c u (i + 1)) = F.fwd c u i := by
  rw [← succ_fwd, pred_succ]

theorem fwd_mod (u : Fin n) (i : ℕ) : F.fwd c u (i % n) = F.fwd c u i :=
  (F.pos c).injective (by
    rw [pos_fwd, pos_fwd]
    exact congrArg _ (Fin.ext (Nat.mod_mod i n)))

theorem fwd_self (u : Fin n) : F.fwd c u n = u := by
  rw [← fwd_mod, Nat.mod_self, fwd_zero]

/-- The predecessor is the label at distance `n - 1`. -/
theorem fwd_pred (u : Fin n) : F.fwd c u (n - 1) = F.pred c u := by
  have hn := NeZero.pos n
  rw [← pred_fwd, Nat.sub_add_cancel hn, fwd_self]

/-! ### Forward distance -/

omit [NeZero n] in
theorem dist_lt (u v : Fin n) : F.dist c u v < n := (F.pos c v - F.pos c u).isLt

theorem dist_self (u : Fin n) : F.dist c u u = 0 := by
  simp [Frame.dist]

theorem fwd_dist (u v : Fin n) : F.fwd c u (F.dist c u v) = v :=
  (F.pos c).injective (by
    rw [pos_fwd, Frame.dist, ofNat_val, add_sub_cancel])

theorem dist_fwd_mod (u : Fin n) (i : ℕ) : F.dist c u (F.fwd c u i) = i % n := by
  rw [Frame.dist, pos_fwd, add_sub_cancel_left]
  rfl

theorem dist_fwd (u : Fin n) {i : ℕ} (hi : i < n) : F.dist c u (F.fwd c u i) = i := by
  rw [dist_fwd_mod, Nat.mod_eq_of_lt hi]

theorem dist_eq_iff (u v : Fin n) {i : ℕ} (hi : i < n) :
    F.dist c u v = i ↔ F.fwd c u i = v :=
  ⟨fun h ↦ by rw [← h, fwd_dist], fun h ↦ by rw [← h, dist_fwd F c u hi]⟩

theorem dist_eq_zero (u v : Fin n) : F.dist c u v = 0 ↔ u = v := by
  rw [dist_eq_iff F c u v (NeZero.pos n), fwd_zero]

theorem dist_pos {u v : Fin n} (h : u ≠ v) : 0 < F.dist c u v :=
  Nat.pos_of_ne_zero fun h0 ↦ h ((dist_eq_zero F c u v).1 h0)

/-- A label is determined by its distance from `u`. -/
theorem dist_injective (u : Fin n) : Function.Injective (F.dist c u) := fun v w h ↦ by
  rw [← fwd_dist F c u v, h, fwd_dist]

theorem fwd_inj (u : Fin n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    F.fwd c u i = F.fwd c u j ↔ i = j :=
  ⟨fun h ↦ by rw [← dist_fwd F c u hi, h, dist_fwd F c u hj], fun h ↦ by rw [h]⟩

/-- Distances add up modulo `n`. -/
theorem dist_add_mod (u v w : Fin n) :
    F.dist c u w % n = (F.dist c u v + F.dist c v w) % n := by
  rw [Nat.mod_eq_of_lt (dist_lt F c u w), ← dist_fwd_mod F c u, fwd_add, fwd_dist, fwd_dist]

/-- Distances add up, or exceed by `n`. -/
theorem dist_add_cases (u v w : Fin n) :
    F.dist c u v + F.dist c v w = F.dist c u w ∨
      F.dist c u v + F.dist c v w = F.dist c u w + n := by
  have h := dist_add_mod F c u v w
  have h1 := dist_lt F c u v
  have h2 := dist_lt F c v w
  rw [Nat.mod_eq_of_lt (dist_lt F c u w)] at h
  rcases Nat.lt_or_ge (F.dist c u v + F.dist c v w) n with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h
    exact .inl h.symm
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h
    exact .inr (by omega)

theorem dist_add_dist {u v : Fin n} (h : u ≠ v) : F.dist c u v + F.dist c v u = n := by
  have h1 := dist_add_cases F c u v u
  have h2 := dist_pos F c h
  rw [dist_self] at h1
  omega

theorem dist_succ {u v : Fin n} (h : F.succ c v ≠ u) :
    F.dist c u (F.succ c v) = F.dist c u v + 1 := by
  have h1 : F.succ c v = F.fwd c u (F.dist c u v + 1) := by rw [← succ_fwd, fwd_dist]
  have h2 : F.dist c u v + 1 ≠ n := fun h2 ↦ h (by rw [h1, h2, fwd_self])
  have h3 := dist_lt F c u v
  rw [h1, dist_fwd F c u (by omega)]

theorem dist_pred {u v : Fin n} (h : v ≠ u) :
    F.dist c u (F.pred c v) + 1 = F.dist c u v := by
  have h1 := dist_succ F c (u := u) (v := F.pred c v) (by rwa [succ_pred])
  rw [succ_pred] at h1
  exact h1.symm

theorem dist_self_succ (hn : 2 ≤ n) (u : Fin n) : F.dist c u (F.succ c u) = 1 :=
  dist_fwd F c u (i := 1) (by omega)

theorem succ_of_dist_eq_one {u v : Fin n} (h : F.dist c u v = 1) : F.succ c u = v := by
  rw [← fwd_one, ← h, fwd_dist]

/-! ### Neighbours are distinct -/

theorem succ_ne (hn : 2 ≤ n) (u : Fin n) : F.succ c u ≠ u := fun h ↦ by
  have h1 := dist_self_succ F c hn u
  rw [h, dist_self] at h1
  omega

theorem pred_ne (hn : 2 ≤ n) (u : Fin n) : F.pred c u ≠ u := fun h ↦
  succ_ne F c hn u ((succ_eq_iff F c).2 h.symm)

theorem succ_ne_pred (hn : 3 ≤ n) (u : Fin n) : F.succ c u ≠ F.pred c u := fun h ↦ by
  have h1 : F.fwd c u 2 = u := by
    rw [← succ_fwd F c u 1, fwd_one, h, succ_pred]
  have h2 := dist_fwd F c u (i := 2) (by omega)
  rw [h1, dist_self] at h2
  omega

end S2Dist
end NineHalves
end GraphPuzzles
