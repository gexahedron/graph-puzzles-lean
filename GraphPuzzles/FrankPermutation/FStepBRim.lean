module

public import GraphPuzzles.FrankPermutation.FStepBCut
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree

@[expose] public section

/-!
# Lane `fstepb`: the direction `U` along the rims

The vertices are written `(false, sh r j)` and `(true, sh (π r) j)` with the rank `j < n`. The
values of a cyclic direction `U` of `P ∪ S` on the edge of `P` and on the spoke at a vertex
determine each other.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FStepB

open LoopMultigraph Frank RemovableCircuits BergeFulkersonPermutation
open BergeFulkersonPermutation.Cover

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n} {U : PEdge n → ℤ}

theorem off_lt (i j : Fin n) : off i j < n := Nat.mod_lt _ i.pos

/-- The divergence at a vertex of the first rim. -/
theorem div_false (π : Equiv.Perm (Fin n)) (w : PEdge n → ℤ) (q : Fin n) :
    divergence (permGraph π) w (false, q) =
      w (.inl (false, q)) - w (.inl (false, (finRotate n).symm q)) + w (.inr q) := by
  unfold divergence
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e1 : ∀ i, finRotate n i = q ↔ i = (finRotate n).symm q := fun i ↦
    (Equiv.eq_symm_apply _).symm
  simp [-finRotate_apply, permGraph, Finset.sum_sub_distrib, e1]

/-- The divergence at a vertex of the second rim. -/
theorem div_true (π : Equiv.Perm (Fin n)) (w : PEdge n → ℤ) (q : Fin n) :
    divergence (permGraph π) w (true, q) =
      w (.inl (true, q)) - w (.inl (true, (finRotate n).symm q)) - w (.inr (π.symm q)) := by
  unfold divergence
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e1 : ∀ i, finRotate n i = q ↔ i = (finRotate n).symm q := fun i ↦
    (Equiv.eq_symm_apply _).symm
  have e2 : ∀ i, π i = q ↔ i = π.symm q := fun i ↦ (Equiv.eq_symm_apply _).symm
  simp [-finRotate_apply, permGraph, Finset.sum_sub_distrib, e1, e2]
  ring

theorem div_rimF (π : Equiv.Perm (Fin n)) (v : Bool × Fin n) :
    divergence (permGraph π) rimF v = 0 := by
  obtain ⟨b, q⟩ := v
  cases b
  · rw [div_false]; simp [rimF]
  · rw [div_true]; simp [rimF]

/-! ### Membership -/

theorem mem_P (v : Bool × Fin n) : (.inl v : PEdge n) ∈ PSet π r ↔ rank π r v % 2 = 1 := by
  obtain ⟨b, i⟩ := v
  cases b <;> simp [PSet]

theorem mem_Q (v : Bool × Fin n) : (.inl v : PEdge n) ∈ QSet π r ↔ rank π r v % 2 = 0 := by
  obtain ⟨b, i⟩ := v
  cases b <;> simp [QSet]

theorem inr_not_mem_P (i : Fin n) : (.inr i : PEdge n) ∉ PSet π r := by simp [PSet]

theorem mem_S (i : Fin n) : (.inr i : PEdge n) ∈ SSet r ↔ i ≠ r := by simp [SSet]

theorem inl_not_mem_S (v : Bool × Fin n) : (.inl v : PEdge n) ∉ SSet r := by simp [SSet]

theorem rank_A {j : ℕ} (hj : j < n) : rank π r (false, sh r j) = j := by
  simp [rank, off_sh r hj]

theorem rank_B {j : ℕ} (hj : j < n) : rank π r (true, sh (π r) j) = j := by
  simp [rank, off_sh (π r) hj]

/-! ### Values of `U` -/

section Values

variable (hU : IsSigns (PSet π r ∪ SSet r) U)
include hU

theorem U_rim_even {v : Bool × Fin n} (h : rank π r v % 2 = 0) : U (.inl v) = 0 := by
  refine hU.1 _ ?_
  rw [Finset.mem_union, mem_P]
  simp [h, inl_not_mem_S]

theorem U_rim_odd {v : Bool × Fin n} (h : rank π r v % 2 = 1) :
    U (.inl v) = 1 ∨ U (.inl v) = -1 :=
  hU.2 _ (Finset.mem_union_left _ ((mem_P v).2 h))

theorem U_root : U (.inr r) = 0 := by
  refine hU.1 _ ?_
  rw [Finset.mem_union, mem_S]
  simp [inr_not_mem_P]

theorem U_spoke {i : Fin n} (h : i ≠ r) : U (.inr i) = 1 ∨ U (.inr i) = -1 :=
  hU.2 _ (Finset.mem_union_right _ ((mem_S i).2 h))

variable (hdiv : ∀ v, divergence (permGraph π) U v = 0)
include hdiv

/-- First rim, odd rank: the spoke is opposite to the edge of `P`. -/
theorem A_odd {j : ℕ} (hj : j < n) (ho : j % 2 = 1) :
    U (.inr (sh r j)) = -U (.inl (false, sh r j)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := hdiv (false, sh r (i + 1))
  rw [div_false, rot_symm_sh, U_rim_even (π := π) hU (v := (false, sh r i))
    (by rw [rank_A (by omega)]; omega)] at h
  omega

/-- First rim, positive even rank: the spoke agrees with the preceding edge of `P`. -/
theorem A_even {j : ℕ} (hj : j + 1 < n) (ho : j % 2 = 1) :
    U (.inr (sh r (j + 1))) = U (.inl (false, sh r j)) := by
  have h := hdiv (false, sh r (j + 1))
  rw [div_false, rot_symm_sh, U_rim_even (π := π) hU (v := (false, sh r (j + 1)))
    (by rw [rank_A (by omega)]; omega)] at h
  omega

/-- Second rim, odd rank. -/
theorem B_odd {j : ℕ} (hj : j < n) (ho : j % 2 = 1) :
    U (.inr (π.symm (sh (π r) j))) = U (.inl (true, sh (π r) j)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := hdiv (true, sh (π r) (i + 1))
  rw [div_true, rot_symm_sh, U_rim_even (π := π) hU (v := (true, sh (π r) i))
    (by rw [rank_B (by omega)]; omega)] at h
  omega

/-- Second rim, positive even rank. -/
theorem B_even {j : ℕ} (hj : j + 1 < n) (ho : j % 2 = 1) :
    U (.inr (π.symm (sh (π r) (j + 1)))) = -U (.inl (true, sh (π r) j)) := by
  have h := hdiv (true, sh (π r) (j + 1))
  rw [div_true, rot_symm_sh, U_rim_even (π := π) hU (v := (true, sh (π r) (j + 1)))
    (by rw [rank_B (by omega)]; omega)] at h
  omega

end Values

/-! ### The ends of the edges -/

theorem end_rim_zero (b : Bool) (i : Fin n) : (permGraph π).endAt (.inl (b, i)) 0 = (b, i) := rfl

theorem end_rim_one (b : Bool) (i : Fin n) :
    (permGraph π).endAt (.inl (b, i)) 1 = (b, sh i 1) := by
  rw [← finRotate_eq_sh]; rfl

theorem end_spoke_zero (i : Fin n) : (permGraph π).endAt (.inr i) 0 = (false, i) := rfl

theorem end_spoke_one (i : Fin n) : (permGraph π).endAt (.inr i) 1 = (true, π i) := rfl

/-- The rim edge before the position `i`. -/
theorem prev_next (i : Fin n) : sh (sh i (n - 1)) 1 = i := by
  have := i.pos
  rw [sh_sh, Nat.sub_add_cancel (by omega)]
  apply Fin.ext
  simp [sh, Nat.mod_eq_of_lt i.isLt]

theorem sh_ne (hn : 2 ≤ n) (i : Fin n) : sh i 1 ≠ i := fun h ↦ by
  have := (sh_inj i (a := 1) (b := 0) (by omega) (by omega)).1 (h.trans (sh_zero i).symm)
  omega

theorem sh_one_inj {i j : Fin n} (h : sh i 1 = sh j 1) : i = j := by
  rw [← finRotate_eq_sh, ← finRotate_eq_sh] at h
  exact (finRotate n).injective h

/-- A set of vertices closed along a stretch of a rim. -/
theorem closed_rim {X : Finset (Bool × Fin n)} {b : Bool} {s : Fin n} {l : ℕ} (h0 : (b, s) ∈ X)
    (h : ∀ j, j < l → (b, sh s j) ∈ X → (b, sh s (j + 1)) ∈ X) : (b, sh s l) ∈ X := by
  induction l with
  | zero => rwa [sh_zero]
  | succ l ih => exact h l (by omega) (ih fun j hj ↦ h j (by omega))

end FStepB
end FrankPermutation
end GraphPuzzles
