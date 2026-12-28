module

public import GraphPuzzles.FrankPermutation.FStepBRim

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Lane `fstepb`: one reversal

The data of the proof of Lemma 4.3 and the assignment `g'` (`stepR`), obtained from `g` by the
reversal of the arc `z → w`. The orientation of `g'` is strong, and `zw`, `bz` and `ya` are
deletable in it.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FStepB

open LoopMultigraph Frank RemovableCircuits BergeFulkersonPermutation
open BergeFulkersonPermutation.Cover

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n} {U : PEdge n → ℤ} {E κ : ℕ}

/-- The edge `zw`, from the rank one to the rank two of the second rim. -/
def zw (π : Equiv.Perm (Fin n)) (r : Fin n) : PEdge n := .inl (true, sh (π r) 1)

/-- The assignment `g'`. -/
def stepR (π : Equiv.Perm (Fin n)) (r : Fin n) (U : PEdge n → ℤ) (e : PEdge n) : ℤ :=
  stepG r U e - 2 * one (zw π r) e

/-- The data of the proof: `E` and `κ` are the ranks of `d = Br` and `k = Bd` on the first rim. -/
structure Data (π : Equiv.Perm (Fin n)) (r : Fin n) (U : PEdge n → ℤ) (E κ : ℕ) : Prop where
  five : 5 ≤ n
  odd : n % 2 = 1
  signs : IsSigns (PSet π r ∪ SSet r) U
  div : ∀ v, divergence (permGraph π) U v = 0
  d_eq : up π r = sh r E
  E_even : E % 2 = 0
  E_pos : 0 < E
  E_lt : E < n
  k_eq : up π (up π r) = sh r κ
  κ_odd : κ % 2 = 1
  κ_lt : κ < E
  z_out : U (zw π r) = 1
  y_out : U (.inl (false, sh r (n - 2))) = -1
  apart : sh r (n - 1) ≠ up π r

theorem pi_d (π : Equiv.Perm (Fin n)) (r : Fin n) : π (up π r) = sh (π r) 1 := by simp [up]

theorem pi_k (π : Equiv.Perm (Fin n)) (r : Fin n) : π (up π (up π r)) = sh (π r) 2 := by
  rw [pi_d, pi_d, sh_sh]

/-! ### Values of the assignments -/

theorem F_rim (v : Bool × Fin n) : stepF r U (.inl v) = 1 + 2 * U (.inl v) := by
  simp [stepF, rimF, rootF]

theorem F_spoke {i : Fin n} (h : i ≠ r) : stepF r U (.inr i) = 2 * U (.inr i) := by
  simp [stepF, rimF, rootF, h]

theorem R_rim {v : Bool × Fin n} (h : (.inl v : PEdge n) ≠ zw π r) :
    stepR π r U (.inl v) = 2 - U (.inl v) := by
  simp [stepR, stepG, rimF, rootF, one_ne h]

theorem R_spoke {i : Fin n} (h : i ≠ r) : stepR π r U (.inr i) = -U (.inr i) := by
  simp [stepR, stepG, rimF, rootF, h, one, zw]

theorem R_of_ne {e : PEdge n} (h : e ≠ zw π r) : stepR π r U e = stepG r U e := by
  simp [stepR, one_ne h]

namespace Data

variable (D : Data π r U E κ)
include D

theorem d_ne : up π r ≠ r := by
  rw [D.d_eq]
  intro h
  have := (sh_inj r D.E_lt (b := 0) (by have := D.five; omega)).1 (h.trans (sh_zero r).symm)
  have := D.E_pos
  omega

theorem k_ne : up π (up π r) ≠ r := by
  rw [D.k_eq]
  intro h
  have := (sh_inj r (D.κ_lt.trans D.E_lt) (b := 0) (by have := D.five; omega)).1
    (h.trans (sh_zero r).symm)
  have := D.κ_odd
  omega

theorem F_root : stepF r U (.inr r) = 1 := by
  simp [stepF, rimF, rootF, U_root D.signs]

theorem G_root : stepG r U (.inr r) = -1 := by
  simp [stepG, rimF, rootF, U_root D.signs]

theorem R_root : stepR π r U (.inr r) = -1 := by
  rw [R_of_ne (by simp [zw]), D.G_root]

theorem G_zw : stepG r U (zw π r) = 1 := by
  have := D.z_out
  simp only [zw] at this ⊢
  simp [stepG, rimF, rootF, this]

theorem R_zw : stepR π r U (zw π r) = -1 := by
  simp [stepR, D.G_zw, one_self]

/-- On the rims `U` has values `0, 1, -1`. -/
theorem U_rim (v : Bool × Fin n) : U (.inl v) = 0 ∨ U (.inl v) = 1 ∨ U (.inl v) = -1 := by
  rcases Nat.mod_two_eq_zero_or_one (rank π r v) with h | h
  · exact Or.inl (U_rim_even D.signs h)
  · exact Or.inr (U_rim_odd D.signs h)

theorem R_rim_pos {v : Bool × Fin n} (h : (.inl v : PEdge n) ≠ zw π r) :
    0 < stepR π r U (.inl v) := by
  rw [R_rim h]
  have := D.U_rim v
  omega

theorem F_ne (e : PEdge n) : stepF r U e ≠ 0 := by
  rcases e with v | i
  · rw [F_rim]; omega
  · by_cases h : i = r
    · subst h; rw [D.F_root]; omega
    · rw [F_spoke h]
      have := U_spoke D.signs h
      omega

theorem R_ne (e : PEdge n) : stepR π r U e ≠ 0 := by
  by_cases h0 : e = zw π r
  · rw [h0, D.R_zw]; omega
  rcases e with v | i
  · exact (D.R_rim_pos h0).ne'
  · by_cases h : i = r
    · subst h; rw [D.R_root]; omega
    · rw [R_spoke h]
      have := U_spoke D.signs h
      omega

theorem U_d : U (.inr (up π r)) = 1 := by
  have h := B_odd (π := π) D.signs D.div (j := 1) (by have := D.five; omega) rfl
  have h1 := D.z_out
  rw [zw] at h1
  rw [up, h, h1]

theorem U_k : U (.inr (up π (up π r))) = -1 := by
  have h := B_even (π := π) D.signs D.div (j := 1) (by have := D.five; omega) rfl
  have h1 := D.z_out
  rw [zw] at h1
  rw [h1] at h
  rw [up, pi_d, sh_sh, h]

theorem U_v : U (.inr (sh r (n - 1))) = -1 := by
  have h5 := D.five
  have ho := D.odd
  have h := A_even (π := π) D.signs D.div (j := n - 2) (by omega) (by omega)
  rw [D.y_out, show n - 2 + 1 = n - 1 by omega] at h
  exact h

/-! ### The reversal -/

/-- An arc other than the only exit keeps `X` closed. -/
theorem step_pos {w : PEdge n → ℤ} {X : Finset (Bool × Fin n)} {e e' : PEdge n}
    (ho : IsOnlyExit (permGraph π) (orientationOf w) X e) (h : 0 < w e') (hne : e' ≠ e)
    (h0 : (permGraph π).endAt e' 0 ∈ X) : (permGraph π).endAt e' 1 ∈ X := by
  by_contra h1
  exact hne (ho.2 e' ((exit_pos h).2 ⟨h0, h1⟩))

theorem step_neg {w : PEdge n → ℤ} {X : Finset (Bool × Fin n)} {e e' : PEdge n}
    (ho : IsOnlyExit (permGraph π) (orientationOf w) X e) (h : w e' < 0) (hne : e' ≠ e)
    (h1 : (permGraph π).endAt e' 1 ∈ X) : (permGraph π).endAt e' 0 ∈ X := by
  by_contra h0
  exact hne (ho.2 e' ((exit_neg h).2 ⟨h1, h0⟩))

/-- Arcs other than `zw` leave the same sets in `g` and in `g'`. -/
theorem exit_iff {e : PEdge n} (h : e ≠ zw π r) (X : Finset (Bool × Fin n)) :
    IsExit (permGraph π) (orientationOf (stepR π r U)) X e ↔
      IsExit (permGraph π) (orientationOf (stepG r U)) X e := by
  simp only [IsExit, tail, head, orientationOf, R_of_ne h]

theorem strong_zw (hE : StrongExitStatement.{0, 0})
    (hd : IsDeletable (permGraph π) (orientationOf (stepG r U)) (zw π r)) :
    IsStrong (permGraph π) (orientationOf (stepR π r U)) ∧
      IsDeletable (permGraph π) (orientationOf (stepR π r U)) (zw π r) := by
  have h2 := (hE _ _ (permGraph π) (orientationOf (stepG r U))).2 (zw π r)
  have h3 := hE _ _ (permGraph π) (orientationOf (stepR π r U))
  have key := h2.1 hd
  refine ⟨h3.1.2 fun X hX hX' ↦ ?_, (h3.2 _).2 fun X hX hX' ↦ ?_⟩
  · obtain ⟨e, he, hx⟩ := key X hX hX'
    exact ⟨e, (D.exit_iff he X).2 hx⟩
  · obtain ⟨e, he, hx⟩ := key X hX hX'
    exact ⟨e, he, (D.exit_iff he X).2 hx⟩

/-- From `b` the arc of the root spoke leads to `a`. -/
theorem root_step {X : Finset (Bool × Fin n)} {e : PEdge n}
    (ho : IsOnlyExit (permGraph π) (orientationOf (stepR π r U)) X e) (hne : .inr r ≠ e)
    (h : (true, π r) ∈ X) : (false, r) ∈ X :=
  D.step_neg (e' := .inr r) ho (by rw [D.R_root]; omega) hne h

/-- The edge `bz` is deletable in `g'`. -/
theorem bz (hE : StrongExitStatement.{0, 0})
    (hs : IsStrong (permGraph π) (orientationOf (stepR π r U))) :
    IsDeletable (permGraph π) (orientationOf (stepR π r U)) (.inl (true, π r)) := by
  by_contra hcon
  obtain ⟨X, ho⟩ := exists_onlyExit hE _ _ hs _ hcon
  have hn : 2 ≤ n := by have := D.five; omega
  have hne : (.inl (true, π r) : PEdge n) ≠ zw π r := by
    simp only [zw, ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and]
    exact fun h ↦ sh_ne hn _ h.symm
  have hx := (exit_pos (D.R_rim_pos hne)).1 ho.1
  rw [end_rim_zero, end_rim_one] at hx
  have ha := D.root_step ho (by simp) hx.1
  have hk : (false, sh r κ) ∈ X := by
    refine closed_rim ha fun j _ hj ↦ ?_
    have := D.step_pos (e' := .inl (false, sh r j)) ho (D.R_rim_pos (by simp [zw])) (by simp) hj
    rwa [end_rim_one, sh_sh] at this
  have hw : (true, sh (π r) 2) ∈ X := by
    have := D.step_pos (e' := .inr (up π (up π r))) ho
      (by rw [R_spoke D.k_ne, D.U_k]; omega) (by simp) (by rw [end_spoke_zero, D.k_eq]; exact hk)
    rwa [end_spoke_one, pi_k] at this
  refine hx.2 (D.step_neg (e' := zw π r) ho (by rw [D.R_zw]; omega) hne.symm ?_)
  rw [zw, end_rim_one, sh_sh]
  exact hw

/-- The edge `ya` is deletable in `g'`. -/
theorem ya (hE : StrongExitStatement.{0, 0})
    (hs : IsStrong (permGraph π) (orientationOf (stepR π r U))) :
    IsDeletable (permGraph π) (orientationOf (stepR π r U)) (.inl (false, sh r (n - 1))) := by
  by_contra hcon
  obtain ⟨X, ho⟩ := exists_onlyExit hE _ _ hs _ hcon
  have h5 := D.five
  have hx := (exit_pos (D.R_rim_pos (by simp [zw]))).1 ho.1
  rw [end_rim_zero, end_rim_one, prev_next] at hx
  have hvr : sh r (n - 1) ≠ r := fun h ↦ by
    have := (sh_inj r (a := n - 1) (b := 0) (by omega) (by omega)).1 (h.trans (sh_zero r).symm)
    omega
  have hB : (true, π (sh r (n - 1))) ∈ X :=
    D.step_pos (e' := .inr (sh r (n - 1))) ho (by rw [R_spoke hvr, D.U_v]; omega) (by simp) hx.1
  obtain ⟨m, hm, hmn⟩ : ∃ m, sh (π r) m = π (sh r (n - 1)) ∧ m < n :=
    ⟨_, sh_off (π r) _, off_lt _ _⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [sh_zero] at hm
    exact hvr (π.injective hm).symm
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [← pi_d] at hm
    exact D.apart (π.injective hm).symm
  rw [← hm] at hB
  have hb : (true, sh (sh (π r) m) (n - m)) ∈ X := by
    refine closed_rim hB fun j hj hj' ↦ ?_
    rw [sh_sh] at hj' ⊢
    have := D.step_pos (e' := .inl (true, sh (π r) (m + j))) ho (D.R_rim_pos ?_) (by simp) hj'
    · rwa [end_rim_one, sh_sh] at this
    · simp only [zw, ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and]
      rw [sh_inj _ (by omega) (by omega)]
      omega
  rw [sh_sh, show m + (n - m) = n - 1 + 1 by omega, ← sh_sh, prev_next] at hb
  exact hx.2 (D.root_step ho (by simp) hb)

end Data

end FStepB
end FrankPermutation
end GraphPuzzles
