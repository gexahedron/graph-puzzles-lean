module

public import GraphPuzzles.FrankPermutation.BalanceCount

@[expose] public section

/-!
# Lemma 9.3 of *Graph Puzzles IV.9*

The west windows of a frame and the east windows of its quarter-turn are the horizontal and the
vertical windows of the words of the permutation `α⁻¹ β`. The last equation is the second one for
the frame `D.turn.turn.turn`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Balance

open StepData

variable {n : ℕ} (D : StepData n)

theorem leftW_eq (x : Fin n) (j : ℕ) : D.leftW x j = cum (D.α⁻¹ * D.β) D.hl x (j + 1) := by
  simp only [leftW, dd, lU, cum, Finset.sum_range_succ', pow_zero, Equiv.Perm.one_apply]
  exact Nat.add_comm _ _

theorem westRise_eq (x : Fin n) (i : ℕ) :
    D.westRise x i = rise (D.α⁻¹ * D.β) D.hl D.vl D.q x i := by
  have e : D.idxW x (D.q + i) = idx (cum (D.α⁻¹ * D.β) D.hl x) (D.q + i) := by
    unfold idxW idx
    congr 1
    ext j
    rw [Finset.mem_filter, Finset.mem_filter, leftW_eq]
  rw [westRise, rise, e]
  rfl

theorem turn_eastRise_eq (y : Fin n) (i : ℕ) :
    D.turn.eastRise y i = width (D.α⁻¹ * D.β) D.hl D.vl D.p y i := by
  simp only [eastRise, width, Y, idxE, idx, X, lW, cum, turn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ,
    ← pow_succ']

/-- The first equation of (`bm:eq:balance`). -/
theorem west_balance (hD : D.Valid) :
    (D.deltaW : ℤ) - D.turn.deltaE = ((D.p : ℤ) - D.q) * D.m := by
  have h := sum_balance (D.α⁻¹ * D.β) D.p hD.hl_pos hD.vl_pos hD.hl_le D.m hD.sum_hl hD.sum_vl
  simp only [← westRise_eq, ← turn_eastRise_eq] at h
  exact h

/-- A frame and its half-turn have the same sum of the weights of the west pairs. -/
theorem half_deltaW (hw : WindowStatement) (hD : D.Valid) (hH : D.half.Valid)
    (hhh : D.half.half = D) : D.half.deltaW = D.deltaW := by
  have h1 := fun x i hi ↦ (hw n D hD x i hi).1
  have h2 := fun x i hi ↦ (hw n D.half hH x i hi).1
  rw [hhh] at h2
  have hp : D.half.p = D.p := rfl
  simp only [deltaW, Finset.sum_sigma', hp]
  refine Finset.sum_bij'
    (fun s _ ↦ ⟨(D.half.westPartner s.1 s.2).1, (D.half.westPartner s.1 s.2).2⟩)
    (fun s _ ↦ ⟨(D.westPartner s.1 s.2).1, (D.westPartner s.1 s.2).2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, i⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hs ⊢
    exact (h2 x i hs).1
  · rintro ⟨x, i⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hs ⊢
    exact (h1 x i hs).1
  · rintro ⟨x, i⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hs
    simp only [(h2 x i hs).2.2]
  · rintro ⟨x, i⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hs
    simp only [(h1 x i hs).2.2]
  · rintro ⟨x, i⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hs
    simp only [(h2 x i hs).2.1]

/-- **Lemma 9.3** (`bm:lem:balance`). -/
theorem balanceStatement (hw : WindowStatement) (ht : TurnValidStatement) : BalanceStatement := by
  intro n D hD
  refine ⟨?_, west_balance D hD, ?_⟩
  · have h := sum_rise (D.α⁻¹ * D.β) (v := D.vl) hD.hl_pos hD.hl_le
    rw [hD.sum_vl] at h
    simpa only [← westRise_eq] using h
  · have h1 := (ht n D).2 hD
    have h2 := (ht n D.turn).2 h1
    have h3 := (ht n D.turn.turn).2 h2
    have h := west_balance D.turn.turn.turn h3
    rw [(ht n D).1] at h
    have e : D.turn.turn.turn.deltaW = D.turn.deltaW :=
      half_deltaW D.turn hw h1 h3 (ht n D.turn).1
    have em : D.turn.turn.turn.m = D.m := by
      simp only [m, turn]
      ring
    have ep : D.turn.turn.turn.p = D.q := rfl
    have eq : D.turn.turn.turn.q = D.p := rfl
    rw [e, em, ep, eq] at h
    linarith

end Balance
end FrankPermutation
end GraphPuzzles
