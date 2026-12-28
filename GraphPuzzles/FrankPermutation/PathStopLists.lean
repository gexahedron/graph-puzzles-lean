module

public import GraphPuzzles.FrankPermutation.PathStopRow

@[expose] public section

/-!
# Lane `pathstop`: staircases and the form of the two lists

The recursions and the monotonicity of the numbers `d_j`, `Z_j`, `X_i`, `Y_i`, the two rows of a
grid, and the parts of `ListA` and `ListB` that hold for every choice of the shifts.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace PathStop

open PM StepData

variable {n : ℕ} {D : StepData n}

/-! ### Numbers -/

theorem m_eqA (D : StepData n) : (D.m : ℤ) = D.HH * D.p + D.q + 1 := by
  simp only [StepData.m, StepData.HH]; push_cast; ring

theorem m_eqB (D : StepData n) : (D.m : ℤ) = D.DD * D.q + D.p + 1 := by
  simp only [StepData.m, StepData.DD]; push_cast; ring

theorem dd_succ (D : StepData n) (x : Fin n) (j : ℕ) :
    D.dd x (j + 1) = D.dd x j + D.hl (D.lU x (j + 1)) := Finset.sum_range_succ _ _

theorem Z_succ (D : StepData n) (x : Fin n) (j : ℕ) :
    D.Z x (j + 1) = D.Z x j + D.vl (D.lU x j) := Finset.sum_range_succ _ _

theorem X_succ (D : StepData n) (x : Fin n) (i : ℕ) :
    D.X x (i + 1) = D.X x i + D.hl (D.lW x i) := Finset.sum_range_succ _ _

theorem Y_succ (D : StepData n) (x : Fin n) (i : ℕ) :
    D.Y x (i + 1) = D.Y x i + D.vl (D.α (D.lW x i)) := Finset.sum_range_succ _ _

@[simp] theorem dd_zero (D : StepData n) (x : Fin n) : D.dd x 0 = 0 := rfl
@[simp] theorem Z_zero (D : StepData n) (x : Fin n) : D.Z x 0 = 0 := rfl
@[simp] theorem X_zero (D : StepData n) (x : Fin n) : D.X x 0 = 0 := rfl
@[simp] theorem Y_zero (D : StepData n) (x : Fin n) : D.Y x 0 = 0 := rfl

theorem X_one (D : StepData n) (x : Fin n) : D.X x 1 = D.hl x := by
  simp [StepData.X, StepData.lW]

theorem dd_mono (hD : D.Valid) (x : Fin n) : StrictMono (D.dd x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.hl_pos (D.lU x (j + 1)); rw [dd_succ]; omega

theorem Z_mono (hD : D.Valid) (x : Fin n) : StrictMono (D.Z x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.vl_pos (D.lU x j); rw [Z_succ]; omega

theorem X_mono (hD : D.Valid) (x : Fin n) : StrictMono (D.X x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.hl_pos (D.lW x j); rw [X_succ]; omega

theorem Y_mono (hD : D.Valid) (x : Fin n) : StrictMono (D.Y x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.vl_pos (D.α (D.lW x j)); rw [Y_succ]; omega

/-- Since `r ≤ q`, the left staircase has at least one step to the north. -/
theorem one_le_a (hD : D.Valid) {x : Fin n} {a : ℕ} (h : D.LeftShort x a) : 1 ≤ a := by
  by_contra h0
  have h1 := h.stop
  have := hD.hl_le x
  rw [show a = 0 by omega] at h1
  simp only [StepData.leftW, dd_zero] at h1
  omega

/-! ### The two rows -/

theorem rowA (hM : MarksStatement) (hG : D.IsGrid) {x : Fin n} {R S : ℤ → ℤ}
    (h : D.GridAt x R S) : Row D.α D.hl x D.m R (D.repA x noShift) (D.lb x) where
  succ := h.R_succ
  period := h.R_period
  cyc := hG.valid.cycA
  pos := hG.valid.hl_pos
  mark := fun z hz ↦ by
    obtain ⟨i, j, h1, -, h3, -, h5, -⟩ := (hM n D hG x R S h).1 z hz
    exact ⟨i, h1, h3, h5⟩

theorem rowB (hM : MarksStatement) (hG : D.IsGrid) {x : Fin n} {R S : ℤ → ℤ}
    (h : D.GridAt x R S) : Row D.β D.vl x D.m S (D.repB x noShift) (D.lb x) where
  succ := h.S_succ
  period := h.S_period
  cyc := hG.valid.cycB
  pos := hG.valid.vl_pos
  mark := fun z hz ↦ by
    obtain ⟨i, j, -, h2, -, h4, -, h6⟩ := (hM n D hG x R S h).1 z hz
    exact ⟨j, h2, h4, h6⟩

theorem repA_eq (D : StepData n) (x : Fin n) (e : PM → ℤ) (z : PM) :
    D.repA x e z = D.repA x noShift z + e z * D.m := by
  simp [StepData.repA, noShift]

theorem repB_eq (D : StepData n) (x : Fin n) (e : PM → ℤ) (z : PM) :
    D.repB x e z = D.repB x noShift z + e z * D.m := by
  simp [StepData.repB, noShift]

/-! ### The form of the lists -/

/-- The first list. Only the last label needs the interval. -/
theorem listA (hM : MarksStatement) (hG : D.IsGrid) {x : Fin n} {a N : ℕ} {X : Finset PM}
    {e : PM → ℤ} (hX : ∀ z ∈ X, z.Ok) (hi : Set.InjOn (D.lb x) X)
    (he : ∀ z ∈ X, ∀ w ∈ X, HPair z w = true → e z = e w) (hU : ∀ j, e (U j) = 0)
    (hR : ∀ i, i < N → e (rt i) = 0) (hV : e (V 1) = 0) (hw : D.WinA x X (D.repA x e)) :
    ListA a N X (D.repA x e) := by
  obtain ⟨R, S, h⟩ := hG.exists_at x
  have hrow := rowA hM hG h
  have hD := hG.valid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw' hh
    rw [repA_eq D x e z, repA_eq D x e w] at hh
    exact hrow.injOn hX hi e hz hw' hh
  · intro z hz w hw' hp
    have h1 := ((hM n D hG x R S h).2.1 z w hp).2
    have h2 := hD.hl_pos (D.lb x z)
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [repA_eq D x e z, repA_eq D x e w, he z hz w hw' hp]; omega
    · rw [repA_eq D x e z, repA_eq D x e w, repA_eq D x e v, ← he z hz w hw' hp]
      exact hrow.not_between (hX z hz) (hX v hv) h1 _ _
  · intro j _ _
    have h1 := hD.hl_pos (D.lU x (j + 1))
    have h2 := hD.vl_pos (D.lU x j)
    simp only [StepData.repA, StepData.px, StepData.py, hU, dd_succ, Z_succ, StepData.HH]
    push_cast
    nlinarith
  · intro i hi'
    have h1 := hD.hl_le (D.lW x i)
    have h2 := hD.vl_pos (D.α (D.lW x i))
    have h3 : ∀ i, D.px x (rt i) = D.X x i := by
      intro i; rcases i with _ | i <;> simp [rt, StepData.px]
    have h4 : ∀ i, D.py x (rt i) = D.Y x i := by
      intro i; rcases i with _ | i <;> simp [rt, StepData.py]
    simp only [StepData.repA, h3, h4, hR i (by omega), hR (i + 1) hi', X_succ, Y_succ,
      StepData.HH]
    push_cast
    nlinarith
  · intro z hz
    refine (hw z hz).2.trans (le_of_eq ?_)
    simp [StepData.repA, StepData.px, StepData.py, hV, X_one]

/-- The second list. The left marks are shifted by `m`. -/
theorem listB (hM : MarksStatement) (hG : D.IsGrid) {x : Fin n} {a N : ℕ} {X : Finset PM}
    {e : PM → ℤ} (hX : ∀ z ∈ X, z.Ok) (hi : Set.InjOn (D.lb x) X) (ha : D.LeftShort x a)
    (he : ∀ z ∈ X, ∀ w ∈ X, VPair z w = true → e z = e w) (hU : ∀ j, e (U j) = 1)
    (hP : e (P 1) = 1) (hV : ∀ i, 1 ≤ i → i ≤ N → e (V i) = 0) (hV1 : e (V 1) = 0)
    (hw : D.WinB x X (D.repB x e)) : ListB a N X (D.repB x e) := by
  obtain ⟨R, S, h⟩ := hG.exists_at x
  have hrow := rowB hM hG h
  have hD := hG.valid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw' hh
    rw [repB_eq D x e z, repB_eq D x e w] at hh
    exact hrow.injOn hX hi e hz hw' hh
  · intro z hz w hw' hp
    have h1 := ((hM n D hG x R S h).2.2 z w hp).2
    have h2 := hD.vl_pos (D.lb x z)
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [repB_eq D x e z, repB_eq D x e w, he z hz w hw' hp]; omega
    · rw [repB_eq D x e z, repB_eq D x e w, repB_eq D x e v, ← he z hz w hw' hp]
      exact hrow.not_between (hX z hz) (hX v hv) h1 _ _
  · intro j _
    have h1 := hD.hl_pos (D.lU x (j + 1))
    have h2 := hD.vl_le (D.lU x j)
    simp only [StepData.repB, StepData.px, StepData.py, hU, dd_succ, Z_succ, StepData.DD]
    push_cast
    nlinarith
  · intro i h0 hi'
    obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have h1 := hD.hl_pos (D.lW x (i + 1))
    have h2 : D.Y x i ≤ D.Y x (i + 1) := (Y_mono hD x).monotone (by omega)
    simp only [StepData.repB, StepData.px, StepData.py, hV (i + 1) h0 hi'.le,
      hV (i + 1 + 1) (by omega) hi', X_succ D x (i + 1), StepData.DD, Nat.add_sub_cancel]
    push_cast
    nlinarith
  · intro j hj
    have h1 := ha.before j hj
    simp only [StepData.leftW] at h1
    have h2 : D.DD * (D.hl x + D.dd x j : ℤ) ≤ D.DD * D.q :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by simp only [StepData.DD]; positivity)
    have h3 := m_eqB D
    simp only [StepData.repB, StepData.px, StepData.py, hU, hV1, X_one, Nat.sub_self, Y_zero]
    push_cast
    nlinarith
  · intro z hz
    refine (hw z hz).2.trans (le_of_eq ?_)
    simp [StepData.repB, StepData.px, StepData.py, hP]

end PathStop
end FrankPermutation
end GraphPuzzles
