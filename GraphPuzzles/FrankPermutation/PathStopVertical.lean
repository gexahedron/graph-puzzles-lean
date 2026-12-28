module

public import GraphPuzzles.FrankPermutation.PathStopHorizontal

@[expose] public section

/-!
# Lane `pathstop`: the path followed by `V_k` and `W_k`

Section 10.4 of *Graph Puzzles IV.9*: a vertical stop.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace PathStop

open PM StepData

variable {n : ℕ} {D : StepData n}

/-- The claim `X_k < q` in Section 10.4: otherwise `W_k` has the label of the origin and the
opposite sign. -/
theorem X_lt (hM : MarksStatement) (hG : D.IsGrid) {x : Fin n} {k : ℕ} (hs : D.StopV x k) :
    D.X x k < D.q := by
  obtain ⟨R, S, hR⟩ := hG.exists_at x
  have hrow := rowB hM hG hR
  have hk := hs.one_le
  have h1 := hs.width
  have h2 := hs.rise_before
  have h3 := hs.stop
  by_contra h
  have h4 : D.X x k = D.q := by omega
  have hmB := m_eqB D
  have hv : D.repB x noShift (V k) = D.DD * D.q + D.Y x (k - 1) := by
    simp [StepData.repB, StepData.px, StepData.py, noShift, h4]
  have hw : D.repB x noShift (W k) = D.DD * D.q + D.Y x k := by
    simp [StepData.repB, StepData.px, StepData.py, noShift, h4]
  have h0 : D.repB x noShift (U 0) = 0 := by
    simp [StepData.repB, StepData.px, StepData.py, noShift]
  have hp := ((hM n D hG x R S hR).2.2 (V k) (W k) (by simp [VPair, hk])).2
  have hb := hrow.not_between (z := V k) (w := U 0) hk trivial hp 0 1
  rw [hv, hw, h0] at hb
  have he : D.repB x noShift (W k) = D.repB x noShift (U 0) + 1 * D.m := by
    rw [hw, h0]
    by_contra hne
    apply hb
    constructor <;> omega
  have := hrow.parity hG.odd (z := W k) (z' := U 0) hk trivial he
  simp [PM.isEven] at this

/-- **Section 10.4** (a vertical stop). -/
theorem vertical (hM : MarksStatement) (hI : PathInitialStatement) :
    PathVerticalStatement := by
  intro n D hG x a k ⟨ha, hs, hYZ⟩
  have hD := hG.valid
  have hk1 := hs.one_le
  have hYk := hs.stop
  have hr1 := hD.hl_pos x
  have hstep : D.Y x k ≤ D.Y x (k - 1) + D.p := by
    have h1 := Y_succ D x (k - 1)
    have h2 := hD.vl_le (D.α (D.lW x (k - 1)))
    rw [show k - 1 + 1 = k by omega] at h1
    omega
  have hk : 2 ≤ k := by
    by_contra h
    rw [show k - 1 = 0 by omega, Y_zero] at hstep
    omega
  have ha1 := one_le_a hD ha
  have hl := ha.rise
  have hwa := ha.width
  simp only [StepData.leftW] at hwa
  have hXq := X_lt hM hG hs
  have hXr : D.hl x < D.X x k := by
    have := X_mono hD x (show 1 < k by omega)
    rwa [X_one] at this
  have hYb := hs.rise_before
  have hZ1 : D.Z x 1 ≤ D.Z x a := (Z_mono hD x).monotone ha1
  have hHp : D.HH = 2 * D.q + 1 := rfl
  have hDp : D.DD = 2 * D.p + 1 := rfl
  have hH0 : 0 ≤ D.HH := by omega
  have hD0 : 0 ≤ D.DD := by omega
  have hmA := m_eqA D
  have hmB := m_eqB D
  have hpy : ∀ z ∈ trim a k, D.px x z ≤ D.q ∧ D.py x z ≤ D.Z x a := by
    intro z hz
    rcases (mem_trim' hk1).1 hz with h | rfl
    · have := bounds hD x h
      have := (X_mono hD x).monotone (show k - 1 ≤ k by omega)
      omega
    · simp only [StepData.px, StepData.py]; omega
  obtain ⟨hi0, hA0, hB0, -, -, hUB, hUA0, -⟩ := hI n D hG x a k (trim a k) ha (by omega)
    (.inr ⟨hk, rfl⟩) (fun z hz ↦ (hpy z hz).1)
    (fun z hz ↦ by have := (hpy z hz).2; omega)
  have hUA := hUA0 (fun z hz ↦ (hpy z hz).2)
  have hmem := fun z ↦ mem_full' (a := a) hk1 (z := z)
  have hok : ∀ z ∈ full a k, z.Ok := fun z ↦ ok_full
  have hVmem : V k ∈ trim a k := (mem_trim' hk1).2 (.inr rfl)
  have hUmem : ∀ j ≤ a, U j ∈ trim a k := fun j hj ↦
    mem_trim.2 ⟨by simp, mem_full.2 (.inl ⟨j, hj, rfl⟩)⟩
  -- representatives in the first list
  have hsame : ∀ z ∈ trim a k, D.repA x (lastShift k) z = D.repA x noShift z := by
    intro z hz
    simp [StepData.repA, lastShift, noShift, (mem_trim.1 hz).1]
  have huW : D.repA x (lastShift k) (W k) = D.X x k - D.HH * D.Y x k + D.m := by
    simp [StepData.repA, StepData.px, StepData.py, lastShift]
  have huV : D.repA x (lastShift k) (V k) = D.X x k - D.HH * D.Y x (k - 1) := by
    simp [StepData.repA, StepData.px, StepData.py, lastShift]
  have huU : D.repA x (lastShift k) (U 0) = 0 := by
    simp [StepData.repA, StepData.px, StepData.py, lastShift]
  have e1 : D.HH * ((D.p : ℤ) + 1) ≤ D.HH * D.Y x k :=
    mul_le_mul_of_nonneg_left (by omega) hH0
  have e2 : D.HH * (D.Y x k : ℤ) ≤ D.HH * (D.Y x (k - 1) + D.p) :=
    mul_le_mul_of_nonneg_left (by omega) hH0
  rw [mul_add] at e1 e2
  have hVW : D.repA x (lastShift k) (V k) < D.repA x (lastShift k) (W k) := by
    rw [huV, huW]; omega
  have hWU : D.repA x (lastShift k) (W k) < D.repA x (lastShift k) (U 0) := by
    rw [huU, huW]; omega
  have hW1 : (D.hl x : ℤ) - D.HH * D.p ≤ D.repA x (lastShift k) (W k) := by
    have := (hA0 (V k) hVmem).1
    rw [← hsame _ hVmem] at this
    omega
  have hW2 : D.repA x (lastShift k) (W k) ≤ D.hl x := by
    rw [huU] at hWU; omega
  have hWA : D.WinA x (full a k) (D.repA x (lastShift k)) := by
    intro z hz
    rcases (hmem z).1 hz with h | rfl
    · rw [hsame z h]; exact hA0 z h
    · exact ⟨hW1, hW2⟩
  -- the label of `W_k` is new
  obtain ⟨R, S, hR⟩ := hG.exists_at x
  have hrow := rowA hM hG hR
  have hlW : D.lb x (W k) = D.β (D.lb x (V k)) :=
    ((hM n D hG x R S hR).2.2 (V k) (W k) (by simp [VPair, hk1])).1
  have hnew : ∀ z ∈ trim a k, D.lb x (W k) ≠ D.lb x z := by
    intro z hz h
    have h1 := repA_eq_of_lb hM hG (e := lastShift k) (e' := noShift) (show (W k).Ok from hk1)
      (ok_trim hz) h hW1 hW2 (hA0 z hz).1 (hA0 z hz).2
    have hpar : z.isEven = true → False := by
      intro hev
      have h2 : D.repA x noShift z = D.repA x noShift (W k) + 1 * D.m := by
        rw [← h1, repA_eq D x (lastShift k)]; simp [lastShift]
      have := hrow.parity hG.odd (ok_trim hz) (show (W k).Ok from hk1) h2
      rw [hev] at this
      simp [PM.isEven] at this
    obtain ⟨-, hz'⟩ := mem_trim.1 hz
    rcases mem_full.1 hz' with ⟨j, -, rfl⟩ | ⟨j, h2, h3, rfl⟩ | ⟨i, h2, h3, rfl⟩ | ⟨i, -, -, rfl⟩
    · exact hpar rfl
    · rw [hlW] at h
      have h4 : D.lb x (V k) = D.lb x (U (j - 1)) := D.β.injective h
      exact PM.noConfusion (hi0 hVmem (hUmem (j - 1) (by omega)) h4)
    · have h4 : D.repA x noShift (V i) = D.X x i - D.HH * D.Y x (i - 1) := by
        simp [StepData.repA, StepData.px, StepData.py, noShift]
      rw [huW, h4, hmA] at h1
      have h5 : (D.X x k : ℤ) - D.X x i + D.q + 1 =
          D.HH * ((D.Y x k : ℤ) - D.p - D.Y x (i - 1)) := by
        rw [mul_sub, mul_sub]; linarith
      have h6 := (X_mono hD x).monotone h3
      have h7 : 0 < D.X x i := by
        have := X_mono hD x (show 0 < i by omega)
        rwa [X_zero] at this
      have h8 : 0 < D.HH * ((D.Y x k : ℤ) - D.p - D.Y x (i - 1)) := by omega
      have h9 := (mul_pos_iff_of_pos_left (show 0 < D.HH by omega)).1 h8
      have h10 : D.HH * 1 ≤ D.HH * ((D.Y x k : ℤ) - D.p - D.Y x (i - 1)) :=
        mul_le_mul_of_nonneg_left (by omega) hH0
      omega
    · exact hpar rfl
  have hinj : Set.InjOn (D.lb x) (full a k) := insert_injOn hmem hi0 hnew
  -- the second list
  have hvW : D.repB x leftShift (W k) = D.DD * D.X x k + D.Y x k := by
    simp [StepData.repB, StepData.px, StepData.py, leftShift, PM.isLeft]
  have hvV : D.repB x leftShift (V k) = D.DD * D.X x k + D.Y x (k - 1) := by
    simp [StepData.repB, StepData.px, StepData.py, leftShift, PM.isLeft]
  have hBVW : D.repB x leftShift (V k) ≤ D.repB x leftShift (W k) := by
    rw [hvV, hvW]; omega
  have hWB : D.WinB x (full a k) (D.repB x leftShift) := by
    intro z hz
    rcases (hmem z).1 hz with h | rfl
    · exact hB0 z h
    · have e3 : D.DD * ((D.X x k : ℤ) + 1) ≤ D.DD * D.q :=
        mul_le_mul_of_nonneg_left (by omega) hD0
      rw [mul_add] at e3
      refine ⟨(hB0 (V k) hVmem).1.trans_le hBVW, ?_⟩
      rw [hvW]; omega
  refine ⟨hk, hinj, hWA, hWB, ?_, ?_, ?_, ?_, hVW, hWU⟩
  · refine listA hM hG hok hinj ?_ (fun _ ↦ by simp [lastShift]) ?_ (by simp [lastShift]) hWA
    · intro z hz w hw hp
      have hz' : z ≠ W k := by
        rintro rfl
        rcases w with l | l | l | l <;>
          simp only [HPair, decide_eq_true_eq, Bool.false_eq_true] at hp
        obtain ⟨-, rfl⟩ := hp
        rcases mem_full.1 hw with ⟨j, _, h⟩ | ⟨j, _, _, h⟩ | ⟨j, _, h2, h⟩ | ⟨j, _, _, h⟩ <;>
          simp only [reduceCtorEq, V.injEq] at h
        omega
      have hw' : w ≠ W k := by
        rintro rfl
        rcases z with l | l | l | l <;> simp [HPair] at hp
      simp [lastShift, hz', hw']
    · intro i hi
      rcases i with _ | i
      · simp [rt, lastShift]
      · have : i + 1 ≠ k := by omega
        simp [rt, lastShift, this]
  · refine listB hM hG hok hinj ha ?_ (fun _ ↦ rfl) rfl (fun _ _ _ ↦ rfl) rfl hWB
    intro z _ w _ hp
    rcases z with j | j | i | i <;> rcases w with l | l | l | l <;>
      simp only [VPair, Bool.false_eq_true] at hp <;> rfl
  · intro z hz
    rw [hsame _ (hUmem a le_rfl)]
    rcases (hmem z).1 hz with h | rfl
    · rw [hsame z h]; exact hUA z h
    · have := hUA (V k) hVmem
      rw [← hsame _ hVmem] at this
      exact this.trans hVW.le
  · intro z hz
    rcases (hmem z).1 hz with h | rfl
    · exact hUB z h
    · exact (hUB (V k) hVmem).trans hBVW

end PathStop
end FrankPermutation
end GraphPuzzles
