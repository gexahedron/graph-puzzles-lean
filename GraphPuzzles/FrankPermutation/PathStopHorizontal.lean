module

public import GraphPuzzles.FrankPermutation.PathStopLists

@[expose] public section

/-!
# Lane `pathstop`: the path followed by `V_k`

Bounds for the coordinates of the marks, and Section 10.3 of *Graph Puzzles IV.9*: a horizontal
stop with width at most `q + r`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace PathStop

open PM StepData

variable {n : ℕ} {D : StepData n}

/-- Bounds for the coordinates of the marks of the path. -/
theorem bounds (hD : D.Valid) (x : Fin n) {a N : ℕ} {z : PM} (hz : z ∈ full a N) :
    -(D.dd x a : ℤ) ≤ D.px x z ∧ D.px x z ≤ D.X x N ∧ 0 ≤ D.py x z ∧
      (D.py x z ≤ D.Z x a ∨ D.py x z ≤ D.Y x N) := by
  rcases mem_full.1 hz with ⟨j, h1, rfl⟩ | ⟨j, h0, h1, rfl⟩ | ⟨i, h0, h1, rfl⟩ | ⟨i, h0, h1, rfl⟩
  · have h2 := (dd_mono hD x).monotone h1
    have h3 := (Z_mono hD x).monotone h1
    simp only [StepData.px, StepData.py]; omega
  · have h2 := (dd_mono hD x).monotone (show j - 1 ≤ a by omega)
    have h3 := (Z_mono hD x).monotone h1
    simp only [StepData.px, StepData.py]; omega
  · have h2 := (X_mono hD x).monotone h1
    have h3 := (Y_mono hD x).monotone (show i - 1 ≤ N by omega)
    simp only [StepData.px, StepData.py]; omega
  · have h2 := (X_mono hD x).monotone h1
    have h3 := (Y_mono hD x).monotone h1
    simp only [StepData.px, StepData.py]; omega

/-- All marks of the path except `U_a` have abscissa at least `-d_{a-1}`. -/
theorem px_ge (hD : D.Valid) (x : Fin n) {a N : ℕ} {z : PM} (hz : z ∈ full a N) (hne : z ≠ U a) :
    -(D.dd x (a - 1) : ℤ) ≤ D.px x z := by
  rcases mem_full.1 hz with ⟨j, h1, rfl⟩ | ⟨j, h0, h1, rfl⟩ | ⟨i, h0, h1, rfl⟩ | ⟨i, h0, h1, rfl⟩
  · have : j ≠ a := fun h ↦ hne (by rw [h])
    have h2 := (dd_mono hD x).monotone (show j ≤ a - 1 by omega)
    simp only [StepData.px]; omega
  · have h2 := (dd_mono hD x).monotone (show j - 1 ≤ a - 1 by omega)
    simp only [StepData.px]; omega
  · simp only [StepData.px]; omega
  · simp only [StepData.px]; omega

/-- Marks with the same label have the same first representative, if both representatives lie in
the interval (`bm:eq:interval`). -/
theorem repA_eq_of_lb (hM : MarksStatement) (hG : D.IsGrid) {x : Fin n} {e e' : PM → ℤ}
    {z w : PM} (hz : z.Ok) (hw : w.Ok) (h : D.lb x z = D.lb x w)
    (h1 : (D.hl x : ℤ) - D.HH * D.p ≤ D.repA x e z) (h2 : D.repA x e z ≤ D.hl x)
    (h3 : (D.hl x : ℤ) - D.HH * D.p ≤ D.repA x e' w) (h4 : D.repA x e' w ≤ D.hl x) :
    D.repA x e z = D.repA x e' w := by
  obtain ⟨R, S, hR⟩ := hG.exists_at x
  have hm := m_eqA D
  rw [repA_eq D x e z] at *
  rw [repA_eq D x e' w] at *
  exact (rowA hM hG hR).rep_eq hz hw h (c := (D.hl x : ℤ) - D.HH * D.p - 1)
    (by linarith) (by linarith) (by linarith) (by linarith)

theorem insert_injOn {f : PM → Fin n} {X Y : Finset PM} {v : PM}
    (hY : ∀ z, z ∈ Y ↔ z ∈ X ∨ z = v) (hi : Set.InjOn f X) (hv : ∀ z ∈ X, f v ≠ f z) :
    Set.InjOn f Y := by
  intro z hz w hw h
  rcases (hY z).1 hz with h1 | rfl <;> rcases (hY w).1 hw with h2 | rfl
  · exact hi h1 h2 h
  · exact absurd h.symm (hv z h1)
  · exact absurd h (hv w h2)
  · rfl

/-- **Section 10.3** (a horizontal stop). -/
theorem horizontal (hM : MarksStatement) (hI : PathInitialStatement) :
    PathHorizontalStatement := by
  intro n D hG x a k ⟨ha, hs, hYZ, hXle⟩
  have hD := hG.valid
  have hk1 := hs.one_le
  have hXk := hs.stop
  have hr := hD.hl_le x
  have hr1 := hD.hl_pos x
  have hk : 2 ≤ k := by
    by_contra h
    rw [show k = 1 by omega, X_one] at hXk
    omega
  have ha1 := one_le_a hD ha
  have hwa := ha.width
  have hsa := ha.stop
  have hba := ha.before (a - 1) (by omega)
  have hl := ha.rise
  simp only [StepData.leftW] at hwa hsa hba
  have hXb := hs.width_before
  have hYb := hs.rise_before
  have hY1 : 1 ≤ D.Y x (k - 1) := by
    have := Y_mono hD x (show 0 < k - 1 by omega)
    simp only [Y_zero] at this; omega
  have hZ1 : D.Z x 1 ≤ D.Z x a := (Z_mono hD x).monotone ha1
  have hHp : D.HH = 2 * D.q + 1 := rfl
  have hDp : D.DD = 2 * D.p + 1 := rfl
  have hmA := m_eqA D
  have hmB := m_eqB D
  obtain ⟨hi0, hA0, hB0, -, -, hU0, hUA0, -⟩ := hI n D hG x a (k - 1) (full a (k - 1)) ha
    (by omega) (.inl rfl)
    (fun z hz ↦ by have := bounds hD x hz; omega) (fun z hz ↦ by have := bounds hD x hz; omega)
  have hUA := hUA0 (fun z hz ↦ by have := bounds hD x hz; omega)
  have hmem := fun z ↦ mem_trim' (a := a) hk1 (z := z)
  have hok : ∀ z ∈ trim a k, z.Ok := fun z ↦ ok_trim
  -- the first representative of `V_k`
  have huV : D.repA x noShift (V k) = D.X x k - D.HH * D.Y x (k - 1) := by
    simp [StepData.repA, StepData.px, StepData.py, noShift]
  have hH0 : 0 ≤ D.HH := by omega
  have hV1 : (D.hl x : ℤ) - D.HH * D.p ≤ D.repA x noShift (V k) := by
    have : D.HH * (D.Y x (k - 1) : ℤ) ≤ D.HH * D.p :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hYb) hH0
    rw [huV]; omega
  have hV2 : D.repA x noShift (V k) ≤ D.hl x := by
    have : D.HH * 1 ≤ D.HH * (D.Y x (k - 1) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hY1) hH0
    rw [huV]; omega
  have hWA : D.WinA x (trim a k) (D.repA x noShift) := by
    intro z hz
    rcases (hmem z).1 hz with h | rfl
    · exact hA0 z h
    · exact ⟨hV1, hV2⟩
  -- the label of `V_k` is new
  have hnew : ∀ z ∈ full a (k - 1), D.lb x (V k) ≠ D.lb x z := by
    intro z hz h
    have h1 := repA_eq_of_lb hM hG (e := noShift) (e' := noShift) (show (V k).Ok from hk1)
      (ok_full hz) h hV1 hV2 (hA0 z hz).1 (hA0 z hz).2
    have h2 : D.repA x noShift z = D.px x z - D.HH * D.py x z := by
      simp [StepData.repA, noShift]
    rw [huV, h2] at h1
    have h3 : (D.X x k : ℤ) - D.px x z = D.HH * (D.Y x (k - 1) - D.py x z) := by
      rw [mul_sub]; linarith
    have h4 := (bounds hD x hz).2.1
    by_cases hz' : z = U a
    · subst hz'
      have : D.HH * ((D.Y x (k - 1) : ℤ) - D.py x (U a)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hH0 (by simp only [StepData.py]; omega)
      omega
    · have h5 := px_ge hD x hz hz'
      have h6 : 0 < D.HH * ((D.Y x (k - 1) : ℤ) - D.py x z) := by omega
      have h7 : 0 < (D.Y x (k - 1) : ℤ) - D.py x z := (mul_pos_iff_of_pos_left (by omega)).1 h6
      have h8 : D.HH * 1 ≤ D.HH * ((D.Y x (k - 1) : ℤ) - D.py x z) :=
        mul_le_mul_of_nonneg_left (by omega) hH0
      omega
  have hinj : Set.InjOn (D.lb x) (trim a k) := insert_injOn hmem hi0 hnew
  -- the second list
  have hne1 : (V 1 : PM) ≠ V k := by simp; omega
  have hsame : ∀ z ∈ full a (k - 1), D.repB x (leftShiftV k) z = D.repB x leftShift z := by
    intro z hz
    have : z ≠ V k := by
      rintro rfl
      exact hnew _ hz rfl
    simp [StepData.repB, leftShiftV, leftShift, this]
  have hvV : D.repB x (leftShiftV k) (V k) = D.DD * D.X x k + D.Y x (k - 1) - D.m := by
    simp [StepData.repB, StepData.px, StepData.py, leftShiftV, PM.isLeft]; ring
  have hvV1 : D.repB x (leftShiftV k) (V 1) = D.DD * D.hl x := by
    simp [StepData.repB, StepData.px, StepData.py, leftShiftV, PM.isLeft, hne1, X_one]
  have hvU : D.repB x (leftShiftV k) (U a) = -(D.DD * D.dd x a) + D.Z x a + D.m := by
    simp [StepData.repB, StepData.px, StepData.py, leftShiftV, PM.isLeft]
  have hD0 : 0 ≤ D.DD := by omega
  have e1 : D.DD * ((D.q : ℤ) + 1) ≤ D.DD * D.X x k :=
    mul_le_mul_of_nonneg_left (by omega) hD0
  have e2 : D.DD * (D.X x k : ℤ) ≤ D.DD * (D.q + D.hl x) :=
    mul_le_mul_of_nonneg_left (by omega) hD0
  have e3 : D.DD * ((D.q : ℤ) + 1) ≤ D.DD * (D.hl x + D.dd x a) :=
    mul_le_mul_of_nonneg_left (by omega) hD0
  have e4 : D.DD * (D.hl x : ℤ) ≤ D.DD * D.q :=
    mul_le_mul_of_nonneg_left (by omega) hD0
  rw [mul_add] at e1 e2 e3
  rw [mul_add] at e3
  have hVV : D.repB x (leftShiftV k) (V k) < D.repB x (leftShiftV k) (V 1) := by
    rw [hvV, hvV1]; omega
  have hWB : D.WinB x (trim a k) (D.repB x (leftShiftV k)) := by
    intro z hz
    rcases (hmem z).1 hz with h | rfl
    · rw [hsame z h]; exact hB0 z h
    · rw [hvV]; omega
  refine ⟨hk, hinj, hWA, hWB, ?_, ?_, ?_, ?_, hVV⟩
  · exact listA hM hG hok hinj (fun _ _ _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl hWA
  · refine listB hM hG hok hinj ha ?_ (fun _ ↦ rfl) rfl ?_ ?_ hWB
    · intro z hz w hw hp
      rcases z with j | j | i | i <;> rcases w with l | l | l | l <;>
        simp only [VPair, decide_eq_true_eq, Bool.false_eq_true] at hp
      · rfl
      · obtain ⟨-, rfl⟩ := hp
        have : l ≠ k := by
          rintro rfl
          exact (mem_trim.1 hw).1 rfl
        simp [leftShiftV, PM.isLeft, this]
    · intro i _ h1
      have : i ≠ k := by omega
      simp [leftShiftV, PM.isLeft, this]
    · simp only [leftShiftV, PM.isLeft, hne1, Bool.false_eq_true, ↓reduceIte]
  · intro z hz
    rcases (hmem z).1 hz with h | rfl
    · exact hUA z h
    · have h1 : D.repA x noShift (U a) = -(D.dd x a) - D.HH * D.Z x a := by
        simp [StepData.repA, StepData.px, StepData.py, noShift]
      have h2 : D.HH * (D.Y x (k - 1) : ℤ) ≤ D.HH * D.Z x a :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hYZ) hH0
      rw [h1, huV]; omega
  · rw [hvU, hvV1]; omega

end PathStop
end FrankPermutation
end GraphPuzzles
