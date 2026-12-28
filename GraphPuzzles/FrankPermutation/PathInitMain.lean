module

public import GraphPuzzles.FrankPermutation.PathInitBasic

@[expose] public section

/-!
# The initial path (Section 10.2 of *Graph Puzzles IV.9*): the two lists
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace PathInit

open PM StepData

variable {n : ℕ} {D : StepData n}

/-- The path `X` with the bounds used in Section 10.2. -/
structure Ctx (D : StepData n) (x : Fin n) (a N : ℕ) (X : Finset PM) : Prop where
  valid : D.Valid
  sub : X ⊆ full a N
  one_le_a : 1 ≤ a
  left : ∀ j ≤ a, U j ∈ X
  memV : ∀ i, 1 ≤ i → i ≤ N → V i ∈ X
  memW : ∀ i, 1 ≤ i → i < N → W i ∈ X
  before : D.hl x + D.dd x (a - 1) ≤ D.q
  da_le : D.dd x a ≤ D.q
  da_gt : D.q < D.hl x + D.dd x a
  Za_lt : D.Z x a < D.p
  px_le : ∀ z ∈ X, D.px x z ≤ D.q
  py_le : ∀ z ∈ X, D.py x z ≤ D.p

variable {x : Fin n} {a N : ℕ} {X : Finset PM}

theorem ctx_of (hD : D.Valid) (hL : D.LeftShort x a)
    (hX : X = full a N ∨ (2 ≤ N ∧ X = trim a N)) (h1 : ∀ z ∈ X, D.px x z ≤ D.q)
    (h2 : ∀ z ∈ X, D.py x z ≤ D.p) : Ctx D x a N X := by
  have ha : 1 ≤ a := by
    by_contra hcon
    have h := hL.stop
    have h' := hD.hl_le x
    rw [show a = 0 by omega, leftW, dd_zero] at h
    omega
  have hs : X ⊆ full a N := by
    rcases hX with rfl | ⟨_, rfl⟩
    · exact subset_rfl
    · exact Finset.erase_subset _ _
  have hm : ∀ z ∈ full a N, z ≠ W N → z ∈ X := by
    intro z hz hne
    rcases hX with rfl | ⟨_, rfl⟩
    · exact hz
    · exact Finset.mem_erase.2 ⟨hne, hz⟩
  have hb := hL.before (a - 1) (by omega)
  have hw := hL.width
  have hst := hL.stop
  simp only [leftW] at hb hw hst
  exact ⟨hD, hs, ha, fun j hj ↦ hm _ (mem_full.2 (Or.inl ⟨j, hj, rfl⟩)) (by simp),
    fun i hi hi' ↦ hm _ (mem_full.2 (Or.inr (Or.inr (Or.inl ⟨i, hi, hi', rfl⟩)))) (by simp),
    fun i hi hi' ↦ hm _ (mem_full.2 (Or.inr (Or.inr (Or.inr ⟨i, hi, hi'.le, rfl⟩))))
      (by simp only [ne_eq, W.injEq]; omega), hb, by omega, hst, hL.rise, h1, h2⟩

theorem repA_eq (z : PM) : D.repA x noShift z = D.px x z - (2 * D.q + 1) * D.py x z := by
  simp [repA, noShift, HH]

theorem repB_left {z : PM} (hz : z.isLeft = true) :
    D.repB x leftShift z = (2 * D.p + 1) * (D.px x z + D.q) + D.py x z + D.p + 1 := by
  simp only [repB, leftShift, hz, ↓reduceIte, DD, m]
  push_cast
  ring

theorem repB_right {z : PM} (hz : z.isLeft = false) :
    D.repB x leftShift z = (2 * D.p + 1) * D.px x z + D.py x z := by
  simp [repB, leftShift, hz, DD]

theorem m_eq : (D.m : ℤ) = (2 * D.p + 1) * D.q + D.p + 1 := by
  simp only [m]
  push_cast
  ring

namespace Ctx

variable (c : Ctx D x a N X)
include c

/-- All abscissae are at least `-d_a`, all ordinates are nonnegative. -/
theorem low {z : PM} (hz : z ∈ X) : -(D.dd x a : ℤ) ≤ D.px x z ∧ 0 ≤ D.py x z := by
  cases hl : z.isLeft
  · obtain ⟨u, y, hu, hy, -⟩ := right_bounds c.valid x (c.sub hz) hl
    omega
  · obtain ⟨d, y, hd, hy, h, -⟩ := left_bounds c.valid x (c.sub hz) hl
    omega

theorem winA : D.WinA x X (D.repA x noShift) := by
  intro z hz
  rw [repA_eq, HH]
  have hx := c.px_le z hz
  have hy := c.py_le z hz
  have hr := c.valid.hl_le x
  have hda := c.da_le
  have hZa := c.Za_lt
  cases hl : z.isLeft
  · obtain ⟨u, y, hu, hy', h1, h2, -⟩ := right_bounds c.valid x (c.sub hz) hl
    rw [hu] at hx ⊢
    rw [hy'] at hy ⊢
    have h3 := mul_le_mul_of_nonneg_left hy (show (0 : ℤ) ≤ 2 * D.q + 1 by omega)
    refine ⟨by omega, ?_⟩
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · rw [h0, h2 h0]
      simp
    · have := lexA (x := u) (x' := 0) (y := y) (y' := 0) (q := D.q) (by omega) (by omega)
        (by omega)
      omega
  · obtain ⟨d, y, hd, hy', h1, h2, -⟩ := left_bounds c.valid x (c.sub hz) hl
    rw [hd] at hx ⊢
    rw [hy'] at hy ⊢
    have h3 := lexA (x := D.hl x) (x' := -(d : ℤ)) (y := D.p) (y' := y) (q := D.q) (by omega)
      (by omega) (by omega)
    have h4 := mul_nonneg (show (0 : ℤ) ≤ 2 * D.q + 1 by omega) (show (0 : ℤ) ≤ y by omega)
    omega

theorem winB : D.WinB x X (D.repB x leftShift) := by
  intro z hz
  rw [m_eq]
  have hx := c.px_le z hz
  have hy := c.py_le z hz
  have hr := c.valid.hl_pos x
  have hda := c.da_le
  have hZa := c.Za_lt
  have hZ1 := (Z_strictMono c.valid x).monotone c.one_le_a
  cases hl : z.isLeft
  · rw [repB_right hl]
    obtain ⟨u, y, hu, hy', h1, h2, -⟩ := right_bounds c.valid x (c.sub hz) hl
    rw [hu] at hx ⊢
    rw [hy'] at hy ⊢
    have h3 := lexB (x := 0) (x' := u) (y := D.Z x 1) (y' := y) (p := D.p) (by omega) (by omega)
      (by omega)
    have h4 := mul_le_mul_of_nonneg_left hx (show (0 : ℤ) ≤ 2 * D.p + 1 by omega)
    omega
  · rw [repB_left hl]
    obtain ⟨d, y, hd, hy', h1, h2, h3, -⟩ := left_bounds c.valid x (c.sub hz) hl
    rw [hd] at hx ⊢
    rw [hy'] at hy ⊢
    have h4 := mul_nonneg (show (0 : ℤ) ≤ 2 * D.p + 1 by omega)
      (show (0 : ℤ) ≤ -(d : ℤ) + D.q by omega)
    refine ⟨by omega, ?_⟩
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · have := h3 h0
      rw [h0]
      simp only [Nat.cast_zero, neg_zero, zero_add]
      omega
    · have := lexB (x := -(d : ℤ) + D.q) (x' := D.q) (y := y) (y' := D.Z x 1) (p := D.p)
        (by omega) (by omega) (by omega)
      omega

/-- The first projection determines the mark. -/
theorem injA : Set.InjOn (D.repA x noShift) X := by
  intro z hz z' hz' h
  simp only [repA_eq] at h
  have h1 := c.px_le z hz
  have h2 := c.px_le z' hz'
  have h3 := (c.low hz).1
  have h4 := (c.low hz').1
  have hda := c.da_le
  have hy : D.py x z = D.py x z' := by
    rcases lt_trichotomy (D.py x z) (D.py x z') with h0 | h0 | h0
    · have := lexA (x := D.px x z') (x' := D.px x z) (q := D.q) (by omega) (by omega) h0
      omega
    · exact h0
    · have := lexA (x := D.px x z) (x' := D.px x z') (q := D.q) (by omega) (by omega) h0
      omega
  rw [hy] at h
  exact coord_inj c.valid x (ok_of_mem (c.sub hz)) (ok_of_mem (c.sub hz')) (by omega) hy

theorem first_left {z : PM} (hz : z ∈ X) :
    D.repB x leftShift (U a) ≤ D.repB x leftShift z := by
  have hda := c.da_le
  have hZa := c.Za_lt
  have hag := c.da_gt
  rw [repB_left rfl]
  simp only [px, py]
  cases hl : z.isLeft
  · rw [repB_right hl]
    obtain ⟨u, y, hu, hy', h1, h2, -⟩ := right_bounds c.valid x (c.sub hz) hl
    rw [hu, hy']
    have := lexB (x := -(D.dd x a : ℤ) + D.q) (x' := u) (y := D.Z x a + D.p + 1) (y' := y)
      (p := D.p) (by omega) (by omega) (by omega)
    omega
  · obtain ⟨d, y, hd, hy', h1, h2, h3, h4⟩ := left_bounds c.valid x (c.sub hz) hl
    rcases h4 with rfl | h4
    · rw [repB_left rfl]
      simp only [px, py]
      exact le_rfl
    · rw [repB_left hl, hd, hy']
      have := lexB (x := -(D.dd x a : ℤ) + D.q) (x' := -(d : ℤ) + D.q) (y := D.Z x a) (y' := y)
        (p := D.p) (by omega) (by omega) (by omega)
      omega

end Ctx

/-- Two consecutive elements of a row have no element of the row between them. -/
theorem no_between {R : ℤ → ℤ} (hR : StrictMono R) (i k : ℤ) :
    ¬ (R i < R k ∧ R k < R (i + 1)) := by
  rw [hR.lt_iff_lt, hR.lt_iff_lt]
  omega

theorem isLeft_of_VPair {z z' : PM} (h : VPair z z' = true) : z.isLeft = z'.isLeft := by
  cases z <;> cases z' <;> simp_all [VPair, isLeft]

theorem px_rt (i : ℕ) : D.px x (rt i) = D.X x i := by
  unfold rt
  split_ifs with h
  · simp [px, h]
  · rfl

theorem py_rt (i : ℕ) : D.py x (rt i) = D.Y x i := by
  unfold rt
  split_ifs with h
  · simp [py, h]
  · rfl

/-- **Section 10.2**, the initial path. -/
theorem pathInitialStatement (hM : MarksStatement) : PathInitialStatement := by
  intro n D hD x a N X hL hN hX hpx hpy
  have c := ctx_of hD.valid hL hX hpx hpy
  obtain ⟨R, S, hG⟩ := hD.exists_at x
  obtain ⟨h1, h2, h3⟩ := hM n D hD x R S hG
  have hR : StrictMono R := strictMono_int_of_lt_succ fun i ↦ by
    have := hD.valid.hl_pos ((D.α ^ i) x)
    rw [hG.R_succ]
    omega
  have hS : StrictMono S := strictMono_int_of_lt_succ fun i ↦ by
    have := hD.valid.vl_pos ((D.β ^ i) x)
    rw [hG.S_succ]
    omega
  have hok : ∀ z ∈ X, z.Ok := fun z hz ↦ ok_of_mem (c.sub hz)
  have hiA : ∀ z ∈ X, ∃ i, R i = D.repA x noShift z ∧ (D.α ^ i) x = D.lb x z := fun z hz ↦ by
    obtain ⟨i, j, hi, -, hil, -⟩ := h1 z (hok z hz)
    exact ⟨i, hi, hil⟩
  have hiB : ∀ z ∈ X, ∃ i, S i = D.repB x leftShift z ∧ (D.β ^ i) x = D.lb x z := fun z hz ↦ by
    obtain ⟨i, j, -, hj, -, hjl, -⟩ := h1 z (hok z hz)
    obtain ⟨k, hk, hk'⟩ := index_of_mark hD.valid.cycB x _ S D.m hG.S_period j hjl (leftShift z)
      (by unfold leftShift; split_ifs <;> simp)
    refine ⟨k, ?_, hk'⟩
    rw [hk, hj]
    simp [repB, noShift]
  have hwA := c.winA
  have hwB := c.winB
  have hda := c.da_le
  have hZa := c.Za_lt
  have hHp : (D.HH * D.p : ℤ) < D.m := by
    simp only [HH, m]
    push_cast
    have : (2 * (D.q : ℤ) + 1) * D.p = 2 * D.p * D.q + D.p := by ring
    omega
  have hinj : Set.InjOn (D.lb x) X := by
    intro z hz z' hz' h
    obtain ⟨i, hi, hil⟩ := hiA z hz
    obtain ⟨j, hj, hjl⟩ := hiA z' hz'
    have e1 := hwA z hz
    have e2 := hwA z' hz'
    have := eq_of_label hD.valid.cycA x R D.m hG.R_period hR i j (by rw [hil, hjl]; exact h)
      (by omega) (by omega)
    subst this
    exact c.injA hz hz' (hi.symm.trans hj)
  refine ⟨hinj, hwA, hwB, ⟨c.injA, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun z hz ↦ c.first_left hz, ?_, ?_⟩
  · intro z hz z' hz' h
    have h4 := (h2 z z' h).2
    have h5 := hD.valid.hl_pos (D.lb x z)
    refine ⟨by omega, fun w hw ↦ ?_⟩
    obtain ⟨i, hi, hil⟩ := hiA z hz
    obtain ⟨k, hk, -⟩ := hiA w hw
    rw [h4, ← hil, ← hi, ← hG.R_succ, ← hk]
    exact no_between hR i k
  · intro j hj hja
    rw [repA_eq, repA_eq]
    simp only [px, py]
    have h4 := Z_strictMono hD.valid x (show j < j + 1 by omega)
    have h5 := (dd_strictMono hD.valid x).monotone hja.le
    exact lexA (by omega) (by omega) (by omega)
  · intro i hi
    rw [repA_eq, repA_eq, px_rt, px_rt, py_rt, py_rt]
    have h4 := Y_strictMono hD.valid x (show i < i + 1 by omega)
    have h5 := c.px_le _ (c.memW (i + 1) (by omega) hi)
    simp only [px] at h5
    exact lexA (by omega) (by omega) (by omega)
  · intro z hz
    have h4 := (hwA z hz).2
    rw [repA_eq (V 1)]
    simp only [px, py, X_one, Nat.sub_self, Y_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact h4
  · intro z hz z' hz' h
    obtain ⟨i, hi, hil⟩ := hiB z hz
    obtain ⟨j, hj, hjl⟩ := hiB z' hz'
    have := hS.injective (hi.trans (h.trans hj.symm))
    subst this
    exact hinj hz hz' (hil.symm.trans hjl)
  · intro z hz z' hz' h
    have h4 : D.repB x leftShift z' = D.repB x leftShift z + D.vl (D.lb x z) := by
      have h4 := (h3 z z' h).2
      have h5 : leftShift z = leftShift z' := by simp only [leftShift, isLeft_of_VPair h]
      simp only [repB, noShift, zero_mul, add_zero] at h4
      simp only [repB, h5]
      omega
    have h5 := hD.valid.vl_pos (D.lb x z)
    refine ⟨by omega, fun w hw ↦ ?_⟩
    obtain ⟨i, hi, hil⟩ := hiB z hz
    obtain ⟨k, hk, -⟩ := hiB w hw
    rw [h4, ← hil, ← hi, ← hG.S_succ, ← hk]
    exact no_between hS i k
  · intro j hj
    rw [repB_left rfl, repB_left rfl]
    simp only [px, py]
    have h4 := dd_strictMono hD.valid x (show j < j + 1 by omega)
    have h5 := (Z_strictMono hD.valid x).monotone hj.le
    have := lexB (x := -(D.dd x (j + 1) : ℤ) + D.q) (x' := -(D.dd x j : ℤ) + D.q)
      (y := D.Z x (j + 1)) (y' := D.Z x j) (p := D.p) (by omega) (by omega) (by omega)
    omega
  · intro i hi hiN
    rw [repB_right rfl, repB_right rfl]
    simp only [px, py]
    have h4 := X_strictMono hD.valid x (show i < i + 1 by omega)
    have h5 := c.py_le _ (c.memV (i + 1) (by omega) hiN)
    have h6 := (Y_strictMono hD.valid x).monotone (show i - 1 ≤ i + 1 - 1 by omega)
    simp only [py] at h5
    exact lexB (by omega) (by omega) (by omega)
  · intro j hj
    rw [repB_right rfl, repB_left rfl]
    simp only [px, py, X_one, Nat.sub_self, Y_zero, Nat.cast_zero, add_zero]
    have h4 := (dd_strictMono hD.valid x).monotone (show j ≤ a - 1 by omega)
    have h5 := c.before
    have := mul_le_mul_of_nonneg_left (show (D.hl x : ℤ) ≤ -(D.dd x j : ℤ) + D.q by omega)
      (show (0 : ℤ) ≤ 2 * D.p + 1 by omega)
    omega
  · intro z hz
    have h4 := (hwB z hz).2
    have h5 : D.repB x leftShift (P 1) = D.Z x 1 + D.m := by
      simp [repB, leftShift, isLeft, px, py]
    omega
  · intro hle z hz
    rw [repA_eq, repA_eq, show D.px x (U a) = -(D.dd x a : ℤ) from rfl,
      show D.py x (U a) = D.Z x a from rfl]
    have h4 := mul_le_mul_of_nonneg_left (hle z hz) (show (0 : ℤ) ≤ 2 * D.q + 1 by omega)
    have h5 := (c.low hz).1
    omega
  · intro hXf hlt z hz
    have hW : W N ∈ X := by
      rw [hXf]
      exact mem_full.2 (Or.inr (Or.inr (Or.inr ⟨N, hN, le_rfl, rfl⟩)))
    have h4 := c.px_le _ hW
    have h5 := (c.low hz).1
    by_cases hzW : z = W N
    · rw [hzW]
    · have h6 : D.py x z < D.Y x N := by
        cases hl : z.isLeft
        · obtain ⟨u, y, hu, hy', -, -, h7⟩ := right_bounds hD.valid x (c.sub hz) hl
          have := h7.resolve_left hzW
          omega
        · obtain ⟨d, y, hd, hy', -, h7, -⟩ := left_bounds hD.valid x (c.sub hz) hl
          omega
      rw [repA_eq, repA_eq]
      exact (lexA (by omega) (by omega) h6).le

end PathInit
end FrankPermutation
end GraphPuzzles
