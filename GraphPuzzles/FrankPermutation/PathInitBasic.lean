module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The initial path (Section 10.2 of *Graph Puzzles IV.9*): coordinates

The sequences `d_j`, `Z_j`, `X_i`, `Y_i` are strictly increasing, distinct marks have distinct
coordinates, and the left and the right marks of `full a N` satisfy the bounds (`bm:eq:bounds`).
The two projections compare the marks lexicographically.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace PathInit

open PM StepData

variable {n : ℕ} {D : StepData n}

theorem dd_strictMono (hD : D.Valid) (x : Fin n) : StrictMono (D.dd x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.hl_pos (D.lU x (j + 1))
    simp only [dd, Finset.sum_range_succ]
    omega

theorem Z_strictMono (hD : D.Valid) (x : Fin n) : StrictMono (D.Z x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.vl_pos (D.lU x j)
    simp only [StepData.Z, Finset.sum_range_succ]
    omega

theorem X_strictMono (hD : D.Valid) (x : Fin n) : StrictMono (D.X x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.hl_pos (D.lW x j)
    simp only [StepData.X, Finset.sum_range_succ]
    omega

theorem Y_strictMono (hD : D.Valid) (x : Fin n) : StrictMono (D.Y x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.vl_pos (D.α (D.lW x j))
    simp only [StepData.Y, Finset.sum_range_succ]
    omega

@[simp] theorem dd_zero (x : Fin n) : D.dd x 0 = 0 := by simp [dd]
@[simp] theorem Z_zero (x : Fin n) : D.Z x 0 = 0 := by simp [StepData.Z]
@[simp] theorem X_zero (x : Fin n) : D.X x 0 = 0 := by simp [StepData.X]
@[simp] theorem Y_zero (x : Fin n) : D.Y x 0 = 0 := by simp [StepData.Y]
theorem X_one (x : Fin n) : D.X x 1 = D.hl x := by simp [StepData.X, lW]

/-- Every mark is a pair of coordinates; distinct marks have distinct coordinates. -/
theorem coord_inj (hD : D.Valid) (x : Fin n) {z z' : PM} (hz : z.Ok) (hz' : z'.Ok)
    (hx : D.px x z = D.px x z') (hy : D.py x z = D.py x z') : z = z' := by
  have hd := dd_strictMono hD x
  have hZ := Z_strictMono hD x
  have hX := X_strictMono hD x
  have hY := Y_strictMono hD x
  have hXp : ∀ i, 1 ≤ i → 0 < D.X x i := fun i hi ↦ by
    have := hX (show 0 < i by omega)
    rwa [X_zero] at this
  rcases z with j | j | j | j <;> rcases z' with l | l | l | l <;>
    simp only [px, py, Ok, neg_inj, Nat.cast_inj] at hx hy hz hz'
  · rw [hd.injective hx]
  · have h := hZ.injective hy
    have h' := hd.injective hx
    omega
  · have := hXp l hz'
    omega
  · have := hXp l hz'
    omega
  · have h := hZ.injective hy
    have h' := hd.injective hx
    omega
  · rw [hZ.injective hy]
  · have := hXp l hz'
    omega
  · have := hXp l hz'
    omega
  · have := hXp j hz
    omega
  · have := hXp j hz
    omega
  · rw [hX.injective hx]
  · have h := hX.injective hx
    have h' := hY.injective hy
    omega
  · have := hXp j hz
    omega
  · have := hXp j hz
    omega
  · have h := hX.injective hx
    have h' := hY.injective hy
    omega
  · rw [hX.injective hx]

theorem mem_full {a N : ℕ} {z : PM} : z ∈ full a N ↔
    (∃ j, j ≤ a ∧ z = U j) ∨ (∃ j, 1 ≤ j ∧ j ≤ a ∧ z = P j) ∨ (∃ i, 1 ≤ i ∧ i ≤ N ∧ z = V i) ∨
      ∃ i, 1 ≤ i ∧ i ≤ N ∧ z = W i := by
  simp only [full, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc,
    Nat.lt_succ_iff, or_assoc, and_assoc, eq_comm (b := z)]

theorem ok_of_mem {a N : ℕ} {z : PM} (hz : z ∈ full a N) : z.Ok := by
  rcases mem_full.1 hz with ⟨j, _, rfl⟩ | ⟨j, h, _, rfl⟩ | ⟨j, h, _, rfl⟩ | ⟨j, h, _, rfl⟩
  · trivial
  all_goals exact h

/-- The left marks. -/
theorem left_bounds (hD : D.Valid) (x : Fin n) {a N : ℕ} {z : PM} (hz : z ∈ full a N)
    (hl : z.isLeft = true) : ∃ d y : ℕ, D.px x z = -(d : ℤ) ∧ D.py x z = y ∧ d ≤ D.dd x a ∧
      y ≤ D.Z x a ∧ (d = 0 → y ≤ D.Z x 1) ∧ (z = U a ∨ d < D.dd x a) := by
  have hd := dd_strictMono hD x
  have hZ := Z_strictMono hD x
  rcases mem_full.1 hz with ⟨j, h, rfl⟩ | ⟨j, h, h', rfl⟩ | ⟨j, h, _, rfl⟩ | ⟨j, h, _, rfl⟩
  · refine ⟨D.dd x j, D.Z x j, rfl, rfl, hd.monotone h, hZ.monotone h, fun h0 ↦ ?_, ?_⟩
    · rw [← dd_zero (D := D) x] at h0
      exact hZ.monotone (by rw [hd.injective h0]; omega)
    · rcases h.eq_or_lt with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (hd h)
  · refine ⟨D.dd x (j - 1), D.Z x j, rfl, rfl, hd.monotone (by omega), hZ.monotone h',
      fun h0 ↦ ?_, Or.inr (hd (by omega))⟩
    rw [← dd_zero (D := D) x] at h0
    have := hd.injective h0
    exact hZ.monotone (by omega)
  · simp [isLeft] at hl
  · simp [isLeft] at hl

/-- The right marks. -/
theorem right_bounds (hD : D.Valid) (x : Fin n) {a N : ℕ} {z : PM} (hz : z ∈ full a N)
    (hl : z.isLeft = false) : ∃ u y : ℕ, D.px x z = u ∧ D.py x z = y ∧ D.hl x ≤ u ∧
      (y = 0 → u = D.hl x) ∧ (z = W N ∨ y < D.Y x N) := by
  have hX := X_strictMono hD x
  have hY := Y_strictMono hD x
  rcases mem_full.1 hz with ⟨j, h, rfl⟩ | ⟨j, h, h', rfl⟩ | ⟨j, h, h', rfl⟩ | ⟨j, h, h', rfl⟩
  · simp [isLeft] at hl
  · simp [isLeft] at hl
  · refine ⟨D.X x j, D.Y x (j - 1), rfl, rfl, ?_, fun h0 ↦ ?_, Or.inr (hY (by omega))⟩
    · rw [← X_one]
      exact hX.monotone h
    · rw [← Y_zero (D := D) x] at h0
      have := hY.injective h0
      rw [← X_one, show j = 1 by omega]
  · refine ⟨D.X x j, D.Y x j, rfl, rfl, ?_, fun h0 ↦ ?_, ?_⟩
    · rw [← X_one]
      exact hX.monotone h
    · rw [← Y_zero (D := D) x] at h0
      have := hY.injective h0
      omega
    · rcases h'.eq_or_lt with h' | h'
      · exact Or.inl (by rw [h'])
      · exact Or.inr (hY h')

/-- Of two marks whose abscissae differ by at most `2q`, the higher one has the smaller first
projection. -/
theorem lexA {x x' y y' q : ℤ} (hq : 0 ≤ q) (hx : x - x' ≤ 2 * q) (hy : y' < y) :
    x - (2 * q + 1) * y < x' - (2 * q + 1) * y' := by
  have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ y - y' by omega)
    (show (0 : ℤ) ≤ 2 * q + 1 by omega)
  rw [mul_sub] at this
  omega

/-- Of two marks whose ordinates differ by at most `2p`, the one with the smaller abscissa has the
smaller second projection. -/
theorem lexB {x x' y y' p : ℤ} (hp : 0 ≤ p) (hy : y - y' ≤ 2 * p) (hx : x < x') :
    (2 * p + 1) * x + y < (2 * p + 1) * x' + y' := by
  have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ x' - x by omega)
    (show (0 : ℤ) ≤ 2 * p + 1 by omega)
  rw [mul_sub] at this
  omega

/-- The projections of a mark, with a shift, as elements of the two rows of the grid. -/
theorem index_of_mark {γ : Equiv.Perm (Fin n)} (hc : IsCyc γ) (o y : Fin n) (R : ℤ → ℤ) (m : ℤ)
    (hper : ∀ i, R (i + n) = R i + m) (i : ℤ) (hi : (γ ^ i) o = y) (e : ℤ) (he : e = 0 ∨ e = 1) :
    ∃ j : ℤ, R j = R i + e * m ∧ (γ ^ j) o = y := by
  rcases he with rfl | rfl
  · exact ⟨i, by simp, hi⟩
  · refine ⟨i + n, by rw [hper, one_mul], ?_⟩
    rw [← hi, hc]
    exact ⟨1, by ring⟩

/-- Equal labels in a window shorter than `m` have equal representatives. -/
theorem eq_of_label {γ : Equiv.Perm (Fin n)} (hc : IsCyc γ) (o : Fin n) (R : ℤ → ℤ) (m : ℤ)
    (hper : ∀ i, R (i + n) = R i + m) (hR : StrictMono R) (i j : ℤ)
    (h : (γ ^ i) o = (γ ^ j) o) (h1 : R i < R j + m) (h2 : R j < R i + m) : i = j := by
  obtain ⟨t, ht⟩ := (hc o i j).1 h
  rw [← hper, hR.lt_iff_lt] at h1 h2
  have hn0 : (0 : ℤ) < n := by omega
  have h4 : t < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ t by omega) hn0.le
    omega
  have h5 : -1 < t := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (show t ≤ (-1 : ℤ) by omega) hn0.le
    omega
  have h6 : t = 0 := by omega
  subst h6
  omega

end PathInit
end FrankPermutation
end GraphPuzzles
