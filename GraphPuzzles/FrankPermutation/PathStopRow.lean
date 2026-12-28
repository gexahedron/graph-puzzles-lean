module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.Core.Tactics
public import Mathlib.Order.Monotone.Basic

@[expose] public section

/-!
# Lane `pathstop`: the two projections as rows of labelled integers

`Row` records what is used of one projection of the grid: an increasing enumeration `F` of the
values, whose consecutive differences are the lengths of the edges of the rim, and which takes the
value `r₀ z` at an index with the label `lb z` and the parity of the mark `z`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace PathStop

open PM

variable {n : ℕ}

/-- One projection of the grid, with the values `r₀` of the marks of the path. -/
structure Row (γ : Equiv.Perm (Fin n)) (len : Fin n → ℕ) (x : Fin n) (m : ℤ) (F : ℤ → ℤ)
    (r₀ : PM → ℤ) (lb : PM → Fin n) : Prop where
  succ : ∀ i, F (i + 1) = F i + len ((γ ^ i) x)
  period : ∀ i, F (i + n) = F i + m
  cyc : IsCyc γ
  pos : ∀ y, 1 ≤ len y
  mark : ∀ z : PM, z.Ok → ∃ i, F i = r₀ z ∧ (γ ^ i) x = lb z ∧ (Even i ↔ z.isEven = true)

namespace Row

variable {γ : Equiv.Perm (Fin n)} {len : Fin n → ℕ} {x : Fin n} {m : ℤ} {F : ℤ → ℤ}
  {r₀ : PM → ℤ} {lb : PM → Fin n}

theorem mono (h : Row γ len x m F r₀ lb) : StrictMono F := by
  refine strictMono_int_of_lt_succ fun i ↦ ?_
  have := h.succ i
  have := h.pos ((γ ^ i) x)
  omega

theorem shift (h : Row γ len x m F r₀ lb) (i e : ℤ) : F (i + n * e) = F i + e * m := by
  induction e using Int.induction_on with
  | zero => simp
  | succ e ih =>
    have := h.period (i + n * e)
    rw [show i + (n : ℤ) * ((e : ℤ) + 1) = i + n * e + n by ring, this, ih]; ring
  | pred e ih =>
    have := h.period (i + n * (-(e : ℤ) - 1))
    rw [show i + (n : ℤ) * (-(e : ℤ) - 1) + n = i + n * (-(e : ℤ)) by ring, ih] at this
    linarith

/-- Values that differ by a multiple of `m` have the same label. -/
theorem lb_eq (h : Row γ len x m F r₀ lb) {z z' : PM} (hz : z.Ok) (hz' : z'.Ok) {t : ℤ}
    (e : r₀ z = r₀ z' + t * m) : lb z = lb z' := by
  obtain ⟨i, hi, hl, -⟩ := h.mark z hz
  obtain ⟨j, hj, hl', -⟩ := h.mark z' hz'
  have : i = j + n * t := h.mono.injective (by rw [h.shift, hi, hj, e])
  rw [← hl, ← hl', h.cyc]
  exact ⟨t, by rw [this]; ring⟩

/-- A shift by `t m` changes the sign by the factor `(-1)^t`. -/
theorem parity (h : Row γ len x m F r₀ lb) (hn : n % 2 = 1) {z z' : PM} (hz : z.Ok)
    (hz' : z'.Ok) {t : ℤ} (e : r₀ z = r₀ z' + t * m) :
    Even t ↔ (z.isEven = true ↔ z'.isEven = true) := by
  obtain ⟨i, hi, -, hp⟩ := h.mark z hz
  obtain ⟨j, hj, -, hp'⟩ := h.mark z' hz'
  have : i = j + n * t := h.mono.injective (by rw [h.shift, hi, hj, e])
  have ho : ¬ Even (n : ℤ) := by rw [Int.even_iff]; omega
  rw [← hp, ← hp', this, Int.even_add, Int.even_mul]
  tauto

/-- Equal labels have values that differ by a multiple of `m`. -/
theorem of_lb_eq (h : Row γ len x m F r₀ lb) {z z' : PM} (hz : z.Ok) (hz' : z'.Ok)
    (e : lb z = lb z') : ∃ t : ℤ, r₀ z = r₀ z' + t * m := by
  obtain ⟨i, hi, hl, -⟩ := h.mark z hz
  obtain ⟨j, hj, hl', -⟩ := h.mark z' hz'
  rw [← hl, ← hl', h.cyc] at e
  obtain ⟨t, ht⟩ := e
  exact ⟨t, by rw [← hi, ← hj, ← h.shift]; congr 1; linarith⟩

/-- Equal labels have equal representatives in a half-open interval of length `m`. -/
theorem rep_eq (h : Row γ len x m F r₀ lb) {z z' : PM} (hz : z.Ok) (hz' : z'.Ok)
    (e : lb z = lb z') {a b c : ℤ} (h1 : c < r₀ z + a * m) (h2 : r₀ z + a * m ≤ c + m)
    (h3 : c < r₀ z' + b * m) (h4 : r₀ z' + b * m ≤ c + m) : r₀ z + a * m = r₀ z' + b * m := by
  obtain ⟨t, ht⟩ := h.of_lb_eq hz hz' e
  have hm : 0 < m := by linarith
  have hs : r₀ z + a * m = r₀ z' + b * m + (t + a - b) * m := by rw [ht]; ring
  have h5 : t + a - b < 1 := by
    by_contra hc
    have : 1 * m ≤ (t + a - b) * m := mul_le_mul_of_nonneg_right (by omega) hm.le
    linarith
  have h6 : -1 < t + a - b := by
    by_contra hc
    have : (t + a - b) * m ≤ (-1) * m := mul_le_mul_of_nonneg_right (by omega) hm.le
    linarith
  rw [hs, show t + a - b = 0 by omega]; ring

/-- Distinct labels have distinct representatives. -/
theorem injOn (h : Row γ len x m F r₀ lb) {X : Finset PM} (hX : ∀ z ∈ X, z.Ok)
    (hi : Set.InjOn lb X) (e : PM → ℤ) : Set.InjOn (fun z ↦ r₀ z + e z * m) X := by
  intro z hz z' hz' hh
  refine hi hz hz' (h.lb_eq (hX z hz) (hX z' hz') (t := e z' - e z) ?_)
  have : r₀ z + e z * m = r₀ z' + e z' * m := hh
  linarith [sub_mul (e z') (e z) m]

/-- No value lies between the two values of an edge. -/
theorem not_between (h : Row γ len x m F r₀ lb) {z z' w : PM} (hz : z.Ok) (hw : w.Ok)
    (e : r₀ z' = r₀ z + len (lb z)) (c d : ℤ) :
    ¬ (r₀ z + c * m < r₀ w + d * m ∧ r₀ w + d * m < r₀ z' + c * m) := by
  obtain ⟨i, hi, hl, -⟩ := h.mark z hz
  obtain ⟨j, hj, -, -⟩ := h.mark w hw
  have hs : F (i + 1) = r₀ z' := by rw [h.succ, hl, hi, e]
  rw [← hi, ← hj, ← hs, ← h.shift, ← h.shift, ← h.shift, h.mono.lt_iff_lt, h.mono.lt_iff_lt]
  rintro ⟨h1, h2⟩
  rw [show i + 1 + (n : ℤ) * c = i + n * c + 1 by ring] at h2
  omega

end Row

/-! ### The marks of the paths -/

theorem mem_full {a N : ℕ} {z : PM} : z ∈ full a N ↔
    (∃ j ≤ a, z = U j) ∨ (∃ j, 1 ≤ j ∧ j ≤ a ∧ z = P j) ∨ (∃ i, 1 ≤ i ∧ i ≤ N ∧ z = V i) ∨
      ∃ i, 1 ≤ i ∧ i ≤ N ∧ z = W i := by
  simp only [full, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc,
    Nat.lt_succ_iff, or_assoc, and_assoc, eq_comm]

theorem mem_trim {a N : ℕ} {z : PM} : z ∈ trim a N ↔ z ≠ W N ∧ z ∈ full a N := by
  simp [trim]

theorem mem_trim' {a k : ℕ} (hk : 1 ≤ k) {z : PM} :
    z ∈ trim a k ↔ z ∈ full a (k - 1) ∨ z = V k := by
  rw [mem_trim, mem_full, mem_full]
  constructor
  · rintro ⟨h, h1 | h1 | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩⟩
    · exact .inl (.inl h1)
    · exact .inl (.inr (.inl h1))
    · rcases Nat.lt_or_ge i k with h3 | h3
      · exact .inl (.inr (.inr (.inl ⟨i, h1, by omega, rfl⟩)))
      · exact .inr (by rw [show i = k by omega])
    · have : i ≠ k := fun h3 ↦ h (by rw [h3])
      exact .inl (.inr (.inr (.inr ⟨i, h1, by omega, rfl⟩)))
  · rintro ((⟨j, h1, rfl⟩ | ⟨j, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩) | rfl)
    · exact ⟨by simp, .inl ⟨j, h1, rfl⟩⟩
    · exact ⟨by simp, .inr (.inl ⟨j, h1, h2, rfl⟩)⟩
    · exact ⟨by simp, .inr (.inr (.inl ⟨i, h1, by omega, rfl⟩))⟩
    · exact ⟨by simp; omega, .inr (.inr (.inr ⟨i, h1, by omega, rfl⟩))⟩
    · exact ⟨by simp, .inr (.inr (.inl ⟨k, hk, le_rfl, rfl⟩))⟩

theorem mem_full' {a k : ℕ} (hk : 1 ≤ k) {z : PM} :
    z ∈ full a k ↔ z ∈ trim a k ∨ z = W k := by
  rw [mem_trim]
  constructor
  · intro h
    by_cases h1 : z = W k
    · exact .inr h1
    · exact .inl ⟨h1, h⟩
  · rintro (h | rfl)
    · exact h.2
    · exact mem_full.2 (.inr (.inr (.inr ⟨k, hk, le_rfl, rfl⟩)))

theorem ok_full {a N : ℕ} {z : PM} (h : z ∈ full a N) : z.Ok := by
  rcases mem_full.1 h with ⟨j, _, rfl⟩ | ⟨j, h1, _, rfl⟩ | ⟨i, h1, _, rfl⟩ | ⟨i, h1, _, rfl⟩
  · trivial
  all_goals exact h1

theorem ok_trim {a N : ℕ} {z : PM} (h : z ∈ trim a N) : z.Ok := ok_full (mem_trim.1 h).2

end PathStop
end FrankPermutation
end GraphPuzzles
