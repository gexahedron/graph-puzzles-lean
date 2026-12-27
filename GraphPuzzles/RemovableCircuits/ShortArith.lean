module

public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.Core.Tactics
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# The autocorrelation of the sign pattern

`corr n d` is the manuscript's `R(d) = ∑ z, χ(z) χ(z + d)` over the residues modulo `n`.  For
`n ≡ 1 (mod 4)` we compute `R(d) = n - d - 2` for `0 < d < n` divisible by four, and
`R(2) = 4 - n`.  The sign identity at all spokes preserves `R`, which forces `n = 5`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Short

/-- The autocorrelation of the sign pattern modulo `n`. -/
def corr (n d : ℕ) : ℤ := ∑ z ∈ Finset.range n, chi z * chi ((z + d) % n)

theorem chi_zero : chi 0 = 0 := by simp [chi]

theorem chi_pos {r : ℕ} (h : r ≠ 0) (h' : r % 4 < 2) : chi r = 1 := by simp [chi, h, h']

theorem chi_neg {r : ℕ} (h' : ¬ r % 4 < 2) : chi r = -1 := by
  have h : r ≠ 0 := by rintro rfl; simp at h'
  simp [chi, h, h']

theorem chi_add_four {r d : ℕ} (hr : r ≠ 0) (hd : d % 4 = 0) : chi r * chi (r + d) = 1 := by
  by_cases h : r % 4 < 2
  · rw [chi_pos hr h, chi_pos (by omega) (by omega)]; rfl
  · rw [chi_neg h, chi_neg (by omega)]; rfl

theorem chi_add_two {r : ℕ} (hr : r ≠ 0) : chi r * chi (r + 2) = -1 := by
  by_cases h : r % 4 < 2
  · rw [chi_pos hr h, chi_neg (by omega)]; rfl
  · rw [chi_neg h, chi_pos (by omega) (by omega)]; rfl

/-- The products without wrap, for a difference divisible by four. -/
theorem sum_nowrap {d : ℕ} (hd : d % 4 = 0) (q : ℕ) :
    ∑ z ∈ Finset.range (q + 1), chi z * chi (z + d) = q := by
  induction q with
  | zero => simp [chi_zero]
  | succ q ih => rw [Finset.sum_range_succ, ih, chi_add_four (by omega) hd]; push_cast; ring

/-- The products without wrap, for the difference two. -/
theorem sum_nowrap_two (q : ℕ) :
    ∑ z ∈ Finset.range (q + 1), chi z * chi (z + 2) = -q := by
  induction q with
  | zero => simp [chi_zero]
  | succ q ih => rw [Finset.sum_range_succ, ih, chi_add_two (by omega)]; push_cast; ring

/-- The products with wrap alternate, starting with `-1`. -/
theorem sum_wrap {e : ℕ} (he : e % 4 = 1) (k : ℕ) :
    ∑ w ∈ Finset.range (2 * k + 2), chi (e + w) * chi w = -1 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, chi_zero,
      chi_neg (r := e + (2 * 0 + 1)) (by omega), chi_pos (r := 2 * 0 + 1) (by omega) (by omega)]
    norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    by_cases h : k % 2 = 0
    · rw [chi_neg (r := e + (2 * k + 2)) (by omega), chi_neg (r := 2 * k + 2) (by omega),
        chi_pos (r := e + (2 * k + 2 + 1)) (by omega) (by omega),
        chi_neg (r := 2 * k + 2 + 1) (by omega)]
      norm_num
    · rw [chi_pos (r := e + (2 * k + 2)) (by omega) (by omega),
        chi_pos (r := 2 * k + 2) (by omega) (by omega),
        chi_neg (r := e + (2 * k + 2 + 1)) (by omega),
        chi_pos (r := 2 * k + 2 + 1) (by omega) (by omega)]
      norm_num

/-- Separate the products without wrap from those with wrap. -/
theorem corr_split (e d : ℕ) :
    corr (e + d) d = ∑ z ∈ Finset.range e, chi z * chi (z + d) +
      ∑ w ∈ Finset.range d, chi (e + w) * chi w := by
  unfold corr
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.mem_range] at hz
    rw [Nat.mod_eq_of_lt (by omega)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_range] at hw
    rw [show e + w + d = w + (e + d) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `R(d) = n - d - 2` for `0 < d < n` divisible by four. -/
theorem corr_four {n d : ℕ} (hn : n % 4 = 1) (hd : d % 4 = 0) (h0 : 0 < d) (hdn : d < n) :
    corr n d = n - d - 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 + d := ⟨n - d - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, d = 2 * k + 2 := ⟨d / 2 - 1, by omega⟩
  have hw := sum_wrap (e := q + 1) (by omega) k
  rw [← hk] at hw
  rw [corr_split, sum_nowrap hd, hw]
  push_cast; ring

/-- `R(2) = 4 - n`. -/
theorem corr_two {n : ℕ} (hn : n % 4 = 1) (h5 : 5 ≤ n) : corr n 2 = 4 - n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 + 2 := ⟨n - 3, by omega⟩
  rw [corr_split, sum_nowrap_two, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, chi_zero, chi_pos (r := q + 1 + 1) (by omega) (by omega),
    chi_pos (r := 1) (by omega) (by omega)]
  push_cast; ring

theorem offset_lt {n : ℕ} (r i : Fin n) : offset r i < n :=
  Nat.mod_lt _ (by have := r.isLt; omega)

/-- The offset without the remainder. -/
theorem offset_cases {n : ℕ} (r i : Fin n) :
    (r.val ≤ i.val ∧ offset r i = i.val - r.val) ∨
      (i.val < r.val ∧ offset r i = i.val + n - r.val) := by
  have hr := r.isLt
  have hi := i.isLt
  unfold offset
  by_cases h : r.val ≤ i.val
  · left
    refine ⟨h, ?_⟩
    rw [show i.val + (n - r.val) = i.val - r.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The product of two rows of the sign matrix. -/
def rows {n : ℕ} (s s' : Fin n) : ℤ := ∑ j : Fin n, chi (offset s j) * chi (offset s' j)

theorem rows_comm {n : ℕ} (s s' : Fin n) : rows s s' = rows s' s :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem offset_shift {n : ℕ} (s s' j : Fin n) :
    offset s' j = (offset s j + offset s' s) % n := by
  have h1 := offset_cases s j
  have h2 := offset_cases s' s
  have h3 := offset_cases s' j
  have hj := j.isLt
  have hs := s.isLt
  have hs' := s'.isLt
  have h4 := offset_lt s' j
  by_cases h : offset s j + offset s' s < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem rows_eq_corr {n : ℕ} (s s' : Fin n) : rows s s' = corr n (offset s' s) := by
  unfold rows corr
  refine Finset.sum_bij (fun j _ ↦ offset s j) (fun j _ ↦ Finset.mem_range.2 (offset_lt s j))
    ?_ ?_ ?_
  · intro a _ b _ h
    have h1 := offset_cases s a
    have h2 := offset_cases s b
    have ha := a.isLt
    have hb := b.isLt
    have h : offset s a = offset s b := h
    exact Fin.ext (by omega)
  · intro z hz
    rw [Finset.mem_range] at hz
    have hs := s.isLt
    by_cases h : s.val + z < n
    · refine ⟨⟨s.val + z, h⟩, Finset.mem_univ _, ?_⟩
      have := offset_cases s ⟨s.val + z, h⟩
      dsimp only at this ⊢
      omega
    · refine ⟨⟨s.val + z - n, by omega⟩, Finset.mem_univ _, ?_⟩
      have := offset_cases s ⟨s.val + z - n, by omega⟩
      dsimp only at this ⊢
      omega
  · intro j _
    rw [offset_shift s s' j]

/-- `R(d) ≥ -1` whenever `χ(d) = 1`, by the symmetry `R(-d) = R(d)`. -/
theorem neg_one_le_rows {n : ℕ} (hn : n % 4 = 1) (s s' : Fin n)
    (h : chi (offset s' s) = 1) : -1 ≤ rows s s' := by
  have h0 : offset s' s ≠ 0 := by intro h0; rw [h0, chi_zero] at h; norm_num at h
  have h2 : offset s' s % 4 < 2 := by
    by_contra h2
    rw [chi_neg h2] at h
    norm_num at h
  have hlt := offset_lt s' s
  have hlt' := offset_lt s s'
  by_cases h4 : offset s' s % 4 = 0
  · rw [rows_eq_corr, corr_four hn h4 (by omega) hlt]
    omega
  · have hsym : offset s s' + offset s' s = n := by
      have h1 := offset_cases s s'
      have h3 := offset_cases s' s
      omega
    rw [rows_comm, rows_eq_corr, corr_four hn (by omega) (by omega) hlt']
    omega

/-- The sign identity preserves the product of two rows. -/
theorem rows_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    (h : ∀ s j : Fin n, chi (offset (π s) (π j)) = -chi (offset s j)) (s s' : Fin n) :
    rows (π s) (π s') = rows s s' := by
  unfold rows
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h, h]; ring

theorem arith_aux (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 4 = 1) (h5 : 5 ≤ n)
    (h : ∀ s j : Fin n, chi (offset (π s) (π j)) = -chi (offset s j)) : n = 5 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  have hab : offset a b = 2 := by
    have := offset_cases a b
    dsimp only [a, b] at this ⊢
    omega
  have h1 : chi (offset (π a) (π b)) = 1 := by
    rw [h, hab, chi_neg (by omega)]; rfl
  have h2 := neg_one_le_rows hn (π b) (π a) h1
  rw [rows_perm π h, rows_eq_corr, hab, corr_two hn h5] at h2
  omega

end Short
end RemovableCircuits
end GraphPuzzles
