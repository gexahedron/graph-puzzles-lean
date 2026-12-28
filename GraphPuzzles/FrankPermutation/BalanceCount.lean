module

public import GraphPuzzles.FrankPermutation.MatchingStatementsGrid

@[expose] public section

/-!
# Counting nested windows

The double counts in the proof of Lemma 9.3 of *Graph Puzzles IV.9*, for the periodic words given
by a permutation `σ` of a finite set and two positive functions: the word of `x` consists of
`h x` horizontal slots, `v x` vertical slots, `h (σ x)` horizontal slots, and so on.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Balance

/-- The sum of `f` over the first `j` points of the orbit of `x`. -/
def cum {V : Type*} (σ : Equiv.Perm V) (f : V → ℕ) (x : V) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, f ((σ ^ i) x)

/-- The number of the block that contains the slot with number `t`. -/
def idx (g : ℕ → ℕ) (t : ℕ) : ℕ := ((Finset.range (t + 1)).filter fun j ↦ g (j + 1) ≤ t).card

theorem lt_idx {g : ℕ → ℕ} (hg : Monotone g) (hj : ∀ j, j ≤ g j) (t k : ℕ) :
    k < idx g t ↔ g (k + 1) ≤ t := by
  constructor
  · intro h
    by_contra hk
    have hs : ((Finset.range (t + 1)).filter fun j ↦ g (j + 1) ≤ t) ⊆ Finset.range k := by
      intro j hjs
      rw [Finset.mem_filter] at hjs
      rw [Finset.mem_range]
      by_contra hc
      have := hg (show k + 1 ≤ j + 1 by omega)
      omega
    have := Finset.card_le_card hs
    rw [Finset.card_range] at this
    unfold idx at h
    omega
  · intro h
    have hs : Finset.range (k + 1) ⊆ ((Finset.range (t + 1)).filter fun j ↦ g (j + 1) ≤ t) := by
      intro j hjs
      rw [Finset.mem_range] at hjs
      rw [Finset.mem_filter, Finset.mem_range]
      have h1 := hg (show j + 1 ≤ k + 1 by omega)
      have h2 := hj (j + 1)
      omega
    have := Finset.card_le_card hs
    rw [Finset.card_range] at this
    unfold idx
    omega

/-- The number of slots of one block whose position is less than `q - w`. -/
theorem count_block (q w K h : ℕ) :
    (∑ i ∈ Finset.range h, if K + i + w < q then 1 else 0) + min (q - w) K =
      min (q - w) (K + h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ]
    split_ifs <;> omega

/-- The same count with the slots of the block numbered backwards. -/
theorem count_block_rev (q w K h : ℕ) :
    (∑ i ∈ Finset.range h, if K + h + w ≤ q + i then 1 else 0) + min (q - w) K =
      min (q - w) (K + h) := by
  rw [← count_block q w K h, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  congr 1
  apply propext
  omega

theorem telescope {f M : ℕ → ℕ} (h0 : M 0 = 0) (h : ∀ j, f j + M j = M (j + 1)) (N : ℕ) :
    ∑ j ∈ Finset.range N, f j = M N := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← h N, Nat.add_comm]

section cumulative

variable {V : Type*} (σ : Equiv.Perm V) (f : V → ℕ)

theorem cum_zero (x : V) : cum σ f x 0 = 0 := by simp [cum]

theorem cum_succ (x : V) (j : ℕ) : cum σ f x (j + 1) = cum σ f x j + f ((σ ^ j) x) := by
  simp [cum, Finset.sum_range_succ]

theorem cum_add (x : V) (j k : ℕ) :
    cum σ f x (j + k) = cum σ f x j + cum σ f ((σ ^ j) x) k := by
  simp only [cum, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm i j]

theorem cum_mono (x : V) : Monotone (cum σ f x) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [cum_succ]
  omega

theorem le_cum (hf : ∀ x, 1 ≤ f x) (x : V) (j : ℕ) : j ≤ cum σ f x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [cum_succ]
    have := hf ((σ ^ j) x)
    omega

theorem apply_inv (y : V) : σ (σ⁻¹ y) = y := σ.apply_symm_apply y

/-- The first `j + 1` blocks from `σ^{-j} y` are the last `j + 1` blocks up to `y`. -/
theorem cum_back (y : V) (j : ℕ) :
    cum σ f ((σ⁻¹ ^ j) y) (j + 1) = cum σ⁻¹ f y (j + 1) := by
  induction j with
  | zero => rw [cum_succ, cum_succ, cum_zero, cum_zero, pow_zero, pow_zero, Equiv.Perm.one_apply]
  | succ j ih =>
    have h1 : σ ((σ⁻¹ ^ (j + 1)) y) = (σ⁻¹ ^ j) y := by
      rw [pow_succ', Equiv.Perm.mul_apply, apply_inv]
    rw [show j + 1 + 1 = 1 + (j + 1) by omega, cum_add, pow_one, h1, ih,
      show 1 + (j + 1) = j + 1 + 1 by omega, cum_succ σ⁻¹ f y (j + 1)]
    simp [cum, Nat.add_comm]

end cumulative

section counting

variable {V : Type*} [Fintype V] (σ : Equiv.Perm V) (h v : V → ℕ) (p q : ℕ)

/-- The number of vertical slots of the horizontal window of the slot `(x, i)`. -/
def rise (x : V) (i : ℕ) : ℕ := cum σ v x (idx (cum σ h x) (q + i))

/-- The number of horizontal slots of the vertical window of the slot `(y, i)`. -/
def width (y : V) (i : ℕ) : ℕ := cum σ h (σ y) (idx (cum σ v y) (p + i))

variable {h v q}

omit [Fintype V] in
/-- For a fixed vertical slot `y` and a number `w`: the horizontal windows that start before it
and leave at least `w` horizontal slots after it. -/
theorem count_left (hh : ∀ x, 1 ≤ h x) (y : V) (w N : ℕ) (hN : q ≤ N) :
    ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (h ((σ⁻¹ ^ j) y)),
      (if cum σ h ((σ⁻¹ ^ j) y) (j + 1) + w ≤ q + i then 1 else 0) = q - w := by
  rw [telescope (M := fun j ↦ min (q - w) (cum σ⁻¹ h y j)) (by simp [cum_zero])]
  · have := le_cum σ⁻¹ h hh y N
    omega
  · intro j
    simp only [cum_back, cum_succ σ⁻¹ h y j]
    exact count_block_rev _ _ _ _

/-- Exchange of the two orders of summation: over the starts of the horizontal windows and over
the vertical blocks. -/
theorem exchange (F : V → ℕ → V → ℕ → ℕ) (N : ℕ) :
    ∑ x, ∑ i ∈ Finset.range (h x), ∑ j ∈ Finset.range N, F x i ((σ ^ j) x) j =
      ∑ y, ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (h ((σ⁻¹ ^ j) y)),
        F ((σ⁻¹ ^ j) y) i y j := by
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp (σ⁻¹ ^ j)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have : (σ ^ j) ((σ⁻¹ ^ j) y) = y := by
    rw [inv_pow, apply_inv]
  rw [this]

omit [Fintype V] in
theorem idx_le (hh : ∀ x, 1 ≤ h x) (x : V) (t : ℕ) : idx (cum σ h x) t ≤ t := by
  by_contra hc
  have h1 := (lt_idx (cum_mono σ h x) (le_cum σ h hh x) t t).1 (by omega)
  have h2 := le_cum σ h hh x (t + 1)
  omega

omit [Fintype V] in
/-- A cumulative sum up to `J` as a sum over a longer range. -/
theorem cum_eq_sum (x : V) (J N : ℕ) (hJ : J ≤ N) :
    cum σ v x J = ∑ j ∈ Finset.range N, if j < J then v ((σ ^ j) x) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The average (`bm:eq:average`): every vertical slot lies in exactly `q` horizontal windows. -/
theorem sum_rise (hh : ∀ x, 1 ≤ h x) (hq : ∀ x, h x ≤ q) :
    ∑ x, ∑ i ∈ Finset.range (h x), rise σ h v q x i = q * ∑ y, v y := by
  have h1 : ∀ x, ∀ i ∈ Finset.range (h x), rise σ h v q x i =
      ∑ j ∈ Finset.range (2 * q), v ((σ ^ j) x) *
        (if cum σ h x (j + 1) + 0 ≤ q + i then 1 else 0) := by
    intro x i hi
    rw [Finset.mem_range] at hi
    have hx := hq x
    have hJ := idx_le σ hh x (q + i)
    rw [rise, cum_eq_sum σ x _ (2 * q) (by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [lt_idx (cum_mono σ h x) (le_cum σ h hh x), Nat.add_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl (h1 x),
    exchange σ (h := h) (fun x i y j ↦ v y * (if cum σ h x (j + 1) + 0 ≤ q + i then 1 else 0)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [← Finset.mul_sum]
  rw [count_left σ hh y 0 (2 * q) (by omega), Nat.sub_zero, Nat.mul_comm]

omit [Fintype V] in
/-- The vertical window of the slot `i'` in the block `j` lies in the horizontal window of
`(x, i)` if and only if its last slot comes before the end of the latter. -/
theorem nested_iff (hh : ∀ x, 1 ≤ h x) (hv : ∀ x, 1 ≤ v x) (x : V) (i j i' : ℕ) :
    cum σ h x (j + 1) + width σ h v p ((σ ^ j) x) i' ≤ q + i ↔
      cum σ v x j + i' + p < rise σ h v q x i := by
  have e1 : σ ((σ ^ j) x) = (σ ^ (j + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
  rw [width, e1, ← cum_add, rise]
  set k := idx (cum σ v ((σ ^ j) x)) (p + i') with hk
  set J := idx (cum σ h x) (q + i) with hJ
  rw [show j + 1 + k = j + k + 1 by omega,
    ← lt_idx (cum_mono σ h x) (le_cum σ h hh x), ← hJ]
  have key := lt_idx (cum_mono σ v ((σ ^ j) x)) (le_cum σ v hv ((σ ^ j) x)) (p + i')
  rw [← hk] at key
  rcases Nat.lt_or_ge j J with hjJ | hjJ
  · obtain ⟨d, hd⟩ : ∃ d, J = j + (d + 1) := ⟨J - j - 1, by omega⟩
    rw [hd, cum_add]
    have := key d
    omega
  · have := cum_mono σ v x hjJ
    omega

/-- (`bm:eq:nested`): the pairs of a horizontal window and a vertical window contained in it. -/
theorem sum_nested (hh : ∀ x, 1 ≤ h x) (hv : ∀ x, 1 ≤ v x) (hq : ∀ x, h x ≤ q) :
    ∑ x, ∑ i ∈ Finset.range (h x), (rise σ h v q x i - p) =
      ∑ y, ∑ i' ∈ Finset.range (v y), (q - width σ h v p y i') := by
  have h1 : ∀ x, ∀ i ∈ Finset.range (h x), rise σ h v q x i - p =
      ∑ j ∈ Finset.range (2 * q), ∑ i' ∈ Finset.range (v ((σ ^ j) x)),
        (if cum σ h x (j + 1) + width σ h v p ((σ ^ j) x) i' ≤ q + i then 1 else 0) := by
    intro x i hi
    rw [Finset.mem_range] at hi
    have hx := hq x
    have hJ := idx_le σ hh x (q + i)
    simp only [nested_iff σ p hh hv]
    rw [telescope (M := fun j ↦ min (rise σ h v q x i - p) (cum σ v x j)) (by simp [cum_zero])]
    · have : rise σ h v q x i ≤ cum σ v x (2 * q) := cum_mono σ v x (by omega)
      omega
    · intro j
      simp only [cum_succ σ v x j]
      exact count_block _ _ _ _
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl (h1 x),
    exchange σ (h := h) (fun x i y j ↦ ∑ i' ∈ Finset.range (v y),
      (if cum σ h x (j + 1) + width σ h v p y i' ≤ q + i then 1 else 0))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ ↦ count_left σ hh y _ (2 * q) (by omega)

/-- The balance for the words of `σ`. -/
theorem sum_balance (hh : ∀ x, 1 ≤ h x) (hv : ∀ x, 1 ≤ v x) (hq : ∀ x, h x ≤ q) (m : ℕ)
    (mh : ∑ x, h x = m) (mv : ∑ x, v x = m) :
    ((∑ x, ∑ i ∈ Finset.range (h x), (p - rise σ h v q x i) : ℕ) : ℤ) -
      (∑ y, ∑ i' ∈ Finset.range (v y), (q - width σ h v p y i') : ℕ) = ((p : ℤ) - q) * m := by
  have e : (∑ x, ∑ i ∈ Finset.range (h x), (p - rise σ h v q x i)) +
      ∑ x, ∑ i ∈ Finset.range (h x), rise σ h v q x i =
      p * m + ∑ x, ∑ i ∈ Finset.range (h x), (rise σ h v q x i - p) := by
    have : p * m = ∑ x, ∑ i ∈ Finset.range (h x), p := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [← Finset.sum_mul, mh, Nat.mul_comm]
    rw [this]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    omega
  rw [sum_rise σ hh hq, mv, sum_nested σ p hh hv hq] at e
  zify at e
  push_cast
  linarith

end counting

end Balance
end FrankPermutation
end GraphPuzzles
