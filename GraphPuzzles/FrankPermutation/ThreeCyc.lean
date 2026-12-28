module

public import GraphPuzzles.FrankPermutation.MatchingStatements
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The rims as single cycles

Section 7 of *Graph Puzzles IV.9*: the successor permutations of the rims are single cycles
(`cycStatement`), and a criterion for the condition on the retained arcs of one rim in terms of
the positions of the labels.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Three

open RemovableCircuits BergeFulkersonPermutation BergeFulkersonPermutation.Cover

variable {n : ℕ}

theorem rot_pow (o : Fin n) (k : ℕ) : (finRotate n ^ k) o = sh o k := by
  induction k with
  | zero => rw [sh_zero]; rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_eq_sh, sh_sh]

theorem rot_pow_n (n : ℕ) : finRotate n ^ n = 1 := by
  ext o
  rw [rot_pow]
  simp [sh, Nat.mod_eq_of_lt o.isLt]

theorem isCyc_of {γ : Equiv.Perm (Fin n)} (h : ∀ (o : Fin n) (z : ℤ), (γ ^ z) o = o ↔ (n : ℤ) ∣ z) :
    IsCyc γ := by
  intro o i j
  rw [← h o (i - j)]
  have e : (γ ^ i) o = (γ ^ j) ((γ ^ (i - j)) o) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2
    ring
  rw [e]
  exact (γ ^ j).injective.eq_iff

theorem isCyc_rot (hn : 1 ≤ n) : IsCyc (finRotate n) := by
  refine isCyc_of fun o z ↦ ?_
  have hn' : (0 : ℤ) < n := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, z % n = r := ⟨(z % n).toNat, by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]⟩
  have hlt : r < n := by
    have := Int.emod_lt_of_pos z hn'
    omega
  have e : finRotate n ^ z = finRotate n ^ r := by
    rw [← Int.mul_ediv_add_emod z n, hr, zpow_add, zpow_mul, zpow_natCast, rot_pow_n, one_zpow,
      one_mul, zpow_natCast]
  rw [e, rot_pow, Int.dvd_iff_emod_eq_zero, hr]
  have h0 := sh_inj o hlt (show 0 < n by omega)
  rw [sh_zero] at h0
  rw [h0]
  omega

theorem isCyc_inv {γ : Equiv.Perm (Fin n)} (h : IsCyc γ) : IsCyc γ⁻¹ := by
  intro o i j
  rw [inv_zpow', inv_zpow', h, ← dvd_neg]
  have e : -(-i - -j) = i - j := by ring
  rw [e]

theorem rimB_eq (π : Equiv.Perm (Fin n)) : rimB π = π⁻¹ * finRotate n * π⁻¹⁻¹ := by
  ext x
  simp [rimB]

theorem isCyc_rimB (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : IsCyc (rimB π) := by
  intro o i j
  rw [rimB_eq, conj_zpow, conj_zpow]
  simp only [Equiv.Perm.mul_apply, (π⁻¹).injective.eq_iff]
  exact isCyc_rot hn _ i j

theorem isCyc_directed (hn : 1 ≤ n) {π α β : Equiv.Perm (Fin n)} (h : Directed π α β) :
    IsCyc α ∧ IsCyc β := by
  obtain ⟨rfl | rfl, rfl | rfl⟩ := h
  · exact ⟨isCyc_rot hn, isCyc_rimB hn π⟩
  · exact ⟨isCyc_rot hn, isCyc_inv (isCyc_rimB hn π)⟩
  · exact ⟨isCyc_inv (isCyc_rot hn), isCyc_rimB hn π⟩
  · exact ⟨isCyc_inv (isCyc_rot hn), isCyc_inv (isCyc_rimB hn π)⟩

/-- The successor permutations of the rims are single cycles. -/
theorem cycStatement : CycStatement := by
  rintro n π α β hn (h | h)
  · exact isCyc_directed hn h
  · exact (isCyc_directed hn h).symm

/-! ### Positions on a rim -/

theorem pow_eq_iff {γ : Equiv.Perm (Fin n)} (h : IsCyc γ) (o : Fin n) (i j : ℕ) :
    (γ ^ i) o = (γ ^ j) o ↔ (n : ℤ) ∣ (i : ℤ) - j := by
  rw [← h o i j, zpow_natCast, zpow_natCast]

theorem eq_zero_of_dvd {t : ℤ} (h : (n : ℤ) ∣ t) (h1 : -(n : ℤ) < t) (h2 : t < n) : t = 0 :=
  Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩)

/-- Labels at different positions are different. -/
theorem lb_inj {κ : Type} {γ : Equiv.Perm (Fin n)} (hγ : IsCyc γ) (o : Fin n) {lb : κ → Fin n}
    {P : κ → ℕ} (hlb : ∀ x, lb x = (γ ^ P x) o) (hP : ∀ x, P x < n)
    (hinj : Function.Injective P) : Function.Injective lb := by
  intro x y h
  rw [hlb, hlb, pow_eq_iff hγ] at h
  have h1 := hP x
  have h2 := hP y
  have := eq_zero_of_dvd h (by omega) (by omega)
  exact hinj (by omega)

/-- The condition on the retained arcs of one rim. The label `lb x` has the position `P x < n`,
the next label on the rim is `lb (nx x)`, at distance `L x`. -/
theorem arcRule_of {κ : Type} [Fintype κ] {γ : Equiv.Perm (Fin n)} (hγ : IsCyc γ) (o : Fin n)
    {lb : κ → Fin n} {Pr : κ → κ → Bool} {s : κ → ℤˣ} (P L : κ → ℕ) (nx : κ → κ)
    (hlb : ∀ x, lb x = (γ ^ P x) o) (hinj : Function.Injective lb)
    (hL : ∀ x, 1 ≤ L x) (hnx : ∀ x, P x + L x = P (nx x) ∨ P x + L x = P (nx x) + n)
    (hbt : ∀ x z, (P z ≤ P x ∨ P x + L x ≤ P z) ∧ P x + L x ≤ P z + n ∧ P z < n)
    (hs : ∀ x, (L x = 1 ∧ Pr x (nx x) = true) ∨ (L x % 2 = 0 ∧ s (nx x) = s x) ∨
      (L x % 2 = 1 ∧ s (nx x) = - s x)) :
    ArcRule γ Finset.univ lb Pr s := by
  intro x _ y _ l hl hxy hno hsel
  have key : ∀ (k : ℕ) (z : κ), (γ ^ k) (lb x) = lb z ↔ (n : ℤ) ∣ ((k + P x : ℕ) : ℤ) - P z := by
    intro k z
    rw [hlb x, hlb z, ← Equiv.Perm.mul_apply, ← pow_add, pow_eq_iff hγ]
  have hnext : (γ ^ L x) (lb x) = lb (nx x) := by
    rw [key]
    rcases hnx x with h | h
    · exact ⟨0, by push_cast; omega⟩
    · exact ⟨1, by push_cast; omega⟩
  have h1 : ¬ L x < l := fun h ↦ hno (L x) (hL x) h (nx x) (Finset.mem_univ _) hnext
  have h2 : ¬ l < L x := by
    intro h
    rw [key] at hxy
    obtain ⟨h3, h4, h5⟩ := hbt x y
    obtain ⟨-, -, h6⟩ := hbt x x
    have := eq_zero_of_dvd hxy (by push_cast; omega) (by push_cast; omega)
    push_cast at this
    omega
  obtain rfl : l = L x := by omega
  obtain rfl : y = nx x := hinj (hxy.symm.trans hnext)
  rcases hs x with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact absurd h hsel
  · rw [h', (Nat.even_iff.2 h).neg_one_pow, one_mul]
  · rw [h', (Nat.odd_iff.2 h).neg_one_pow, neg_one_mul]

end Three
end FrankPermutation
end GraphPuzzles
