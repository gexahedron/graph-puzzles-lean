module

public import GraphPuzzles.FrankPermutation.MatchingStatementsGrid
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The path rule in terms of positions on the rims

Used for the uniform grids, Section 12 of *Graph Puzzles IV.9*. The labels of the sequence are
given by their positions on both rims, counted from one label `o`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Uniform

variable {n : ℕ}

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

/-- The path rule for a sequence of labels given by the positions `P` on the rim of `α` and `Q` on
the rim of `β`. -/
theorem hasMatching_of (hR : RuleStatement) {k : ℕ} {π α β : Equiv.Perm (Fin n)} (hn : 3 ≤ n)
    (hd : Rims π α β) (cα : IsCyc α) (cβ : IsCyc β) (o : Fin n)
    (HP VP : Fin k → Fin k → Bool) (s : Fin k → ℤˣ) (P Q L L' : Fin k → ℕ) (nx nx' : Fin k → Fin k)
    (hPQ : ∀ i, (α ^ P i) o = (β ^ Q i) o) (hPi : Function.Injective P)
    (hH : ∀ i j, HP i j = true → P j = P i + 1) (hV : ∀ i j, VP i j = true → Q j = Q i + 1)
    (hH2 : ∀ x y z, ¬ (HP x y = true ∧ HP y z = true))
    (hV2 : ∀ x y z, ¬ (VP x y = true ∧ VP y z = true))
    (hcard : pairCount Finset.univ HP + pairCount Finset.univ VP + 1 = k)
    (hL : ∀ x, 1 ≤ L x) (hnx : ∀ x, P x + L x = P (nx x) ∨ P x + L x = P (nx x) + n)
    (hbt : ∀ x z, (P z ≤ P x ∨ P x + L x ≤ P z) ∧ P x + L x ≤ P z + n ∧ P z < n)
    (hs : ∀ x, (L x = 1 ∧ HP x (nx x) = true) ∨ (L x % 2 = 0 ∧ s (nx x) = s x) ∨
      (L x % 2 = 1 ∧ s (nx x) = - s x))
    (hL' : ∀ x, 1 ≤ L' x) (hnx' : ∀ x, Q x + L' x = Q (nx' x) ∨ Q x + L' x = Q (nx' x) + n)
    (hbt' : ∀ x z, (Q z ≤ Q x ∨ Q x + L' x ≤ Q z) ∧ Q x + L' x ≤ Q z + n ∧ Q z < n)
    (hs' : ∀ x, (L' x = 1 ∧ VP x (nx' x) = true) ∨ (L' x % 2 = 0 ∧ s (nx' x) = s x) ∨
      (L' x % 2 = 1 ∧ s (nx' x) = - s x)) : HasMatching π := by
  have hinj : Function.Injective fun i ↦ (α ^ P i) o :=
    lb_inj cα o (fun _ ↦ rfl) (fun x ↦ (hbt x x).2.2) hPi
  refine hR (Fin k) n π α β hn hd Finset.univ (fun i ↦ (α ^ P i) o) HP VP s hinj.injOn ?_ ?_
    (fun x _ y _ z _ ↦ hH2 x y z) (fun x _ y _ z _ ↦ hV2 x y z) (by simpa using hcard)
    (arcRule_of cα o P L nx (fun _ ↦ rfl) hinj hL hnx hbt hs)
    (arcRule_of cβ o Q L' nx' hPQ hinj hL' hnx' hbt' hs')
  · intro x _ y _ h
    rw [hH x y h, pow_succ', Equiv.Perm.mul_apply]
  · intro x _ y _ h
    rw [hPQ, hPQ, hV x y h, pow_succ', Equiv.Perm.mul_apply]

end Uniform
end FrankPermutation
end GraphPuzzles
