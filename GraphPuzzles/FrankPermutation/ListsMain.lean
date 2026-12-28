module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The list criterion (Lemma 8.3 of *Graph Puzzles IV.9*)

`arcRule_of_list` treats one rim: the elements of the grid projection are `R i`, and the
representative of a label `z` of the list is `R i` for some index `i` with `γ ^ i o = lb z`. In a
window of length `m` the indices differ by less than `n`, so the list gives the cyclic order of the
labels, and the parity of an arc is the parity of the difference of the indices.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Lists

open PM

variable {n : ℕ}

/-- One rim: a list with the two properties of Lemma 8.3 satisfies the rule for retained arcs. -/
theorem arcRule_of_list {γ : Equiv.Perm (Fin n)} (hn : n % 2 = 1) (hc : IsCyc γ) (o : Fin n)
    (R : ℤ → ℤ) (hR : StrictMono R) (m : ℤ) (hper : ∀ i, R (i + n) = R i + m)
    (X : Finset PM) (hcard : 2 ≤ X.card) (lb : PM → Fin n) (Pr : PM → PM → Bool)
    (r : PM → ℤ) (s ε : PM → ℤˣ)
    (hidx : ∀ z, z ∈ X → ∃ i : ℤ, R i = r z ∧ (γ ^ i) o = lb z ∧ (Even i → s z = ε z) ∧
      (¬ Even i → s z = -ε z))
    (hwin : ∃ c, ∀ z ∈ X, c < r z ∧ r z ≤ c + m)
    (hPr : ∀ x y, Pr x y = true → lb y = γ (lb x))
    (hL : ListOK X r Pr ε) : ArcRule γ X lb Pr s := by
  choose! ρ hρR hρl hρe hρo using hidx
  obtain ⟨c, hc'⟩ := hwin
  have hlt : ∀ x ∈ X, ∀ y ∈ X, (r x < r y ↔ ρ x < ρ y) := fun x hx y hy ↦ by
    rw [← hρR x hx, ← hρR y hy, hR.lt_iff_lt]
  have hle : ∀ x ∈ X, ∀ y ∈ X, (r x ≤ r y ↔ ρ x ≤ ρ y) := fun x hx y hy ↦ by
    rw [← hρR x hx, ← hρR y hy, hR.le_iff_le]
  have hdiff : ∀ x ∈ X, ∀ y ∈ X, ρ y < ρ x + n := fun x hx y hy ↦ by
    rw [← hR.lt_iff_lt, hper, hρR x hx, hρR y hy]
    have := hc' x hx
    have := hc' y hy
    omega
  intro x hx y hy l hl hly hno hsel
  have hhit : ∀ (k : ℕ), ∀ z ∈ X, (n : ℤ) ∣ (ρ x + k) - ρ z → (γ ^ k) (lb x) = lb z := by
    intro k z hz hd
    rw [← hρl x hx, ← hρl z hz, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, hc]
    rwa [add_comm (k : ℤ)]
  have hdvd : (n : ℤ) ∣ (ρ x + l) - ρ y := by
    have h := hly
    rw [← hρl x hx, ← hρl y hy, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, hc] at h
    rwa [add_comm (l : ℤ)] at h
  have hup : ∀ z ∈ X, ρ x < ρ z → (l : ℤ) ≤ ρ z - ρ x := by
    intro z hz hxz
    by_contra hcon
    refine hno (ρ z - ρ x).toNat (by omega) (by omega) z hz (hhit _ z hz ?_)
    have : ρ x + ((ρ z - ρ x).toNat : ℤ) - ρ z = 0 := by omega
    rw [this]
    exact dvd_zero _
  have hdown : ∀ z ∈ X, (l : ℤ) ≤ n + ρ z - ρ x ∨ z = x := by
    intro z hz
    by_cases hzx : z = x
    · exact Or.inr hzx
    refine Or.inl ?_
    by_contra hcon
    have := hdiff z hz x hx
    refine hno (n + ρ z - ρ x).toNat (by omega) (by omega) z hz (hhit _ z hz ?_)
    have : ρ x + ((n + ρ z - ρ x).toNat : ℤ) - ρ z = n := by omega
    rw [this]
  obtain ⟨t, ht⟩ := hdvd
  have hyx := hdiff x hx y hy
  have hxy := hdiff y hy x hx
  by_cases hex : ∃ w ∈ X, ρ x < ρ w
  · obtain ⟨w, hw, hxw⟩ := hex
    have h1 := hup w hw hxw
    have h2 := hdiff y hy w hw
    have h3 := hdiff x hx w hw
    have ht0 : t = 0 := by
      have hn0 : (0 : ℤ) < n := by omega
      have h4 : t < 1 := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ t by omega) hn0.le
        omega
      have h5 : -1 < t := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_left (show t ≤ (-1 : ℤ) by omega) hn0.le
        omega
      omega
    subst ht0
    have hl' : (l : ℤ) = ρ y - ρ x := by omega
    have hpr : Pr x y = false := by
      by_contra hcon
      have hcon : Pr x y = true := by simpa using hcon
      have h6 := hPr x y hcon
      rw [← hρl x hx, ← hρl y hy, ← zpow_one γ, ← Equiv.Perm.mul_apply, zpow_one,
        ← zpow_one_add, hc] at h6
      obtain ⟨u, hu⟩ := h6
      have hn0 : (0 : ℤ) < n := by omega
      have hu0 : u = 0 := by
        have h4 : u < 1 := by
          by_contra hcon
          have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ u by omega) hn0.le
          omega
        have h5 : -1 < u := by
          by_contra hcon
          have := mul_le_mul_of_nonneg_left (show u ≤ (-1 : ℤ) by omega) hn0.le
          omega
        omega
      subst hu0
      exact hsel ⟨by omega, hcon⟩
    have hε := hL.1 x hx y hy ((hlt x hx y hy).2 (by omega)) (fun z hz h ↦ by
      have h7 := (hlt x hx z hz).1 h.1
      have h8 := (hlt z hz y hy).1 h.2
      have := hup z hz h7
      omega) hpr
    by_cases hex : Even (ρ x) <;> by_cases hey : Even (ρ y)
    · have : Even l := by rw [Int.even_iff] at *; rw [Nat.even_iff]; omega
      rw [this.neg_one_pow, hρe x hx hex, hρe y hy hey, hε, one_mul]
    · have : Odd l := by rw [Int.even_iff] at *; rw [Nat.odd_iff]; omega
      rw [this.neg_one_pow, hρe x hx hex, hρo y hy hey, hε, neg_one_mul]
    · have : Odd l := by rw [Int.even_iff] at *; rw [Nat.odd_iff]; omega
      rw [this.neg_one_pow, hρo x hx hex, hρe y hy hey, hε, neg_one_mul, neg_neg]
    · have : Even l := by rw [Int.even_iff] at *; rw [Nat.even_iff]; omega
      rw [this.neg_one_pow, hρo x hx hex, hρo y hy hey, hε, one_mul]
  · have hmax : ∀ z ∈ X, ρ z ≤ ρ x := fun z hz ↦ by
      by_contra hcon
      exact hex ⟨z, hz, by omega⟩
    obtain ⟨w, hw, hwx⟩ : ∃ w ∈ X, w ≠ x := by
      by_contra hcon
      have : X ⊆ {x} := fun z hz ↦ by
        by_contra hz'
        exact hcon ⟨z, hz, by simpa using hz'⟩
      have := Finset.card_le_card this
      rw [Finset.card_singleton] at this
      omega
    have h1 := (hdown w hw).resolve_right hwx
    have h2 := hmax w hw
    have h3 := hmax y hy
    have hn0 : (0 : ℤ) < n := by omega
    have ht1 : t = 1 := by
      have h4 : t < 2 := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ t by omega) hn0.le
        omega
      have h5 : 0 < t := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_left (show t ≤ (0 : ℤ) by omega) hn0.le
        omega
      omega
    subst ht1
    have hε := hL.2 y hy x hx (fun z hz ↦ (hle y hy z hz).2 (by
        rcases hdown z hz with h | h
        · omega
        · rw [h]; omega)) (fun z hz ↦ (hle z hz x hx).2 (hmax z hz))
    by_cases hex : Even (ρ x) <;> by_cases hey : Even (ρ y)
    · have : Odd l := by rw [Int.even_iff] at *; rw [Nat.odd_iff]; omega
      rw [this.neg_one_pow, hρe x hx hex, hρe y hy hey, hε, neg_one_mul, neg_neg]
    · have : Even l := by rw [Int.even_iff] at *; rw [Nat.even_iff]; omega
      rw [this.neg_one_pow, hρe x hx hex, hρo y hy hey, hε, one_mul]
    · have : Even l := by rw [Int.even_iff] at *; rw [Nat.even_iff]; omega
      rw [this.neg_one_pow, hρo x hx hex, hρe y hy hey, hε, one_mul, neg_neg]
    · have : Odd l := by rw [Int.even_iff] at *; rw [Nat.odd_iff]; omega
      rw [this.neg_one_pow, hρo x hx hex, hρo y hy hey, hε, neg_one_mul, neg_neg]

/-- The index of a representative shifted by `e ∈ {-1, 0, 1}` times `m`, with its parity. -/
theorem shifted_index {γ : Equiv.Perm (Fin n)} (hn : n % 2 = 1) (hc : IsCyc γ) (o y : Fin n)
    (R : ℤ → ℤ) (m : ℤ) (hper : ∀ i, R (i + n) = R i + m) (e : PM → ℤ) (δ : PM → ℤˣ) (z : PM)
    (he : e z = -1 ∨ e z = 0 ∨ e z = 1) (i : ℤ) (hi : (γ ^ i) o = y)
    (hpar : Even i ↔ z.isEven = true) :
    ∃ j : ℤ, R j = R i + e z * m ∧ (γ ^ j) o = y ∧
      (Even j → (if z.isEven then 1 else -1) * δ z = eff e δ z) ∧
      (¬ Even j → (if z.isEven then 1 else -1) * δ z = -eff e δ z) := by
  refine ⟨i + e z * n, ?_, ?_, ?_⟩
  · rcases he with h | h | h <;> rw [h]
    · have := hper (i + -1 * n)
      rw [show i + -1 * (n : ℤ) + n = i by ring] at this
      linarith
    · simp
    · rw [one_mul, one_mul, hper]
  · rw [← hi, hc]
    exact ⟨e z, by ring⟩
  · unfold eff
    rw [Int.even_iff] at hpar
    rcases he with h | h | h <;> rw [h] <;> cases hz : z.isEven <;>
      simp only [hz, Int.even_iff, iff_true, reduceCtorEq, iff_false] at hpar ⊢ <;>
      constructor <;> intro h' <;>
      first
      | (exfalso; omega)
      | simp

/-- **Lemma 8.3** (`bm:lem:lists`). -/
theorem listsStatement (hM : MarksStatement) : ListsStatement := by
  intro n D hD x X hOk hcard _ eA eB δ heA heB hwA hwB hLA hLB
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
  constructor
  · refine arcRule_of_list hD.odd hD.valid.cycA x R hR D.m hG.R_period X hcard (D.lb x) HPair
      (D.repA x eA) _ (eff eA δ) (fun z hz ↦ ?_) hwA (fun z z' h ↦ (h2 z z' h).1) hLA
    obtain ⟨i, j, hi, -, hil, -, hip, -⟩ := h1 z (hOk z hz)
    obtain ⟨k, hk, hk'⟩ := shifted_index hD.odd hD.valid.cycA x _ R D.m hG.R_period eA δ z
      (heA z) i hil hip
    refine ⟨k, ?_, hk'⟩
    rw [hk, hi]
    simp [StepData.repA, noShift]
  · refine arcRule_of_list hD.odd hD.valid.cycB x S hS D.m hG.S_period X hcard (D.lb x) VPair
      (D.repB x eB) _ (eff eB δ) (fun z hz ↦ ?_) hwB (fun z z' h ↦ (h3 z z' h).1) hLB
    obtain ⟨i, j, -, hj, -, hjl, -, hjp⟩ := h1 z (hOk z hz)
    obtain ⟨k, hk, hk'⟩ := shifted_index hD.odd hD.valid.cycB x _ S D.m hG.S_period eB δ z
      (heB z) j hjl hjp
    refine ⟨k, ?_, hk'⟩
    rw [hk, hj]
    simp [StepData.repB, noShift]

end Lists
end FrankPermutation
end GraphPuzzles
