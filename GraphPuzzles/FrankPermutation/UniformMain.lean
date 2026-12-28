module

public import GraphPuzzles.FrankPermutation.UniformRule
public import GraphPuzzles.RemovableCircuits.BridgePentagon

@[expose] public section

/-!
# Uniform grids

Lemma 12.1 of *Graph Puzzles IV.9*. In a uniform grid `n = 2q² + 2q + 1` and `β = α ^ (-H)` with
`H = 2q + 1`. For `q = 1` the graph is the Petersen graph, for `q = 2` a sequence of seven labels
and for `q ≥ 3` a sequence of nine labels satisfies the path rule.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Uniform

open RemovableCircuits

variable {n : ℕ}

/-! ### The two rims of a uniform grid -/

/-- A sequence of integers with `R 0 = 0` and all steps equal to one is the identity. -/
theorem eq_self {R : ℤ → ℤ} (h0 : R 0 = 0) (h : ∀ i, R (i + 1) = R i + 1) (i : ℤ) : R i = i := by
  induction i using Int.induction_on with
  | zero => exact h0
  | succ i ih => rw [h, ih]
  | pred i ih =>
    have := h (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    omega

/-- The number of labels, and a step north as a power of a step east. -/
theorem uniform_data {D : StepData n} (hn : 3 ≤ n) (hD : D.IsGrid) (hU : D.Uniform) :
    n = 2 * D.q * D.q + 2 * D.q + 1 ∧
      ∀ o, D.β o = (D.α ^ (-(2 * (D.q : ℤ) + 1))) o := by
  obtain ⟨hpq, hlen⟩ := hU
  have hR1 : ∀ {o R S}, D.GridAt o R S → ∀ i, R i = i := fun h ↦
    eq_self h.R_zero fun i ↦ by rw [h.R_succ, (hlen _).1, Nat.cast_one]
  have hS1 : ∀ {o R S}, D.GridAt o R S → ∀ i, S i = i := fun h ↦
    eq_self h.S_zero fun i ↦ by rw [h.S_succ, (hlen _).2, Nat.cast_one]
  constructor
  · obtain ⟨R, S, h⟩ := hD.exists_at ⟨0, by omega⟩
    have h1 := h.R_period 0
    rw [hR1 h, hR1 h] at h1
    have h2 : n = D.m := by omega
    refine h2.trans ?_
    rw [StepData.m, hpq]
    ring
  · intro o
    obtain ⟨R, S, h⟩ := hD.exists_at o
    have h1 := (h.same 0 1 (-(2 * (D.q : ℤ) + 1)) 1 (by rw [hR1 h, StepData.HH]; ring)
      (by rw [hS1 h]; ring)).1
    rw [h1, zpow_one]

/-- The position `a` on the first rim and the position `b` on the second rim belong to the same
label if `a + H b` is divisible by `n`. -/
theorem same_label {α β : Equiv.Perm (Fin n)} {H : ℕ} (cα : IsCyc α)
    (hβ : ∀ o, β o = (α ^ (-(H : ℤ))) o) (o : Fin n) {a b : ℕ} (c : ℕ) (h : a + H * b = c * n) :
    (α ^ a) o = (β ^ b) o := by
  have e : β = α ^ (-(H : ℤ)) := Equiv.ext hβ
  rw [e, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, cα]
  refine ⟨c, ?_⟩
  have h' : (a : ℤ) + H * b = c * n := by exact_mod_cast h
  rw [neg_mul, sub_neg_eq_add, h', mul_comm]

/-! ### The case `q = 2` -/

theorem matching_two (hR : RuleStatement) {π α β : Equiv.Perm (Fin 13)} (hd : Rims π α β)
    (cα : IsCyc α) (cβ : IsCyc β) (hβ : ∀ o, β o = (α ^ (-((5 : ℕ) : ℤ))) o) : HasMatching π := by
  refine hasMatching_of hR (by omega) hd cα cβ 0
    (fun i j ↦ decide ((i, j) ∈ [((0 : Fin 7), (1 : Fin 7)), (2, 3), (4, 5)]))
    (fun i j ↦ decide ((i, j) ∈ [((2 : Fin 7), (1 : Fin 7)), (3, 4), (5, 6)]))
    ![1, 1, -1, 1, -1, 1, 1] ![0, 1, 6, 7, 2, 3, 11] ![0, 5, 4, 9, 10, 2, 3]
    ![1, 1, 1, 4, 1, 3, 2] ![2, 4, 1, 1, 3, 1, 1] ![1, 4, 3, 6, 5, 2, 0] ![5, 3, 1, 4, 0, 6, 2]
    ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro i
  refine same_label cα hβ 0 ((![0, 2, 2, 4, 4, 1, 2] : Fin 7 → ℕ) i) ?_
  revert i
  decide +kernel

/-! ### The case `q ≥ 3` -/

section Three

variable (n) (H : ℕ)

/-- The positions of the nine labels on the first rim. -/
def P9 : Fin 9 → ℕ :=
  ![0, 1, n + 1 - H, n - H, n - 2 * H, n + 1 - 2 * H, n + 1 - 3 * H, n + 2 - 3 * H, n + 2 - 2 * H]

/-- The positions of the nine labels on the second rim. -/
def Q9 : Fin 9 → ℕ := ![0, H, H + 1, 1, 2, H + 2, H + 3, 2 * H + 3, 2 * H + 2]

/-- The lengths of the arcs of the first rim. -/
def L9 : Fin 9 → ℕ := ![1, n - 3 * H, H - 1, 1, 1, 1, 1, H - 2, H - 2]

/-- The lengths of the arcs of the second rim. -/
def K9 : Fin 9 → ℕ := ![1, 1, 1, 1, H - 2, 1, H - 1, n - 2 * H - 3, 1]

end Three

variable {H : ℕ}

theorem between_first (h1 : 7 ≤ H) (h2 : 3 * H + 2 ≤ n) (x z : Fin 9) :
    (P9 n H z ≤ P9 n H x ∨ P9 n H x + L9 n H x ≤ P9 n H z) ∧
      P9 n H x + L9 n H x ≤ P9 n H z + n ∧ P9 n H z < n := by
  fin_cases x <;> fin_cases z <;> simp [P9, L9] <;> omega

theorem between_second (h1 : 7 ≤ H) (h2 : 3 * H + 2 ≤ n) (x z : Fin 9) :
    (Q9 H z ≤ Q9 H x ∨ Q9 H x + K9 n H x ≤ Q9 H z) ∧
      Q9 H x + K9 n H x ≤ Q9 H z + n ∧ Q9 H z < n := by
  fin_cases x <;> fin_cases z <;> simp [Q9, K9] <;> omega

theorem matching_three (hR : RuleStatement) {π α β : Equiv.Perm (Fin n)} (hd : Rims π α β)
    (cα : IsCyc α) (cβ : IsCyc β) (hβ : ∀ o, β o = (α ^ (-(H : ℤ))) o) (h1 : 7 ≤ H)
    (h2 : 3 * H + 2 ≤ n) (h3 : H % 2 = 1) (h4 : n % 2 = 1) (h5 : H * H + 1 = 2 * n) :
    HasMatching π := by
  refine hasMatching_of hR (by omega) hd cα cβ ⟨0, by omega⟩
    (fun i j ↦ decide ((i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (3, 2), (4, 5), (6, 7)]))
    (fun i j ↦ decide ((i, j) ∈ [((1 : Fin 9), (2 : Fin 9)), (3, 4), (5, 6), (8, 7)]))
    ![1, 1, 1, -1, -1, -1, 1, 1, 1] (P9 n H) (Q9 H) (L9 n H) (K9 n H)
    ![1, 6, 0, 2, 5, 8, 7, 4, 3] ![3, 2, 5, 4, 1, 6, 8, 0, 7]
    ?_ ?_ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ?_ ?_ (between_first h1 h2) ?_ ?_ ?_ (between_second h1 h2) ?_
  · intro i
    refine same_label cα hβ _ ((![0, 2, 3, 1, 1, 3, 3, 5, 5] : Fin 9 → ℕ) i) ?_
    fin_cases i <;> simp [P9, Q9, Nat.mul_add] <;> (try rw [← Nat.mul_assoc, Nat.mul_comm H 2,
      Nat.mul_assoc]) <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [P9] <;> omega
  · intro i j h
    have h := of_decide_eq_true h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P9] <;> omega
  · intro i j h
    have h := of_decide_eq_true h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Q9]
  · intro i
    fin_cases i <;> simp [L9] <;> omega
  · intro i
    fin_cases i <;> simp [P9, L9] <;> omega
  · intro i
    fin_cases i <;> simp [L9] <;> omega
  · intro i
    fin_cases i <;> simp [K9] <;> omega
  · intro i
    fin_cases i <;> simp [Q9, K9] <;> omega
  · intro i
    fin_cases i <;> simp [K9] <;> omega

/-- **Lemma 12.1** (`bm:lem:uniform`). -/
theorem uniformStatement (hR : RuleStatement) : UniformStatement := by
  intro n π D hn hN hα hβ hD hU
  obtain ⟨h1, h2⟩ := uniform_data hn hD hU
  have hd : Rims π D.α D.β := .inl ⟨.inl hα, hβ⟩
  have cα := hD.valid.cycA
  have cβ := hD.valid.cycB
  constructor
  · intro hq
    rw [hq] at h1
    obtain rfl : n = 5 := h1
    obtain ⟨f, -⟩ := GraphPuzzles.RemovableCircuits.Bridge.exists_petersen_iso π hN
    exact fun h ↦ h ⟨f⟩
  · intro hq
    rcases hq.eq_or_lt with hq | hq
    · rw [← hq] at h1 h2
      obtain rfl : n = 13 := h1
      exact matching_two hR hd cα cβ h2
    · generalize D.q = q at *
      obtain ⟨t, rfl⟩ : ∃ t, q = t + 3 := ⟨q - 3, by omega⟩
      refine matching_three (H := 2 * (t + 3) + 1) hR hd cα cβ ?_ (by omega) ?_ (by omega) hD.odd ?_
      · intro o
        rw [h2]
        push_cast
        rfl
      · rw [h1]
        nlinarith
      · rw [h1]
        ring

end Uniform
end FrankPermutation
end GraphPuzzles
