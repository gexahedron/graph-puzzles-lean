module

public import GraphPuzzles.PfaffianPermutation.StatementsTri
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The two orders on an induced cycle: the enumeration

The labels of the cycle are `0, …, m - 1`, with `i` adjacent to `i ± 1`. A list `l` gives the
ranks of the labels on the row `A`, cut at the label `0`. The triple rule for the triples
`0, i, j` determines the order of the labels on the row `B`, cut at the label `0`
(`orderB`). So the enumeration of pairs of cyclic orders is an enumeration of the lists `l`: for
each of them either `orderB` is not transitive or violates the triple rule, or the two orders have
the normal form, possibly after an exchange of the rows (`test`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriOrders

/-- Adjacency by the step `s` modulo `m`. -/
def adj (m s i j : ℕ) : Bool := j == (i + s) % m || i == (j + s) % m

/-- The labels `i, j, k` span an odd number of edges of the cycle. -/
def odd3 (m i j k : ℕ) : Bool := (adj m 1 i j ^^ adj m 1 j k) ^^ adj m 1 i k

/-- The labels `i, j, k` stand in this cyclic order. -/
def cyc (L : ℕ → ℕ → Bool) (i j k : ℕ) : Bool :=
  (L i j && L j k) || (L j k && L k i) || (L k i && L i j)

/-- The order on the row `A` given by the list of ranks. -/
def orderA (l : List ℕ) (i j : ℕ) : Bool := decide (l.getD i 0 < l.getD j 0)

/-- The order on the row `B` that the triple rule forces. -/
def orderB (m : ℕ) (L : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if i = j then false else if i = 0 then true else if j = 0 then false else
    L i j == odd3 m 0 i j

/-- The quantifier over the numbers below `m`. -/
def allB (m : ℕ) (P : ℕ → Bool) : Bool := (List.range m).all P

theorem allB_iff {m : ℕ} {P : ℕ → Bool} : allB m P = true ↔ ∀ i < m, P i = true := by
  simp [allB]

/-- `T` is transitive, and `L`, `T` obey the triple rule. -/
def valid (m : ℕ) (L T : ℕ → ℕ → Bool) : Bool :=
  allB m fun i ↦ allB m fun j ↦ allB m fun k ↦
    (!(T i j && T j k) || T i k) &&
      (i == j || j == k || i == k || ((cyc L i j k == cyc T i j k) == odd3 m i j k))

/-- The naming `g` brings the orders `L`, `T` to the normal form. -/
def good (m s : ℕ) (L T : ℕ → ℕ → Bool) (g : ℕ → ℕ) : Bool :=
  g 0 == 0 && allB m fun i ↦ decide (g i < m) && allB m fun j ↦
    (adj m 1 (g i) (g j) == adj m s i j) &&
      (!decide (i < j) || (L (g i) (g j) && T (g (2 * i % m)) (g (2 * j % m))))

/-- The labels listed in the order `L`. -/
def listing (m : ℕ) (L : ℕ → ℕ → Bool) : List ℕ :=
  (List.range m).map fun r ↦
    ((List.range m).find? fun i ↦ (List.range m).countP (fun j ↦ L j i) == r).getD 0

/-- The check for one order on the row `A`. -/
def test (m s : ℕ) (l : List ℕ) : Bool :=
  !valid m (orderA l) (orderB m (orderA l)) ||
    good m s (orderA l) (orderB m (orderA l)) (fun i ↦ (listing m (orderA l)).getD i 0) ||
    good m s (orderB m (orderA l)) (orderA l)
      (fun i ↦ (listing m (orderB m (orderA l))).getD i 0)

/-- The check for all lists that continue `acc` by `k` further distinct ranks. -/
def search (m : ℕ) (t : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, acc => t acc
  | k + 1, acc => (List.range m).all fun v ↦ acc.contains v || search m t k (acc ++ [v])

theorem search_sound {m : ℕ} {t : List ℕ → Bool} {c : ℕ → ℕ} (hc : ∀ i < m, c i < m)
    (hi : ∀ i < m, ∀ j < m, c i = c j → i = j) :
    ∀ k a, a + k = m → search m t k ((List.range a).map c) = true →
      t ((List.range m).map c) = true := by
  intro k
  induction k with
  | zero =>
    intro a h hs
    obtain rfl : a = m := by omega
    exact hs
  | succ k ih =>
    intro a h hs
    simp only [search, List.all_eq_true, Bool.or_eq_true, List.mem_range] at hs
    rcases hs (c a) (hc a (by omega)) with h1 | h1
    · exfalso
      simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at h1
      obtain ⟨b, hb, e⟩ := h1
      have := hi b (by omega) a (by omega) e
      omega
    · refine ih (a + 1) (by omega) ?_
      rw [List.range_succ, List.map_append]
      exact h1

/-- The enumeration for length five (24 lists). -/
theorem search_five : search 5 (test 5 1) 4 [0] = true := by decide +kernel

/-- The enumeration for length seven (720 lists). -/
theorem search_seven : search 7 (test 7 4) 6 [0] = true := by decide +kernel

end TriOrders
end PfaffianPermutation
end GraphPuzzles
