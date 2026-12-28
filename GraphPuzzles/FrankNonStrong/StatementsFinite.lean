module

public import GraphPuzzles.FrankNonStrong.StatementsPre

@[expose] public section

/-!
# Frank number of non-strong snarks: the statements of Section 5, the finite interval lemma

Lemmas 5.11–5.14 of *Graph Puzzles IV.10*. Lemmas 5.11 and 5.12 are about positions, that is, about
natural numbers. A holed matching on `1, …, 2 k + 1` is a map `μ : ℕ → ℕ` with `IsHoled k μ h`; only
its values on these positions matter.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-! ### Lemma 5.11 -/

/-- `μ` is a holed matching on `1, …, 2 k + 1` that passes the path test. -/
def IsPassing (k : ℕ) (μ : ℕ → ℕ) : Prop := (∃ h, IsHoled k μ h) ∧ PassesPathTest k μ

/-- The path `μ ∪ T_1`, traversed from `1`, meets the pairs `{2 i, 2 i + 1}`, `1 ≤ i ≤ k`, in the
order `τ`: the pair met at place `a` (from zero) is the one with `i = τ a + 1`. -/
def MeetsInOrder (k : ℕ) (μ : ℕ → ℕ) (τ : Equiv.Perm (Fin k)) : Prop :=
  ∃ p : ℕ → ℕ, p 0 = 1 ∧ IsAltPath (Finset.Icc 1 (2 * k + 1)) μ (ivPartner 1) p ∧
    ∀ a : Fin k, p (2 * a + 1) = 2 * (τ a + 1) ∨ p (2 * a + 1) = 2 * (τ a + 1) + 1

/-- **Lemma 5.11** (`nh:count`). For every order there is exactly one holed matching that passes the
path test and meets the pairs in this order; uniqueness is on the positions `1, …, 2 k + 1`.

[R15] "In particular exactly `k!` holed matchings pass the path test" is the second part: every such
matching has exactly one order. Together with the first part this is a bijection with the `k!`
permutations. -/
def BlockOrderStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ τ : Equiv.Perm (Fin k), ∃ μ, IsPassing k μ ∧ MeetsInOrder k μ τ ∧
      ∀ μ', IsPassing k μ' → MeetsInOrder k μ' τ →
        ∀ x ∈ Finset.Icc 1 (2 * k + 1), μ' x = μ x) ∧
    ∀ μ, IsPassing k μ → ∃! τ : Equiv.Perm (Fin k), MeetsInOrder k μ τ

/-! ### Lemma 5.12 -/

/-- Adjacency in the graph `H` of (C2): consecutive positions, and the pairs of `μ` other than
`{l, s}`. -/
def HAdj (k : ℕ) (μ : ℕ → ℕ) (l s : ℕ) (x y : ℕ) : Prop :=
  x ∈ Finset.Icc 1 (2 * k + 1) ∧ y ∈ Finset.Icc 1 (2 * k + 1) ∧
    (y = x + 1 ∨ x = y + 1 ∨ (x ≠ y ∧ x ≠ l ∧ x ≠ s ∧ μ x = y))

/-- A candidate `(μ, {l, s})` of order `2 k + 1` with hole `h`. (C2): `H` has no multiple edge, that
is, no pair other than `{l, s}` consists of consecutive positions, and no circuit of length `3`, `4`
or `5`, given by its vertices `q 0, …, q (m - 1)` in cyclic order. (C3): `ν` is given on the
positions shifted by one. -/
structure IsCandidate (k : ℕ) (μ : ℕ → ℕ) (l s h : ℕ) : Prop where
  holed : IsHoled k μ h
  passes : PassesPathTest k μ
  memL : l ∈ Finset.Icc 1 (2 * k + 1)
  memS : s ∈ Finset.Icc 1 (2 * k + 1)
  ne : l ≠ s
  pair : μ l = s
  c1 : ∀ x, x = l ∨ x = s ∨ x = h → x ≠ 1 ∧ x ≠ 2 * k + 1
  noDouble : ∀ x ∈ Finset.Icc 1 (2 * k), x ≠ l → x ≠ s → μ x ≠ x + 1
  noShort : ∀ (m : ℕ) (q : ℕ → ℕ), 3 ≤ m → m ≤ 5 →
    (∀ i < m, ∀ j < m, q i = q j → i = j) → ¬ ∀ i < m, HAdj k μ l s (q i) (q ((i + 1) % m))
  c3 : ∃ (ν : ℕ → ℕ) (t : ℕ), IsHoled (k + 1) ν t ∧ PassesPathTest (k + 1) ν ∧
    ∀ x ∈ Finset.Icc 1 (2 * k + 1), x ≠ l → x ≠ s → x ≠ h → ν (x + 1) = μ x + 1

/-- A colouring of `H` with its five terminals. `a x` is the colour of the edge `{x, x + 1}` for
`1 ≤ x ≤ 2 k`, `a 0` and `a (2 k + 1)` are the colours of the terminals at `1` and `2 k + 1`, and `b
x` is the colour of the pair of `μ` at `x`, or of the terminal at `x` if `x` is one of `l, s, h`. -/
structure IsHColouring (k : ℕ) (μ : ℕ → ℕ) (l s h : ℕ) (a b : ℕ → Fin 3) : Prop where
  proper : ∀ x ∈ Finset.Icc 1 (2 * k + 1), a (x - 1) ≠ a x ∧ a (x - 1) ≠ b x ∧ a x ≠ b x
  pairs : ∀ x ∈ Finset.Icc 1 (2 * k + 1), x ≠ l → x ≠ s → x ≠ h → b (μ x) = b x

/-- The colours of the terminals at `1, l, s, h, 2 k + 1`, in this order. -/
def hTerminals (k l s h : ℕ) (a b : ℕ → Fin 3) : Fin 5 → Fin 3 :=
  ![a 0, b l, b s, b h, a (2 * k + 1)]

/-- The terminals `i ≠ j` are the state of a colouring of `H`: the colour of each of them occurs
once.
-/
def IsHState (k : ℕ) (μ : ℕ → ℕ) (l s h : ℕ) (i j : Fin 5) : Prop :=
  i ≠ j ∧ ∃ a b, IsHColouring k μ l s h a b ∧
    OnceOn Finset.univ (hTerminals k l s h a b) i ∧ OnceOn Finset.univ (hTerminals k l s h a b) j

/-- **Lemma 5.12, finite interval lemma** (`nh:finite`). Its proof takes
`IntervalSpec.check = true` as a hypothesis.

[R16] "Contains no circuit" for the graph of the pairs that are not states: there is no nonempty set
of terminals in which every terminal is joined to two others (`HasCore`); for a finite simple graph
this is equivalent. -/
def FiniteStatement : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 11 → ∀ (μ : ℕ → ℕ) (l s h : ℕ), IsCandidate k μ l s h →
    ¬ HasCore fun i j : Fin 5 ↦ i ≠ j ∧ ¬ IsHState k μ l s h i j

/-! ### States of a shore -/

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edges `e ≠ f` of the cut of `A` are the state of a colouring of `A`: the colour of each of
them occurs once on the terminals. -/
def IsShoreState (G : LoopMultigraph V E) (A : Finset V) (e f : E) : Prop :=
  e ∈ ports G A ∧ f ∈ ports G A ∧ e ≠ f ∧
    ∃ c, IsShoreColouring G A c ∧ OnceOn (ports G A) c e ∧ OnceOn (ports G A) c f

end Defs

/-- **Lemma 5.13** (`nh:states`). The graph on the five edges of the cut has as edges the pairs that
are not states of colourings of `A`. "Contains a circuit" is `HasCore`, as in Lemma 5.12. -/
def StatesStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → HasNearHamiltonCircuit G →
    ¬ HasPair G → ∀ A : Finset V, IsShore G A 5 →
    HasCore fun e f : E ↦ e ∈ ports G A ∧ f ∈ ports G A ∧ e ≠ f ∧ ¬ IsShoreState G A e f

/-- **Lemma 5.14** (`nh:twentyfive`). -/
def TwentyFiveStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ A : Finset V, IsShore G A 5 → 25 ≤ A.card

end FrankNonStrong
end GraphPuzzles
