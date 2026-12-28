module

public import GraphPuzzles.FrankPermutation.MatchingStatements
public import Mathlib.Algebra.Ring.Int.Parity

@[expose] public section

/-!
# Bipartizing matchings of cycle permutation graphs: statements, part 2

Sections 8, 9 and 12 of *Graph Puzzles IV.9*: the grid, staircases, windows and the uniform grids.

Encoding. A frame of a grid is recorded by `StepData n`: the two successor permutations `α`
(steps east) and `β` (steps north) of the labels, the lengths `hl x` of the edge from `x` to
`α x` and `vl x` of the edge from `x` to `β x`, and the parameters `p`, `q`. Staircases and
windows depend only on these data. The points of `ℤ × ℤ` enter through `GridAt D o R S`: `R` and
`S` enumerate in increasing order the paper's sets `ℛ` and `𝒮` of the grid translated so that a
mark with label `o` and sign `+1` is at the origin, with `R 0 = S 0 = 0`. The element `R i` has
the label `α^i o` and the sign `(-1)^i`; the element `S j` has the label `β^j o` and the sign
`(-1)^j`.
-/

namespace GraphPuzzles
namespace FrankPermutation

open RemovableCircuits

variable {n : ℕ}

/-- A frame of a grid: the permutations of a step east and of a step north, the lengths of the
edges of the two rims, and the parameters. -/
@[ext]
structure StepData (n : ℕ) where
  /-- a step east to the next mark -/
  α : Equiv.Perm (Fin n)
  /-- a step north to the next mark -/
  β : Equiv.Perm (Fin n)
  /-- `hl x` is the length of the horizontal step from `x` to `α x` -/
  hl : Fin n → ℕ
  /-- `vl x` is the length of the vertical step from `x` to `β x` -/
  vl : Fin n → ℕ
  /-- the bound for vertical steps -/
  p : ℕ
  /-- the bound for horizontal steps -/
  q : ℕ

namespace StepData

variable (D : StepData n)

/-- The paper's `D = 2p + 1`. -/
def DD : ℤ := 2 * D.p + 1

/-- The paper's `H = 2q + 1`. -/
def HH : ℤ := 2 * D.q + 1

/-- The paper's `m = (DH + 1) / 2 = Hp + q + 1 = Dq + p + 1`. -/
def m : ℕ := 2 * D.p * D.q + D.p + D.q + 1

/-- The quarter-turn `(x, y) ↦ (y, -x)`. The new pair of permutations is `(β, α⁻¹)`. -/
def turn : StepData n where
  α := D.β
  β := D.α⁻¹
  hl := D.vl
  vl := fun x ↦ D.hl (D.α⁻¹ x)
  p := D.q
  q := D.p

/-- The half-turn: the pair of permutations is `(α⁻¹, β⁻¹)`. -/
def half : StepData n := D.turn.turn

/-- The numerical part of the definition of a grid: both rims are single cycles, the steps have
positive lengths at most `q` and `p`, and the lengths of the edges of each rim have sum `m`. -/
structure Valid : Prop where
  one_le_p : 1 ≤ D.p
  one_le_q : 1 ≤ D.q
  cycA : IsCyc D.α
  cycB : IsCyc D.β
  hl_pos : ∀ x, 1 ≤ D.hl x
  hl_le : ∀ x, D.hl x ≤ D.q
  vl_pos : ∀ x, 1 ≤ D.vl x
  vl_le : ∀ x, D.vl x ≤ D.p
  sum_hl : ∑ x, D.hl x = D.m
  sum_vl : ∑ x, D.vl x = D.m

/-- The grid with a mark of label `o` and sign `+1` at the origin. The point `(x, y)` is a mark if
and only if `u = x - Hy` is a value of `R`, and if and only if `v = Dx + y` is a value of `S`; the
two projections give the same label and the same sign. -/
structure GridAt (o : Fin n) (R S : ℤ → ℤ) : Prop where
  R_zero : R 0 = 0
  S_zero : S 0 = 0
  R_succ : ∀ i, R (i + 1) = R i + D.hl ((D.α ^ i) o)
  S_succ : ∀ j, S (j + 1) = S j + D.vl ((D.β ^ j) o)
  R_period : ∀ i, R (i + n) = R i + D.m
  S_period : ∀ j, S (j + n) = S j + D.m
  mark : ∀ x y : ℤ, (∃ i, R i = x - D.HH * y) ↔ ∃ j, S j = D.DD * x + y
  same : ∀ x y i j : ℤ, R i = x - D.HH * y → S j = D.DD * x + y →
    (D.α ^ i) o = (D.β ^ j) o ∧ Even (i - j)

/-- **Definition 8.1** (`bm:def:grid`). The data `D` are a frame of a grid with an odd number of
labels. The grid can be translated so that a mark with any given label is at the origin. -/
structure IsGrid : Prop where
  odd : n % 2 = 1
  valid : D.Valid
  exists_at : ∀ o : Fin n, ∃ R S : ℤ → ℤ, D.GridAt o R S

/-- A uniform grid: `p = q` and all edges of both rims have length one. -/
def Uniform : Prop := D.p = D.q ∧ ∀ x, D.hl x = 1 ∧ D.vl x = 1

/-! ### Staircases

For a label `x` consider the horizontal step from the mark `(0, 0)` with label `x` to the next
mark east `(r, 0)`, `r = hl x`. -/

/-- The label of `U_j`: `j` times a step north and a step west. -/
def lU (x : Fin n) (j : ℕ) : Fin n := ((D.α⁻¹ * D.β) ^ j) x

/-- The label of `W_i`: `i` times a step east and a step north. -/
def lW (x : Fin n) (i : ℕ) : Fin n := ((D.β * D.α) ^ i) x

/-- `d_j`: minus the abscissa of `U_j`. -/
def dd (x : Fin n) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, D.hl (D.lU x (i + 1))

/-- `Z_j`: the ordinate of `P_j` and of `U_j`. -/
def Z (x : Fin n) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, D.vl (D.lU x i)

/-- `X_i`: the abscissa of `V_i` and of `W_i`. -/
def X (x : Fin n) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, D.hl (D.lW x j)

/-- `Y_i`: the ordinate of `W_i` and of `V_{i+1}`. -/
def Y (x : Fin n) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, D.vl (D.α (D.lW x j))

/-- The width of the left staircase from `(r, 0)` to `U_j`. -/
def leftW (x : Fin n) (j : ℕ) : ℕ := D.hl x + D.dd x j

/-- The left staircase ends at `U_a` and is short: `U_a` is the first place where the width
exceeds `q`, the width there is at most `q + r`, and the rise `ℓ = Z_a` is less than `p`. -/
structure LeftShort (x : Fin n) (a : ℕ) : Prop where
  before : ∀ j < a, D.leftW x j ≤ D.q
  stop : D.q < D.leftW x a
  width : D.leftW x a ≤ D.q + D.hl x
  rise : D.Z x a < D.p

/-- The right staircase stops horizontally at `V_k`. -/
structure StopH (x : Fin n) (k : ℕ) : Prop where
  one_le : 1 ≤ k
  width_before : D.X x (k - 1) ≤ D.q
  rise_before : D.Y x (k - 1) ≤ D.p
  stop : D.q < D.X x k

/-- The right staircase stops vertically at `W_k`; its last horizontal step ends at `V_k`. -/
structure StopV (x : Fin n) (k : ℕ) : Prop where
  one_le : 1 ≤ k
  width : D.X x k ≤ D.q
  rise_before : D.Y x (k - 1) ≤ D.p
  stop : D.p < D.Y x k

/-- Case (i): the left staircase is short and `Y > ℓ`. The number `Y = Y_{k-1}` is the rise of
the right staircase before its last horizontal step. -/
def CaseOne (x : Fin n) (a k : ℕ) : Prop :=
  D.LeftShort x a ∧ (D.StopH x k ∨ D.StopV x k) ∧ D.Z x a < D.Y x (k - 1)

/-- Case (ii): the left staircase is short, `Y ≤ ℓ`, and the right staircase stops horizontally
with width at most `q + r`. -/
def CaseTwo (x : Fin n) (a k : ℕ) : Prop :=
  D.LeftShort x a ∧ D.StopH x k ∧ D.Y x (k - 1) ≤ D.Z x a ∧ D.X x k ≤ D.q + D.hl x

/-- Case (iii): the left staircase is short, `Y ≤ ℓ`, and the right staircase stops vertically. -/
def CaseThree (x : Fin n) (a k : ℕ) : Prop :=
  D.LeftShort x a ∧ D.StopV x k ∧ D.Y x (k - 1) ≤ D.Z x a

/-- The step from `x` to `α x` is usable in the frame `D`. -/
def Usable (x : Fin n) : Prop :=
  ∃ a k, D.CaseOne x a k ∨ D.CaseTwo x a k ∨ D.CaseThree x a k

/-! ### Windows

An upper slot is a pair `(x, i)` with `i < hl x`: a unit interval of the edge from `x` to `α x`.
For west windows `i` counts the slots of the edge from east to west, for east windows from west to
east, starting with `0`. The lower slots are the upper slots of the frame `D.half`. -/

/-- The step of the left staircase of the edge at `x` that contains the slot with number `t` (from
east to west): the number of `j` for which the slots before `U_j` end at or before `t`. -/
def idxW (x : Fin n) (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter fun j ↦ D.leftW x j ≤ t).card

/-- The step of the right staircase of the edge at `x` that contains the slot with number `t` (from
west to east): `j` for the step from `W_j` to `V_{j+1}`. -/
def idxE (x : Fin n) (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter fun j ↦ D.X x (j + 1) ≤ t).card

/-- `b_w(s)`: the rise of the west window of the slot `s = (x, i)`, which ends with the slot of
number `q + i` of the left staircase. -/
def westRise (x : Fin n) (i : ℕ) : ℕ := D.Z x (D.idxW x (D.q + i))

/-- `b_e(s)`: the rise of the east window of the slot `s = (x, i)`. -/
def eastRise (x : Fin n) (i : ℕ) : ℕ := D.Y x (D.idxE x (D.q + i))

/-- The slot `s^w`, as an upper slot of the half-turned frame. The edge from `U_j` to `α U_j` is
named there by its other end `α U_j`. -/
def westPartner (x : Fin n) (i : ℕ) : Fin n × ℕ :=
  let j := D.idxW x (D.q + i)
  (D.α (D.lU x j), D.leftW x j - 1 - (D.q + i))

/-- The slot `s^e`, as an upper slot of the half-turned frame. -/
def eastPartner (x : Fin n) (i : ℕ) : Fin n × ℕ :=
  let j := D.idxE x (D.q + i)
  (D.α (D.lW x j), D.X x (j + 1) - 1 - (D.q + i))

/-- `Δ_w`: the sum of the weights `(p - b_w(s))_+` of the west pairs; each pair contains exactly
one upper slot. The subtraction of natural numbers is the truncated one. -/
def deltaW : ℕ := ∑ x, ∑ i ∈ Finset.range (D.hl x), (D.p - D.westRise x i)

/-- `Δ_e`: the sum of the weights of the east pairs. -/
def deltaE : ℕ := ∑ x, ∑ i ∈ Finset.range (D.hl x), (D.p - D.eastRise x i)

end StepData

/-! ### Statements: the grid -/

/-- **Lemma 8.2** (`bm:lem:grid`): existence of the grid. -/
def GridStatement : Prop :=
  ∀ (n : ℕ) (α β : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → IsCyc α → IsCyc β → NoCommon α β →
    NormalForm α β → ∃ D : StepData n, D.α = α ∧ D.β = β ∧ D.IsGrid

/-- Section 8.1, quarter-turns: the numerical part. Four quarter-turns are the identity. -/
def TurnValidStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.turn.turn.turn.turn = D ∧ (D.Valid → D.turn.Valid)

/-- Section 8.1, quarter-turns: a quarter-turn of a grid is a grid. -/
def TurnGridStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.IsGrid → D.turn.IsGrid

/-! ### Statements: two staircases -/

/-- Section 9.2: `s ↦ s^w` and `s ↦ s^e` are involutions between the upper and the lower slots that
preserve the rises. -/
def WindowStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.Valid → ∀ (x : Fin n) (i : ℕ), i < D.hl x →
    ((D.westPartner x i).2 < D.half.hl (D.westPartner x i).1 ∧
      D.half.westRise (D.westPartner x i).1 (D.westPartner x i).2 = D.westRise x i ∧
      D.half.westPartner (D.westPartner x i).1 (D.westPartner x i).2 = (x, i)) ∧
    (D.eastPartner x i).2 < D.half.hl (D.eastPartner x i).1 ∧
      D.half.eastRise (D.eastPartner x i).1 (D.eastPartner x i).2 = D.eastRise x i ∧
      D.half.eastPartner (D.eastPartner x i).1 (D.eastPartner x i).2 = (x, i)

/-- **Lemma 9.2** (`bm:lem:injection`). The proof uses only that the frame and its half-turn have no
usable step. -/
def InjectionStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.Valid → (∀ x, ¬ D.Usable x) → (∀ x, ¬ D.half.Usable x) →
    D.deltaW ≤ D.deltaE ∧ (0 < D.deltaW → D.deltaW < D.deltaE)

/-- **Lemma 9.3** (`bm:lem:balance`), with the average (`bm:eq:average`) of the rises of the west
windows, which is used again in the case of equality. -/
def BalanceStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.Valid →
    ∑ x, ∑ i ∈ Finset.range (D.hl x), D.westRise x i = D.q * D.m ∧
      (D.deltaW : ℤ) - D.turn.deltaE = ((D.p : ℤ) - D.q) * D.m ∧
      (D.deltaE : ℤ) - D.turn.deltaW = ((D.p : ℤ) - D.q) * D.m

/-- **Proposition 9.1** (`bm:prop:global`): a grid that is not uniform has a usable step in at least
one of its four frames. -/
def GlobalStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.IsGrid → ¬ D.Uniform →
    (∃ x, D.Usable x) ∨ (∃ x, D.turn.Usable x) ∨ (∃ x, D.turn.turn.Usable x) ∨
      ∃ x, D.turn.turn.turn.Usable x

/-! ### Statements: uniform grids -/

/-- **Lemma 12.1** (`bm:lem:uniform`). -/
def UniformStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (D : StepData n), 3 ≤ n → NoCommonAdjacency π →
    D.α = rimA n → (D.β = rimB π ∨ D.β = (rimB π)⁻¹) → D.IsGrid → D.Uniform →
    (D.q = 1 → ¬ NotPetersen π) ∧ (2 ≤ D.q → HasMatching π)

/-- **Proposition 10.1** (`bm:prop:local`) without the description of the path: a usable step gives
a matching as required. The paths are those of `MatchingStatementsPath.lean`. -/
def LocalStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (D : StepData n), 3 ≤ n → Rims π D.α D.β → D.IsGrid →
    ∀ x, D.Usable x → HasMatching π

end FrankPermutation
end GraphPuzzles
