module

public import GraphPuzzles.FrankPermutation.MatchingStatementsGrid

@[expose] public section

/-!
# Bipartizing matchings of cycle permutation graphs: statements, part 3

Sections 8.3, 10 and 11 of *Graph Puzzles IV.9*: the path of a usable step, its two lists, and the
corrections.

Encoding. The marks of the path are named by the type `PM`: `U j`, `P j`, `V i`, `W i`. The paper
has `W_0 = U_0`; here this mark is always `U 0`, and `W i` is used for `i ≥ 1` only. A list is a
finite set `X` of marks ordered by an integer-valued function `r`, the representative. The
corrections `δ` have values in `ℤˣ`.
-/

namespace GraphPuzzles
namespace FrankPermutation

/-- The names of the marks of the path (`bm:eq:marks`). The mark `W_0 = U_0` is `U 0`. -/
inductive PM where
  | U (j : ℕ)
  | P (j : ℕ)
  | V (i : ℕ)
  | W (i : ℕ)
  deriving DecidableEq, Repr

namespace PM

/-- The indices that occur: `U_j` with `j ≥ 0`, and `P_j`, `V_i`, `W_i` with `i, j ≥ 1`. -/
def Ok : PM → Prop
  | U _ => True
  | P j => 1 ≤ j
  | V i => 1 ≤ i
  | W i => 1 ≤ i

/-- The left marks `U_j` and `P_j`. -/
def isLeft : PM → Bool
  | U _ => true
  | P _ => true
  | V _ => false
  | W _ => false

/-- The marks `U_j` and `W_i`, an even number of steps from the origin. They have the sign `+1`, and
`P_j` and `V_i` have the sign `-1`. -/
def isEven : PM → Bool
  | U _ => true
  | P _ => false
  | V _ => false
  | W _ => true

/-- The mark `W_i`, with `W_0 = U_0`. -/
def rt (i : ℕ) : PM := if i = 0 then U 0 else W i

end PM

open PM

/-- The horizontal pairs (`bm:eq:horiz`): `(U_j, P_j)` with `j ≥ 1` and `(W_i, V_{i+1})` with
`i ≥ 0`. The second mark is the next mark east of the first one. -/
def HPair : PM → PM → Bool
  | U j, P l => decide (1 ≤ j ∧ l = j)
  | U j, V i => decide (j = 0 ∧ i = 1)
  | W i, V l => decide (1 ≤ i ∧ l = i + 1)
  | _, _ => false

/-- The vertical pairs (`bm:eq:vert`): `(U_j, P_{j+1})` with `j ≥ 0` and `(V_i, W_i)` with `i ≥ 1`.
The second mark is the next mark north of the first one. -/
def VPair : PM → PM → Bool
  | U j, P l => decide (l = j + 1)
  | V i, W l => decide (1 ≤ i ∧ l = i)
  | _, _ => false

/-- The marks `U_0, …, U_a`, `P_1, …, P_a`, `V_1, …, V_N`, `W_1, …, W_N`: the path that ends with
`W_N`. The initial path (`bm:eq:path`) is `full a (k - 1)`. -/
def full (a N : ℕ) : Finset PM :=
  (Finset.range (a + 1)).image U ∪ (Finset.Icc 1 a).image P ∪ (Finset.Icc 1 N).image V ∪
    (Finset.Icc 1 N).image W

/-- The path without its last mark `W_N`: it ends with `V_N`. The initial path followed by `V_k` is
`trim a k`. -/
def trim (a N : ℕ) : Finset PM := (full a N).erase (W N)

/-- The effective correction: `e` is the shift of the representative, one of `-1, 0, 1`, in
multiples of `m`. -/
def eff (e : PM → ℤ) (δ : PM → ℤˣ) (z : PM) : ℤˣ := if e z = 0 then δ z else -δ z

/-- No shifts. -/
def noShift : PM → ℤ := fun _ ↦ 0

/-- The left marks are shifted by `m`. -/
def leftShift : PM → ℤ := fun z ↦ if z.isLeft then 1 else 0

/-- The left marks are shifted by `m` and `V_k` is shifted by `-m`. -/
def leftShiftV (k : ℕ) : PM → ℤ := fun z ↦ if z.isLeft then 1 else if z = V k then -1 else 0

/-- The mark `W_k` is shifted by `m`. -/
def lastShift (k : ℕ) : PM → ℤ := fun z ↦ if z = W k then 1 else 0

/-- The hypotheses of Lemma 8.3 on one list. The labels `X` are listed in the order of `r`.
(i) Consecutive labels that do not form a pair, that is, are not joined by a selected edge, have
equal effective corrections. (ii) The last and the first label have opposite effective
corrections. -/
def ListOK (X : Finset PM) (r : PM → ℤ) (Pr : PM → PM → Bool) (ε : PM → ℤˣ) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, r x < r y → (∀ z ∈ X, ¬ (r x < r z ∧ r z < r y)) → Pr x y = false →
    ε x = ε y) ∧
  ∀ x ∈ X, ∀ y ∈ X, (∀ z ∈ X, r x ≤ r z) → (∀ z ∈ X, r z ≤ r y) → ε y = -ε x

namespace StepData

variable {n : ℕ} (D : StepData n) (x : Fin n)

/-! ### The marks of the path of the step at `x` -/

/-- The label of a mark. -/
def lb : PM → Fin n
  | U j => D.lU x j
  | P j => D.β (D.lU x (j - 1))
  | V i => D.α (D.lW x (i - 1))
  | W i => D.lW x i

/-- The abscissa of a mark. -/
def px : PM → ℤ
  | U j => -(D.dd x j : ℤ)
  | P j => -(D.dd x (j - 1) : ℤ)
  | V i => D.X x i
  | W i => D.X x i

/-- The ordinate of a mark. -/
def py : PM → ℤ
  | U j => D.Z x j
  | P j => D.Z x j
  | V i => D.Y x (i - 1)
  | W i => D.Y x i

/-- The first projection `u = x - Hy`, shifted by `e` times `m`. -/
def repA (e : PM → ℤ) (z : PM) : ℤ := D.px x z - D.HH * D.py x z + e z * D.m

/-- The second projection `v = Dx + y`, shifted by `e` times `m`. -/
def repB (e : PM → ℤ) (z : PM) : ℤ := D.DD * D.px x z + D.py x z + e z * D.m

/-- The representatives of the first list lie in the interval (`bm:eq:interval`), whose length
`Hp` is less than `m`. -/
def WinA (X : Finset PM) (r : PM → ℤ) : Prop :=
  ∀ z ∈ X, (D.hl x : ℤ) - D.HH * D.p ≤ r z ∧ r z ≤ D.hl x

/-- The representatives of the second list lie in the interval `(Z_1, Z_1 + m]`. -/
def WinB (X : Finset PM) (r : PM → ℤ) : Prop :=
  ∀ z ∈ X, (D.Z x 1 : ℤ) < r z ∧ r z ≤ D.Z x 1 + D.m

end StepData

/-- Structural lemma for Sections 8.1 and 10.1. Every mark of the path is a mark of the grid with
the origin at the label `x`, with the label `lb` and the sign given by `isEven`. The members of a
horizontal pair are joined by a step east, those of a vertical pair by a step north. -/
def MarksStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.IsGrid → ∀ (x : Fin n) (R S : ℤ → ℤ), D.GridAt x R S →
    (∀ z : PM, z.Ok → ∃ i j : ℤ, R i = D.repA x noShift z ∧ S j = D.repB x noShift z ∧
      (D.α ^ i) x = D.lb x z ∧ (D.β ^ j) x = D.lb x z ∧
      (Even i ↔ z.isEven = true) ∧ (Even j ↔ z.isEven = true)) ∧
    (∀ z z' : PM, HPair z z' = true → D.lb x z' = D.α (D.lb x z) ∧
      D.repA x noShift z' = D.repA x noShift z + D.hl (D.lb x z)) ∧
    ∀ z z' : PM, VPair z z' = true → D.lb x z' = D.β (D.lb x z) ∧
      D.repB x noShift z' = D.repB x noShift z + D.vl (D.lb x z)

/-- **Lemma 8.3** (`bm:lem:lists`) for a set `X` of marks of the path. The representatives of each
list lie in a half-open interval of length `m`, and the shifts are `-1`, `0` or `1`. The sign of a
label is the sign of its mark multiplied by the correction `δ`. The conclusion is the hypothesis of
Lemma 7.4 (`RuleStatement`) on the retained arcs of the two rims. -/
def ListsStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.IsGrid → ∀ (x : Fin n) (X : Finset PM), (∀ z ∈ X, z.Ok) →
    2 ≤ X.card → Set.InjOn (D.lb x) X → ∀ (eA eB : PM → ℤ) (δ : PM → ℤˣ),
    (∀ z, eA z = -1 ∨ eA z = 0 ∨ eA z = 1) → (∀ z, eB z = -1 ∨ eB z = 0 ∨ eB z = 1) →
    (∃ c, ∀ z ∈ X, c < D.repA x eA z ∧ D.repA x eA z ≤ c + D.m) →
    (∃ c, ∀ z ∈ X, c < D.repB x eB z ∧ D.repB x eB z ≤ c + D.m) →
    ListOK X (D.repA x eA) HPair (eff eA δ) → ListOK X (D.repB x eB) VPair (eff eB δ) →
    ArcRule D.α X (D.lb x) HPair (fun z ↦ (if z.isEven then 1 else -1) * δ z) ∧
      ArcRule D.β X (D.lb x) VPair (fun z ↦ (if z.isEven then 1 else -1) * δ z)

/-! ### The form of the two lists -/

/-- The first list `𝒜` (Section 10.2), with the right horizontal pairs `(W_i, V_{i+1})`,
`0 ≤ i ≤ N - 1`. -/
structure ListA (a N : ℕ) (X : Finset PM) (r : PM → ℤ) : Prop where
  /-- the representatives are distinct -/
  inj : Set.InjOn r X
  /-- the members of a horizontal pair are consecutive -/
  pair : ∀ x ∈ X, ∀ y ∈ X, HPair x y = true → r x < r y ∧ ∀ z ∈ X, ¬ (r x < r z ∧ r z < r y)
  /-- the left pairs `(U_j, P_j)` appear in the order of decreasing `j` -/
  left : ∀ j, 1 ≤ j → j < a → r (U (j + 1)) < r (U j)
  /-- the right pairs `(W_i, V_{i+1})` appear in the order of decreasing `i` -/
  right : ∀ i, i + 1 < N → r (rt (i + 1)) < r (rt i)
  /-- the last pair is `(W_0, V_1)` -/
  last : ∀ z ∈ X, r z ≤ r (V 1)

/-- The second list `ℬ` (Section 10.2), with right marks `V_1, …, V_N`. -/
structure ListB (a N : ℕ) (X : Finset PM) (r : PM → ℤ) : Prop where
  /-- the representatives are distinct -/
  inj : Set.InjOn r X
  /-- the members of a vertical pair are consecutive -/
  pair : ∀ x ∈ X, ∀ y ∈ X, VPair x y = true → r x < r y ∧ ∀ z ∈ X, ¬ (r x < r z ∧ r z < r y)
  /-- the left pairs `(U_j, P_{j+1})` appear in the order of decreasing `j` -/
  left : ∀ j, j + 1 < a → r (U (j + 1)) < r (U j)
  /-- the marks `V_1, …, V_N` appear in this order -/
  right : ∀ i, 1 ≤ i → i < N → r (V i) < r (V (i + 1))
  /-- the pair `(V_1, W_1)` precedes every left pair -/
  first : ∀ j < a, r (V 1) < r (U j)
  /-- the last pair is `(U_0, P_1)` -/
  last : ∀ z ∈ X, r z ≤ r (P 1)

/-- Section 10.2, the initial path. The arguments use only the bounds `x ≤ q` and `y ≤ p` for the
marks, and they also apply to the initial path followed by `V_k` in case (iii). So the statement
is made for `full a N` and for `trim a N`. The labels are distinct, the first list needs no shift,
and in the second list the left marks are shifted by `m`. If no mark is higher than `U_a`, then
`U_a` is the first label of `𝒜`; if `W_N` is higher than `U_a`, then `W_N` is the first label. -/
def PathInitialStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.IsGrid → ∀ (x : Fin n) (a N : ℕ) (X : Finset PM),
    D.LeftShort x a → 1 ≤ N → (X = full a N ∨ (2 ≤ N ∧ X = trim a N)) →
    (∀ z ∈ X, D.px x z ≤ D.q) → (∀ z ∈ X, D.py x z ≤ D.p) →
    Set.InjOn (D.lb x) X ∧
      D.WinA x X (D.repA x noShift) ∧ D.WinB x X (D.repB x leftShift) ∧
      ListA a N X (D.repA x noShift) ∧ ListB a N X (D.repB x leftShift) ∧
      (∀ z ∈ X, D.repB x leftShift (U a) ≤ D.repB x leftShift z) ∧
      ((∀ z ∈ X, D.py x z ≤ D.Z x a) →
        ∀ z ∈ X, D.repA x noShift (U a) ≤ D.repA x noShift z) ∧
      (X = full a N → D.Z x a < D.Y x N →
        ∀ z ∈ X, D.repA x noShift (W N) ≤ D.repA x noShift z)

/-- Section 10.3, a horizontal stop: case (ii). In the second list `V_k` is shifted by `-m`; the
list begins with the single labels `U_a` and `V_k` in one of the two orders. -/
def PathHorizontalStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.IsGrid → ∀ (x : Fin n) (a k : ℕ), D.CaseTwo x a k →
    2 ≤ k ∧ Set.InjOn (D.lb x) (trim a k) ∧
      D.WinA x (trim a k) (D.repA x noShift) ∧ D.WinB x (trim a k) (D.repB x (leftShiftV k)) ∧
      ListA a k (trim a k) (D.repA x noShift) ∧
      ListB a (k - 1) (trim a k) (D.repB x (leftShiftV k)) ∧
      (∀ z ∈ trim a k, D.repA x noShift (U a) ≤ D.repA x noShift z) ∧
      D.repB x (leftShiftV k) (U a) < D.repB x (leftShiftV k) (V 1) ∧
      D.repB x (leftShiftV k) (V k) < D.repB x (leftShiftV k) (V 1)

/-- Section 10.4, a vertical stop: case (iii) with the path that ends with `W_k`. In the first list
`W_k` is shifted by `m`; it stands after the first right pair `(W_{k-1}, V_k)` and before the last
pair `(W_0, V_1)`. -/
def PathVerticalStatement : Prop :=
  ∀ (n : ℕ) (D : StepData n), D.IsGrid → ∀ (x : Fin n) (a k : ℕ), D.CaseThree x a k →
    2 ≤ k ∧ Set.InjOn (D.lb x) (full a k) ∧
      D.WinA x (full a k) (D.repA x (lastShift k)) ∧ D.WinB x (full a k) (D.repB x leftShift) ∧
      ListA a k (full a k) (D.repA x (lastShift k)) ∧
      ListB a k (full a k) (D.repB x leftShift) ∧
      (∀ z ∈ full a k, D.repA x (lastShift k) (U a) ≤ D.repA x (lastShift k) z) ∧
      (∀ z ∈ full a k, D.repB x leftShift (U a) ≤ D.repB x leftShift z) ∧
      D.repA x (lastShift k) (V k) < D.repA x (lastShift k) (W k) ∧
      D.repA x (lastShift k) (W k) < D.repA x (lastShift k) (U 0)

/-! ### Corrections on the two lists -/

/-- The condition `Φ(N) = N` of Section 11.2, written with `j₀ = τ(N)`: the left vertical pairs
that precede `V_N` in `ℬ` are those with `j ≥ j₀`, and no right horizontal pair precedes `U_{j₀}`
in `𝒜`. -/
def PhiFixed (a N : ℕ) (rA rB : PM → ℤ) : Prop :=
  ∃ j₀, 1 ≤ j₀ ∧ j₀ ≤ a ∧ (∀ j < a, rB (U j) < rB (V N) ↔ j₀ ≤ j) ∧
    ∀ i < N, rA (U j₀) < rA (rt i)

/-- **Lemma 11.1** (`bm:lem:charge`) together with the description of the components before it. The
ordinary labels are the elements of `O`. In the first list `fA x` is the label linked with `x`, and
`fA x = x` means that `x` has instead the requirement `ξ x = qA x`; `fB` and `qB` are the same for
the second list. The charge of a requirement is its value in the first list and minus its value in
the second. If the charges of every set of labels closed under the links have sum zero, then the
links and the requirements can be satisfied. -/
def ChargeStatement : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (O : Finset κ) (fA fB : κ → κ) (qA qB : κ → ℤˣ),
    (∀ x ∈ O, fA x ∈ O ∧ fA (fA x) = x) → (∀ x ∈ O, fB x ∈ O ∧ fB (fB x) = x) →
    (∀ T ⊆ O, (∀ x ∈ T, fA x ∈ T ∧ fB x ∈ T) →
      ∑ x ∈ T with fA x = x, (qA x : ℤ) - ∑ x ∈ T with fB x = x, (qB x : ℤ) = 0) →
    ∃ ξ : κ → ℤˣ, ∀ x ∈ O, (fA x ≠ x → ξ (fA x) = -ξ x) ∧ (fA x = x → ξ x = qA x) ∧
      (fB x ≠ x → ξ (fB x) = -ξ x) ∧ (fB x = x → ξ x = qB x)

/-- Section 11.5, the conclusion: the equations (`bm:eq:prefix1`) and (`bm:eq:prefix2`) give
`Γ_1 + μ = 0`. Here `μ` and `ν` belong to one component; `ν = 0`, or `Φ(N) ≠ N` and `|ν| ≤ 1`. -/
def LoopStatement : Prop :=
  ∀ (a N : ℕ) (Γ Λ : ℕ → ℤ) (ϖ τ : ℕ → ℕ) (μ ν : ℤ), 1 ≤ N →
    (∀ j, 1 ≤ j → j ≤ a → 1 ≤ ϖ j ∧ ϖ j ≤ N) → (∀ i, 1 ≤ i → i ≤ N → 1 ≤ τ i ∧ τ i ≤ a) →
    (∀ j, 1 ≤ j → j ≤ a → Λ j - Γ (ϖ j) = μ) →
    (∀ i, 1 ≤ i → i ≤ N → Λ (τ i) + Γ 1 - Γ i = if i = N then ν else 0) →
    (ν = 0 ∨ (ϖ (τ N) ≠ N ∧ |ν| ≤ 1)) → Γ 1 + μ = 0

/-- Sections 11.3 to 11.5 in case (i): the path `full a N`, where `T = W_N` is the first label of
`𝒜` and `U_a` the first label of `ℬ`. -/
def SignsOneStatement : Prop :=
  ∀ (a N : ℕ) (rA rB : PM → ℤ), 1 ≤ a → 1 ≤ N →
    ListA a N (full a N) rA → (∀ z ∈ full a N, rA (W N) ≤ rA z) →
    ListB a N (full a N) rB → (∀ z ∈ full a N, rB (U a) ≤ rB z) →
    ∃ δ : PM → ℤˣ, ListOK (full a N) rA HPair (eff noShift δ) ∧
      ListOK (full a N) rB VPair (eff leftShift δ)

/-- Sections 11.3 and 11.4 in case (ii): the path `trim a k`. -/
def SignsTwoStatement : Prop :=
  ∀ (a k : ℕ) (rA rB : PM → ℤ), 1 ≤ a → 2 ≤ k →
    ListA a k (trim a k) rA → (∀ z ∈ trim a k, rA (U a) ≤ rA z) →
    ListB a (k - 1) (trim a k) rB → rB (U a) < rB (V 1) → rB (V k) < rB (V 1) →
    ∃ δ : PM → ℤˣ, ListOK (trim a k) rA HPair (eff noShift δ) ∧
      ListOK (trim a k) rB VPair (eff (leftShiftV k) δ)

/-- Section 11.2: case (iii) with `Φ(N) = N`, the path that ends with `T = W_N`. -/
def SignsFixedStatement : Prop :=
  ∀ (a N : ℕ) (rA rB : PM → ℤ), 1 ≤ a → 2 ≤ N →
    ListA a N (full a N) rA → (∀ z ∈ full a N, rA (U a) ≤ rA z) →
    rA (V N) < rA (W N) → rA (W N) < rA (U 0) →
    ListB a N (full a N) rB → (∀ z ∈ full a N, rB (U a) ≤ rB z) → PhiFixed a N rA rB →
    ∃ δ : PM → ℤˣ, ListOK (full a N) rA HPair (eff (lastShift N) δ) ∧
      ListOK (full a N) rB VPair (eff leftShift δ)

/-- Sections 11.3 to 11.5 in the trimmed case: case (iii) with `Φ(N) ≠ N`, the path that ends with
`V_N`. -/
def SignsTrimmedStatement : Prop :=
  ∀ (a N : ℕ) (rA rB : PM → ℤ), 1 ≤ a → 2 ≤ N →
    ListA a N (trim a N) rA → (∀ z ∈ trim a N, rA (U a) ≤ rA z) →
    ListB a N (trim a N) rB → (∀ z ∈ trim a N, rB (U a) ≤ rB z) → ¬ PhiFixed a N rA rB →
    ∃ δ : PM → ℤˣ, ListOK (trim a N) rA HPair (eff noShift δ) ∧
      ListOK (trim a N) rB VPair (eff leftShift δ)

end FrankPermutation
end GraphPuzzles
