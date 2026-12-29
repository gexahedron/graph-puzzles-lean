module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# Signed permutation snarks: shores of failed tests (Section 10), definitions

A strip `T` of odd length `n` with the signs `ε_A = 1`, `ε_B = -1` stands for the signed display.

* Cyclic orders given by lists: runs of a set of labels, positions on an arc, distances.
* `TestGraph.S10LA`, `S10LB`, `S10W`: the label sets `L_A`, `L_B` of the runs of `K`, and the set of
  the labels between two `A`-runs. `Strip.S10X`: the remaining labels.
* `Strip.S10shift`: the shifts `ω_i`. `Strip.S10Fail`: a failed test without conflict.
* The signed graph `H`: boundaries, tight sets, bits, balanced sets, switchings.
* `Strip.S10ShoreR`, `Strip.S10ShoreE`: the shores of the tests at a label and at an edge.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Runs and positions in a cyclic order -/

section Lists

variable {ι : Type} [DecidableEq ι]

/-- The number of runs of a proper subset `X` of the cyclic order `l`: the number of labels of `X`
whose next label is not in `X`. (It is `0` if `X` is empty or contains all labels.) -/
def S10runs (l : List ι) (X : Finset ι) : ℕ := (X.filter fun i ↦ cycNext l i ∉ X).card

/-- `P` is a run of `X` in the cyclic order `l`: an arc contained in `X` that cannot be extended. -/
def S10IsRun (l : List ι) (X P : Finset ι) : Prop :=
  Strip.IsCycArc l P ∧ P ⊆ X ∧
    ∀ i ∈ P, (cycNext l i ∈ X → cycNext l i ∈ P) ∧ (cycPrev l i ∈ X → cycPrev l i ∈ P)

/-- `P` is an arc of `l`, and exactly `c` labels of `P` come before `r` when `P` is read in the
direction of `l`. In the paper's numbering `1, …, |P|` the label `r` has the number `c + 1`. -/
def S10ArcPos (l : List ι) (P : Finset ι) (r : ι) (c : ℕ) : Prop :=
  c < P.card ∧ ∃ s, ((l.rotate s).take P.card).toFinset = P ∧ (l.rotate s)[c]? = some r

/-- The number of steps from `v` to `r` in the cyclic order `l`. If the labels are numbered by
`1, …, n` starting at `v`, then `r` has the number `S10dist l v r + 1`. -/
def S10dist (l : List ι) (v r : ι) : ℕ := (l.rotate (l.idxOf v)).idxOf r

end Lists

/-! ## The label sets of the runs of `K` -/

namespace TestGraph

variable {ι : Type} [DecidableEq ι] (Θ : TestGraph ι)

/-- `L_A`: the labels `i` with `u_i ∈ K`. -/
def S10LA (K : Finset (TV ι)) : Finset ι := Θ.A.toFinset.filter fun i ↦ TV.u i ∈ K

/-- `L_B`: the labels `i` with `v_i ∈ K`. -/
def S10LB (K : Finset (TV ι)) : Finset ι := Θ.A.toFinset.filter fun i ↦ TV.v i ∈ K

/-- The labels of `α` outside `L_A` that have labels of `L_A` before and after them in `α`. If `K`
has two `A`-runs on the `A`-path, these are the labels between them; if it has one, there are
none. If `z ∈ K`, these are all labels of `α` outside `L_A`. -/
def S10W (K : Finset (TV ι)) : Finset ι :=
  Θ.A.toFinset.filter fun i ↦ TV.u i ∉ K ∧
    (∃ a ∈ Θ.A, Θ.A.idxOf a < Θ.A.idxOf i ∧ TV.u a ∈ K) ∧
    ∃ a ∈ Θ.A, Θ.A.idxOf i < Θ.A.idxOf a ∧ TV.u a ∈ K

/-- `K` has one `A`-run and does not contain `z` (Lemma 9.12 (b)). -/
def S10One (K : Finset (TV ι)) : Prop :=
  TV.z ∉ K ∧ ((∃ p ℓ k ℓ' h, Θ.ShapeTwo K p ℓ k ℓ' h) ∨ ∃ p ℓ, Θ.ShapeBB K p ℓ)

/-- `K` has two `A`-runs and does not contain `z` (Lemma 9.12 (b)). (`ShapeAA` alone does not
exclude `z ∈ K`: then the two parts of the `A`-run through `z` are two runs on the `A`-path.) -/
def S10Two (K : Finset (TV ι)) : Prop :=
  TV.z ∉ K ∧ ∃ p ℓ p' ℓ' k m, Θ.ShapeAA K p ℓ p' ℓ' k m

end TestGraph

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- The labels, including `r` or `x`, `y`, that neither belong to `L_A` nor stand between two
`A`-runs. For a test at a label this is the set `X` of Lemma 10.2 (c). -/
def S10X (Θ : TestGraph ι) (K : Finset (TV ι)) : Finset ι := T.labels \ (Θ.S10LA K ∪ Θ.S10W K)

/-- The shift `ω_i`: `0` at the labels `r` or `x`, `y`, and otherwise
`1 + R_i + s_B(i) + [i ∈ F]` modulo `2`. (In a test at a label `F` is empty.) -/
def S10shift (Θ : TestGraph ι) (S : Finset (TV ι)) (i : ι) : Bool :=
  decide (i ∈ Θ.A) && !((T.bitR i != decide (TV.v i ∈ S)) != decide (i ∈ Θ.F))

/-- `Θ` is a test at a label with bit `1` or a test at an edge whose ends are not `B`-adjacent. -/
def S10Test (Θ : TestGraph ι) : Prop :=
  (∃ d r, r ∈ T.α ∧ T.bitR r = true ∧ Θ = T.testR d r) ∨
    ∃ x ∈ T.α, ¬ T.BAdj x (cycNext T.α x) ∧ Θ = T.testE x

/-- A test that fails without conflict, with the sets `S` and `K` of Lemma 9.11. Only facts that are
used in Section 10 are listed; the hypotheses (H1)–(H4) are not among them. -/
structure S10Fail (Θ : TestGraph ι) (S K : Finset (TV ι)) : Prop where
  odd : Odd T.len
  five : 5 ≤ T.len
  test : T.S10Test Θ
  good : Θ.Good
  noconf : ¬ Θ.Conflict
  bar : Θ.Barrier S K

/-! ## The signed graph `H`

Its `A`-edges are given by `T.AAdj`, all positive, and its `B`-edges by `T.BAdj`; the `B`-edge `ij`
is negative (a break) if and only if `T.bitR i = T.bitR j`. -/

/-- The number `|∂X|` of edges of `H` with exactly one end in `X`. Every edge of `C_A` and of
`C_B` is given by its first label. -/
def S10bd (X : Finset ι) : ℕ :=
  (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ cycNext T.α i ∈ X)).card +
    (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ cycNext T.β i ∈ X)).card

/-- The number of neighbours of `i` in `X`. -/
noncomputable def S10deg (X : Finset ι) (i : ι) : ℕ :=
  open Classical in (X.filter fun j ↦ T.AAdj i j ∨ T.BAdj i j).card

/-- `X` induces a connected subgraph of `H`. -/
def S10Conn (X : Finset ι) : Prop :=
  ∀ L ⊆ X, L.Nonempty → (∀ i ∈ L, ∀ j ∈ X, T.AAdj i j ∨ T.BAdj i j → j ∈ L) → L = X

/-- What `D ≥ 5` gives by Lemma 9.2: `H` is simple and there is no nontrivial common interval. -/
structure S10Simple : Prop where
  odd : Odd T.len
  five : 5 ≤ T.len
  noCI : ¬ ∃ J, T.IsNontrivialCI J
  noAdj : T.NoCommonAdj

/-- **Definition 10.4**: tight sets. -/
structure S10Tight (X : Finset ι) : Prop where
  sub : X ⊆ T.labels
  two : 2 ≤ X.card
  compl : X.card + 2 ≤ T.len
  bd : T.S10bd X = 6

/-- `κ` gives bits for `X`: an edge inside `X` is negative if and only if its ends have different
bits. -/
def S10IsBits (X : Finset ι) (κ : ι → Bool) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, (T.AAdj i j → κ i = κ j) ∧
    (T.BAdj i j → (T.bitR i = T.bitR j ↔ κ i ≠ κ j))

/-- **Definition 10.4**: balanced sets. -/
def S10Balanced (X : Finset ι) : Prop := ∃ κ, T.S10IsBits X κ

/-- The switching of `H` with the bits `κ` puts all negative edges inside `X`: an edge that is not
inside `X` is negative in `H` if and only if its ends have different bits. -/
def S10PutsInside (κ : ι → Bool) (X : Finset ι) : Prop :=
  ∀ i j, ¬ (i ∈ X ∧ j ∈ X) → (T.AAdj i j → κ i = κ j) ∧
    (T.BAdj i j → (T.bitR i = T.bitR j ↔ κ i ≠ κ j))

/-! ## Shores -/

/-- Tight, balanced, at least three labels. -/
structure S10Base (X : Finset ι) : Prop extends T.S10Tight X where
  bal : T.S10Balanced X
  three : 3 ≤ X.card

/-- A balanced tight set with property (i) of Lemma 10.6 for the test at `r` in the direction `d`.
The number of `r` in its `A`-run `P` is `c + 1`, so it is odd if and only if `c` is even. -/
structure S10CoreR (d : Bool) (r : ι) (X : Finset ι) : Prop extends T.S10Base X where
  r_mem : r ∈ X
  nextB : cycNext T.β r ∈ X
  prevB : cycPrev T.β r ∈ X
  nextA : cycNext (dirRow d T.α) r ∈ X
  run : ∃ P, S10IsRun T.α X P ∧ r ∈ P ∧ Even P.card ∧
    ∃ c, Even c ∧ S10ArcPos (dirRow d T.α) P r c

/-- Property (iii) of Lemma 10.6. The label `p` of the paper is the next label after `v` in the
direction `d'`; `r` is the only neighbour of `v` in `X` along `B`. -/
def S10PropIII (d : Bool) (r : ι) (X : Finset ι) : Prop :=
  ∀ (d' : Bool) (v : ι), T.BAdj r v → T.bitR v = false → cycNext (dirRow d' T.α) v ∈ X →
    cycPrev (dirRow d' T.α) v ∉ X → (∀ q ∈ X, T.BAdj v q → q = r) →
    (Even (S10dist (dirRow d' T.α) v r) ↔ d' = d)

/-- A shore of the test at `r` in the direction `d`. -/
structure S10ShoreR (d : Bool) (r : ι) (X : Finset ι) : Prop extends T.S10CoreR d r X where
  propII : ¬ ∃ κ, T.S10PutsInside κ X
  propIII : T.S10PropIII d r X

/-- A shore of the test at the edge of `C_A` from `x` to the next label. -/
structure S10ShoreE (x : ι) (X : Finset ι) : Prop extends T.S10Base X where
  x_mem : x ∈ X
  y_mem : cycNext T.α x ∈ X
  propII : ∀ κ, T.S10PutsInside κ X → S10runs T.β X = 1 ∧ S10runs T.α X = 2 ∧
    S10IsRun T.α X {x, cycNext T.α x}

end Strip

end SignedPermutationSnarks
end GraphPuzzles
