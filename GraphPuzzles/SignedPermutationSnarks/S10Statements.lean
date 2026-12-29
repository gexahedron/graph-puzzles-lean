module

public import GraphPuzzles.SignedPermutationSnarks.S10Defs

@[expose] public section

/-!
# Signed permutation snarks: shores of failed tests (Section 10), statements

One `def …Statement : Prop` for every lemma and every reusable step of Section 10. Lemma numbers
are those of the paper. The statements that carry (H1), (H3), (H4) are `S10OpenStatement`,
`S10TransStatement`, `S10SetsStatement` and `S10ShoreStatement`; none of them uses (H2). Proposition
10.3 is `ThreeStatement` in `StatementsInduction.lean`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Cyclic orders given by lists -/

/-- (77) for one rim, and the remarks around it: the number of edges of the circuit `l` that leave
`X` is twice the number of runs; `X` and its complement have the same number of runs; the arcs are
the sets with one run. -/
def S10CrossStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (l : List ι) (X : Finset ι), l.Nodup → X ⊆ l.toFinset →
    (l.toFinset.filter fun i ↦ ¬ (i ∈ X ↔ cycNext l i ∈ X)).card = 2 * S10runs l X ∧
    S10runs l (l.toFinset \ X) = S10runs l X ∧
    (X.Nonempty → X ≠ l.toFinset → 1 ≤ S10runs l X ∧ (S10runs l X = 1 ↔ Strip.IsCycArc l X) ∧
      (Strip.IsCycArc l X ↔ Strip.IsCycArc l (l.toFinset \ X)))

/-- Reversing the direction. -/
def S10RevStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (l : List ι), l.Nodup →
    (∀ i ∈ l, cycNext l.reverse i = cycPrev l i ∧ cycPrev l.reverse i = cycNext l i ∧
      cycNext l i ∈ l ∧ cycPrev l i ∈ l ∧ cycPrev l (cycNext l i) = i ∧
      cycNext l (cycPrev l i) = i) ∧
    (∀ P, Strip.IsCycArc l.reverse P ↔ Strip.IsCycArc l P) ∧
    (∀ X P, S10IsRun l.reverse X P ↔ S10IsRun l X P) ∧
    ∀ i j, Strip.CycAdj l i j ↔ i ∈ l ∧ i ≠ j ∧ (j = cycNext l i ∨ j = cycPrev l i)

/-- Two disjoint arcs that are not joined by an edge are the two runs of their union. An arc is its
own only run. -/
def S10TwoArcsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (l : List ι) (P P' : Finset ι), l.Nodup → Strip.IsCycArc l P →
    (S10IsRun l P P ∧ ∀ P₁, S10IsRun l P P₁ → P₁ = P) ∧
    (Strip.IsCycArc l P' → Disjoint P P' → (∀ i ∈ P, cycNext l i ∉ P' ∧ cycPrev l i ∉ P') →
      S10runs l (P ∪ P') = 2 ∧ S10IsRun l (P ∪ P') P ∧ S10IsRun l (P ∪ P') P' ∧
        ∀ P₁, S10IsRun l (P ∪ P') P₁ → P₁ = P ∨ P₁ = P')

/-- Deleting a label from an arc and adding a label to an arc. -/
def S10EraseArcStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (l : List ι) (P : Finset ι) (h : ι), l.Nodup → Strip.IsCycArc l P →
    h ∈ l →
    (h ∈ P → 2 ≤ P.card → Strip.IsCycArc l (P.erase h) ∨
      (cycNext l h ∈ P.erase h ∧ cycPrev l h ∈ P.erase h ∧ S10runs l (P.erase h) = 2)) ∧
    (h ∉ P → P.card + 2 ≤ l.length → Strip.IsCycArc l (insert h P) ∨
      (cycNext l h ∉ P ∧ cycPrev l h ∉ P ∧ S10runs l (insert h P) = 2))

/-- Positions on an arc: existence, uniqueness, the opposite direction. -/
def S10ArcPosStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (l : List ι) (P : Finset ι) (r : ι), l.Nodup → Strip.IsCycArc l P →
    (r ∈ P → ∃ c, S10ArcPos l P r c) ∧
    (∀ c c', S10ArcPos l P r c → S10ArcPos l P r c' → c = c') ∧
    ∀ c, S10ArcPos l P r c → r ∈ P ∧ S10ArcPos l.reverse P r (P.card - 1 - c)

/-- *Property (iii)*, `v` in the run of `r`: if `v` is the first label of the run `P` in the
direction `d'`, then the parity of the number of `r` counted from `v` tells whether `d'` is the
direction `d` in which `r` has an odd number in `P`. -/
def S10FirstStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (l : List ι) (X P : Finset ι) (d d' : Bool) (v r : ι) (c : ℕ),
    l.Nodup → S10IsRun l X P → Even P.card → Even c → S10ArcPos (dirRow d l) P r c → v ∈ P →
    cycPrev (dirRow d' l) v ∉ X → (Even (S10dist (dirRow d' l) v r) ↔ d' = d)

/-! ## Failed tests -/

/-- A failed test of `(G, σ)` without conflict gives the situation `S10Fail`. -/
def S10OpenStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι), T.H1 → T.H3 → T.H4 →
    T.IsTest Θ → ¬ Θ.Conflict → ¬ Θ.HasPM →
    ∃ S K, T.S10Fail Θ S K ∧ (TV.z ∈ K → ∃ p q k ℓ, Θ.ShapeZ K p q k ℓ) ∧
      (TV.z ∉ K → Θ.S10One K ∨ Θ.S10Two K)

/-- **Lemma 10.1.** The positions between the two `A`-runs are the labels of `S10W K`. -/
def S10ShiftStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι)),
    T.S10Fail Θ S K →
    (∀ i i', T.BAdj i i' → i ∉ Θ.S10LB K → i' ∉ Θ.S10LB K →
      (T.bitR i = T.bitR i' ↔ T.S10shift Θ S i ≠ T.S10shift Θ S i')) ∧
    (∀ i ∈ Θ.A, i ∉ Θ.S10LA K → i ∉ Θ.S10LB K →
      (T.S10shift Θ S i = true ↔
        Odd (Θ.A.idxOf i + 1 + if TV.u i ∈ S then 1 else 0))) ∧
    (TV.z ∉ K → ∀ i ∈ T.α, i ∉ Θ.S10LA K → i ∉ Θ.S10LB K →
      (∀ p ℓ, TestGraph.OneRun .u Θ.A K p ℓ → Odd ℓ → T.S10shift Θ S i = false) ∧
      (∀ p ℓ p' ℓ', TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ' → Odd ℓ → Odd ℓ' →
        T.S10shift Θ S i = false) ∧
      ∀ p ℓ p' ℓ', TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ' → Even ℓ → Even ℓ' →
        (T.S10shift Θ S i = true ↔ i ∈ Θ.S10W K)) ∧
    (TV.z ∈ K → ∀ i ∈ Θ.A, ∀ i' ∈ Θ.A, i ∉ Θ.S10LA K → i ∉ Θ.S10LB K → i' ∉ Θ.S10LA K →
      i' ∉ Θ.S10LB K → T.S10shift Θ S i = T.S10shift Θ S i')

/-- The positions of the labels of the `A`-runs, translated into arcs of `C_A`. -/
def S10AGeoStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι)),
    T.S10Fail Θ S K →
    (∀ p ℓ, TestGraph.OneRun .u Θ.A K p ℓ →
      Θ.S10W K = ∅ ∧ Strip.IsCycArc T.α (Θ.S10LA K) ∧ (Θ.S10LA K).card = ℓ ∧
      T.S10X Θ K = T.labels \ Θ.S10LA K ∧ Strip.IsCycArc T.α (T.S10X Θ K)) ∧
    (∀ p ℓ p' ℓ', TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ' →
      (Θ.S10LA K).card = ℓ + ℓ' ∧ (Θ.S10W K).card = p' - (p + ℓ)) ∧
    ((∃ p ℓ p' ℓ', TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ') ∨
        (∃ p q k ℓ, Θ.ShapeZ K p q k ℓ) →
      Strip.IsCycArc T.α (Θ.S10W K) ∧ Strip.IsCycArc T.α (T.S10X Θ K) ∧
      Disjoint (T.S10X Θ K) (Θ.S10W K) ∧ T.labels \ Θ.S10LA K = T.S10X Θ K ∪ Θ.S10W K ∧
      S10runs T.α (T.labels \ Θ.S10LA K) = 2 ∧
      S10IsRun T.α (T.labels \ Θ.S10LA K) (T.S10X Θ K) ∧
      S10IsRun T.α (T.labels \ Θ.S10LA K) (Θ.S10W K)) ∧
    ∀ x ∈ T.α, Θ = T.testE x → (∃ p q k ℓ, Θ.ShapeZ K p q k ℓ) →
      T.S10X Θ K = {x, cycNext T.α x}

/-- The positions of the labels of the `B`-runs, translated into arcs of `C_B`; the
labels `r` or `x`, `y` and, in a test at `r`, the neighbours of `r` along `B` (80). -/
def S10BGeoStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι)),
    T.S10Fail Θ S K →
    (∀ k m, TestGraph.OneRun .v Θ.E K k m → TestGraph.NoRun .v Θ.F K →
      Strip.IsCycArc T.β (Θ.S10LB K) ∧ (Θ.S10LB K).card = m) ∧
    ((∃ p ℓ, Θ.ShapeBB K p ℓ) → S10runs T.β (Θ.S10LB K) = 2 ∧ 3 ≤ (Θ.S10LB K).card) ∧
    (∀ d, ∀ r ∈ T.α, Θ = T.testR d r → r ∉ Θ.S10LA K ∧ r ∉ Θ.S10LB K ∧
      cycNext T.β r ∉ Θ.S10LB K ∧ cycPrev T.β r ∉ Θ.S10LB K) ∧
    ∀ x ∈ T.α, Θ = T.testE x → x ∉ Θ.S10LA K ∧ x ∉ Θ.S10LB K ∧
      cycNext T.α x ∉ Θ.S10LA K ∧ cycNext T.α x ∉ Θ.S10LB K

/-- **Lemma 10.2 (a), (b)**, and `α₁ ∉ L_A`; in a test at an edge also `α_{n-2} ∉ L_A`. -/
def S10ArcsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι)),
    T.S10Fail Θ S K → TV.z ∉ K →
    (∀ i, Θ.A.head? = some i → i ∉ Θ.S10LA K) ∧
    (Θ.hasZ = true → ∀ i, Θ.A.getLast? = some i → i ∉ Θ.S10LA K) ∧
    (∀ p ℓ, TestGraph.OneRun .u Θ.A K p ℓ → Odd ℓ → Odd p) ∧
    ∀ p ℓ p' ℓ', TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ' → (Even ℓ ↔ Even ℓ') →
      Odd p ∧ Odd (p' - (p + ℓ))

/-- **Lemma 10.2 (c).** -/
def S10ArcsRStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (d : Bool) (r : ι) (S K : Finset (TV ι)),
    r ∈ T.α → T.S10Fail (T.testR d r) S K →
    (T.testR d r).S10One K ∨ (T.testR d r).S10Two K →
    Strip.IsCycArc T.α (T.S10X (T.testR d r) K) ∧ r ∈ T.S10X (T.testR d r) K ∧
      cycNext (dirRow d T.α) r ∈ T.S10X (T.testR d r) K ∧
      Even (T.S10X (T.testR d r) K).card ∧
      ∃ c, Even c ∧ S10ArcPos (dirRow d T.α) (T.S10X (T.testR d r) K) r c

/-- The parity count used twice (Proposition 10.3, two even `A`-runs; Lemma 10.6, Case 3 (ii)): if
`K` has two `A`-runs and `κ` gives bits for `I = L_A = L_B`, then the `A`-runs are odd and `κ` is
constant on `I`. -/
def S10ParityStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι))
    (κ : ι → Bool) (p ℓ p' ℓ' k m : ℕ), T.S10Fail Θ S K → TV.z ∉ K → Θ.ShapeAA K p ℓ p' ℓ' k m →
    T.S10IsBits (Θ.S10LB K) κ →
    Odd ℓ ∧ ∀ i ∈ Θ.S10LB K, ∀ j ∈ Θ.S10LB K, κ i = κ j

/-! ## Three breaks -/

/-- *The set `W`* in the proof of Proposition 10.3. (It is `{s}` if the `A`-runs are odd, and
`S10W K` if they are even.) The number of breaks is not used. -/
def S10ThreeWStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (d : Bool) (r s : ι) (S K : Finset (TV ι)),
    T.S10Fail (T.testR d r) S K → (T.testR d r).S10One K ∨ (T.testR d r).S10Two K →
    T.BAdj r s → T.bitR r = true → T.bitR s = true →
    Strip.IsCycArc T.β ((T.testR d r).S10LB K) ∧ 2 ≤ ((T.testR d r).S10LB K).card ∧
    ∃ W, T.labels = T.S10X (T.testR d r) K ∪ W ∪ (T.testR d r).S10LB K ∧
      Disjoint (T.S10X (T.testR d r) K) W ∧
      Disjoint (T.S10X (T.testR d r) K) ((T.testR d r).S10LB K) ∧
      Disjoint W ((T.testR d r).S10LB K) ∧ s ∈ W ∧ Odd W.card ∧ Strip.IsCycArc T.α W ∧
      (∀ i ∈ T.α, i ∉ (T.testR d r).S10LB K →
        (T.S10shift (T.testR d r) S i = true ↔ i ∈ W)) ∧
      (W = {s} ∨ ∃ i ∈ (T.testR d r).S10LB K, ∃ j ∈ (T.testR d r).S10LB K, T.BAdj i j ∧
        T.bitR i = T.bitR j)

/-- *Transitions*: the alternative (A), (B) in the proof of Proposition 10.3, for sets `X`, `W`, `I`
with the properties found before. -/
def S10TransStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (X W I : Finset ι) (r s : ι), T.H1 → T.H3 → T.H4 →
    T.breaks = 3 → T.BAdj r s → T.bitR r = true → T.bitR s = true →
    T.labels = X ∪ W ∪ I → Disjoint X W → Disjoint X I → Disjoint W I → r ∈ X → s ∈ W →
    Strip.IsCycArc T.β I → 2 ≤ I.card → Strip.IsCycArc T.α X → Even X.card →
    Strip.IsCycArc T.α W → Odd W.card →
    cycNext T.β r ∉ I → cycPrev T.β r ∉ I →
    (∀ i j, T.BAdj i j → i ∉ I → j ∉ I → (T.bitR i = T.bitR j ↔ ¬ (i ∈ W ↔ j ∈ W))) →
    (W = {s} ∨ ∃ i ∈ I, ∃ j ∈ I, T.BAdj i j ∧ T.bitR i = T.bitR j) →
    T.IsPosRun X ∨
      ((∀ q, T.BAdj s q → T.bitR q = true) ∧ ∀ q, T.BAdj r q → q ≠ s → T.bitR q = false)

/-- *The cases `d₁ = 1` and `d₁ = 3`*: facts on breaks and positive runs. -/
def S10BitRunStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 5 ≤ T.len →
    (∀ P P' r, T.IsPosRun P → T.IsPosRun P' → r ∈ P → r ∈ P' → P = P') ∧
    (T.breaksOfBit true = 1 → ∀ r s q, T.BAdj r s → T.BAdj s q → T.bitR r = true →
      T.bitR s = true → T.bitR q = true → q = r) ∧
    (T.breaksOfBit false = 0 → ∀ P, T.IsPosRun P → Odd P.card)

/-! ## Tight sets and balanced sets -/

/-- **(77)**. -/
def S10BdStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (X : Finset ι), X ⊆ T.labels →
    T.S10bd X = 2 * S10runs T.α X + 2 * S10runs T.β X ∧
    T.S10bd (T.labels \ X) = T.S10bd X

/-- Counting breaks: if every break leaves `X` or lies at one of the labels of `Y`, there are at
most `2 · (number of B-runs of X) + 2 |Y|` breaks. (Used with `Y = ∅` and `Y = {h}`.) -/
def S10BreakBoundStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (X Y : Finset ι), Odd T.len → 5 ≤ T.len →
    X ⊆ T.labels →
    (∀ i j, T.BAdj i j → T.bitR i = T.bitR j → ¬ (i ∈ X ↔ j ∈ X) ∨ i ∈ Y ∨ j ∈ Y) →
    T.breaks ≤ 2 * S10runs T.β X + 2 * Y.card

/-- **Lemma 10.5** for a display without nontrivial common intervals. -/
def S10TightStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S10Simple →
    (∀ X ⊆ T.labels, X.Nonempty → X ≠ T.labels → 4 ≤ T.S10bd X ∧
      (2 ≤ X.card → X.card + 2 ≤ T.len → 6 ≤ T.S10bd X)) ∧
    (∀ X, T.S10Tight X →
      ((S10runs T.α X = 1 ∧ S10runs T.β X = 2) ∨ (S10runs T.α X = 2 ∧ S10runs T.β X = 1)) ∧
      T.S10Conn X ∧ (3 ≤ X.card → ∀ i ∈ X, 2 ≤ T.S10deg X i)) ∧
    ∀ X κ κ', T.S10Conn X → T.S10IsBits X κ → T.S10IsBits X κ' →
      (∀ i ∈ X, κ' i = κ i) ∨ ∀ i ∈ X, κ' i = !κ i

/-- **Lemma 10.5.** -/
def S10SetsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H3 → T.H4 → 5 ≤ T.breaks →
    (∀ X ⊆ T.labels, X.Nonempty → X ≠ T.labels → 4 ≤ T.S10bd X ∧
      (2 ≤ X.card → X.card + 2 ≤ T.len → 6 ≤ T.S10bd X)) ∧
    (∀ X, T.S10Tight X →
      ((S10runs T.α X = 1 ∧ S10runs T.β X = 2) ∨ (S10runs T.α X = 2 ∧ S10runs T.β X = 1)) ∧
      T.S10Conn X ∧ (3 ≤ X.card → ∀ i ∈ X, 2 ≤ T.S10deg X i)) ∧
    ∀ X κ κ', T.S10Conn X → T.S10IsBits X κ → T.S10IsBits X κ' →
      (∀ i ∈ X, κ' i = κ i) ∨ ∀ i ∈ X, κ' i = !κ i

/-! ## Shores: the cases of the proof of Lemma 10.6 -/

/-- *Case 1*: a conflict in the test at an edge. -/
def S10Case1Statement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (x : ι), T.S10Simple → x ∈ T.α →
    (T.testE x).Conflict →
    T.S10ShoreE x ({x, cycNext T.α x} ∪ (T.testE x).F.toFinset)

/-- *Case 2*: `z ∈ K`. -/
def S10Case2Statement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (x : ι) (S K : Finset (TV ι)), x ∈ T.α →
    T.S10Fail (T.testE x) S K → (∃ p q k ℓ, (T.testE x).ShapeZ K p q k ℓ) →
    T.S10ShoreE x (T.labels \ (T.testE x).S10LB K)

/-- *Case 3*, the set `T` and property (i): two `A`-runs. -/
def S10Case3Statement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι)),
    T.S10Fail Θ S K → Θ.S10Two K →
    T.S10Base (T.labels \ Θ.S10LB K) ∧
    (∀ d, ∀ r ∈ T.α, Θ = T.testR d r → T.S10CoreR d r (T.labels \ Θ.S10LB K)) ∧
    ∀ x ∈ T.α, Θ = T.testE x →
      x ∈ T.labels \ Θ.S10LB K ∧ cycNext T.α x ∈ T.labels \ Θ.S10LB K

/-- *Case 3*, property (ii). -/
def S10Case3IIStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι)),
    5 ≤ T.breaks → T.S10Fail Θ S K → Θ.S10Two K →
    ¬ ∃ κ, T.S10PutsInside κ (T.labels \ Θ.S10LB K)

/-- *Case 3*, property (iii). -/
def S10Case3IIIStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (d : Bool) (r : ι) (S K : Finset (TV ι)),
    r ∈ T.α → T.bitR r = true → T.S10Fail (T.testR d r) S K → (T.testR d r).S10Two K →
    T.S10PropIII d r (T.labels \ (T.testR d r).S10LB K)

/-- *Case 4*, (4a)–(4c) and **(83)**: one `A`-run, with the label set `J = L_A`. -/
def S10Case4JStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι)),
    T.S10Simple → T.S10Fail Θ S K → Θ.S10One K →
    Strip.IsCycArc T.α (Θ.S10LA K) ∧ 3 ≤ (Θ.S10LA K).card ∧ (Θ.S10LA K).card + 2 ≤ T.len ∧
    S10runs T.β (Θ.S10LA K) = 2 ∧
    (Θ.S10LB K = Θ.S10LA K ∨
      (∃ h, h ∈ T.α ∧ h ∉ Θ.S10LA K ∧ Θ.S10LB K = insert h (Θ.S10LA K) ∧
        Strip.IsCycArc T.β (Θ.S10LB K) ∧ cycNext T.β h ∈ Θ.S10LA K ∧ cycPrev T.β h ∈ Θ.S10LA K) ∨
      ∃ h, h ∈ T.α ∧ h ∉ Θ.S10LB K ∧ Θ.S10LA K = insert h (Θ.S10LB K) ∧
        Strip.IsCycArc T.β (Θ.S10LB K) ∧ 2 ≤ (Θ.S10LB K).card ∧
        cycNext T.α h ∈ Θ.S10LB K ∧ cycPrev T.α h ∈ Θ.S10LB K)

/-- *The set `T` in Case 4, except for a test at a label with (4c)*. -/
def S10Case4Statement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι) (S K : Finset (TV ι)),
    T.S10Simple → 5 ≤ T.breaks → T.S10Fail Θ S K → Θ.S10One K →
    (∀ d, ∀ r ∈ T.α, Θ = T.testR d r → Θ.S10LA K ⊆ Θ.S10LB K →
      T.S10ShoreR d r (T.labels \ Θ.S10LA K)) ∧
    ∀ x ∈ T.α, Θ = T.testE x → T.S10ShoreE x (T.labels \ Θ.S10LA K)

/-- *The set `T` for a test at `r` with (4c)*. -/
def S10Case4CStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (d : Bool) (r : ι) (S K : Finset (TV ι)),
    T.S10Simple → 5 ≤ T.breaks → r ∈ T.α → T.S10Fail (T.testR d r) S K →
    (T.testR d r).S10One K → ¬ (T.testR d r).S10LA K ⊆ (T.testR d r).S10LB K →
    T.S10ShoreR d r (T.labels \ (T.testR d r).S10LB K)

/-- **Lemma 10.6.** A failed test of `(G, σ)`, with or without conflict, has a shore. -/
def S10ShoreStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H3 → T.H4 → 5 ≤ T.breaks →
    (∀ d, ∀ r ∈ T.α, T.bitR r = true → ¬ (T.testR d r).Succeeds → ∃ X, T.S10ShoreR d r X) ∧
    ∀ x ∈ T.α, ¬ (T.testE x).Succeeds → ∃ X, T.S10ShoreE x X

end SignedPermutationSnarks
end GraphPuzzles
