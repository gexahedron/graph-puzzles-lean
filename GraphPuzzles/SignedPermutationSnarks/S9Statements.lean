module

public import GraphPuzzles.SignedPermutationSnarks.S9Defs

@[expose] public section

/-!
# Signed permutation snarks: matching tests (Section 9), statements

One `def …Statement : Prop` for every lemma and every reusable step of Section 9. Lemma numbers
and equation numbers are those of the paper. None of the statements uses (H2).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Needed from Section 7 -/

/-- From **Lemma 7.3 (b)**: the breaks outside the footprint of `I` are breaks of every standard
replacement of `I`. (Only this inequality is used.) -/
def S9NeedOutsideStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι) (I : Finset ι), Odd T.len →
    T.IsNontrivialCI I → T.FrontForm I U →
    (∀ r ∈ I, ∀ τ : ℤˣ, (T.outBreaks I).card ≤ (U.contract I r τ).breaks) ∧
    (Even I.card → (T.outBreaks I).card ≤ (U.erase I).breaks)

/-- **Lemma 7.7.** -/
def S9NeedNoConstantStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι) (I : Finset ι), T.H1 → T.H3 →
    T.IsNontrivialCI I → T.FrontForm I U → (U.restrict I).IsConstant → Even I.card

/-! ## The all-negative form -/

/-- **Lemma 9.4**: an edge of `C_B` is a break if and only if its labels have equal bits; and the
number of breaks counted along the closed walk `r, β_1, …, β_{n-1}, r`. -/
def S9BreakBitStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len →
    (∀ i ∈ T.α, (T.IsBreakAt (T.rkB i) ↔ T.bitR i = T.bitR (cycNext T.β i))) ∧
    ∀ r ∈ T.α, T.breaks = eqCount T.bitR (r :: labelsAfter T.β r ++ [r])

/-- **(52)**: the normalisation of the bits. -/
def S9NormaliseStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len →
    (T.labels.filter fun i ↦ T.bitR i = true).card % 2 = (T.len / 2) % 2

/-- The normalised bits do not depend on the cut form. -/
def S9BitSymStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → ∀ i ∈ T.α,
    (T.rotA 1).bitR i = T.bitR i ∧ (T.rotB (-1)).bitR i = T.bitR i ∧
    T.revA.bitR i = T.bitR i ∧ T.revB.bitR i = T.bitR i ∧ T.negRho.bitR i = T.bitR i

/-- **Lemma 9.3**, for each choice of the directions `d`, `d'` of the two rims. -/
def S9BalanceStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (d d' : Bool), Odd T.len → 3 ≤ T.len →
    (T.Closed 1 (-1) ↔ ∃ φ ψ, IsBalance (dirRow d T.α) (dirRow d' T.β) T.bitR φ ψ)

/-! ## Common intervals -/

/-- **Lemma 9.1 (a).** -/
def S9PrimitiveAStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (J : Finset ι), T.IsNontrivialCI J →
    ∃ I ⊆ J, T.IsPrimitiveCI I

/-- **Lemma 9.1 (b)**, for every front form `U` in which `I` is primitive. -/
def S9PrimitiveBStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι) (I : Finset ι), T.H1 → T.H3 → T.H4 →
    T.IsNontrivialCI I → T.FrontForm I U → (U.restrict I).IsPrimitive →
    ((Odd I.card ∧ ∀ r ∈ I, ∀ τ : ℤˣ, Odd ((U.restrict I).ratioClass τ).card →
        (U.contract I r τ).breaks = 1) ∨
      (Even I.card ∧ Even ((U.restrict I).ratioClass 1).card ∧ (U.erase I).breaks = 1)) ∧
    (T.outBreaks I).card ≤ 1

/-- **Lemma 9.2.** -/
def S9NoIntervalStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H3 → T.H4 → 5 ≤ T.breaks →
    (¬ ∃ J, T.IsNontrivialCI J) ∧ T.NoCommonAdj

/-- **(54)** and the remarks after it. The first two assertions hold for every `D`. -/
def S9ThreeBitsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len →
    T.breaksOfBit true + T.breaksOfBit false = T.breaks ∧
    (4 : ℤ) ∣ (T.breaksOfBit true : ℤ) - T.breaksOfBit false + 1 ∧
    (T.breaks = 3 → (T.breaksOfBit true = 1 ∨ T.breaksOfBit true = 3) ∧
      (3 ≤ T.len → ∃ r s, T.BAdj r s ∧ T.bitR r = true ∧ T.bitR s = true))

/-- **Lemma 9.5 (a).** -/
def S9ThreeAStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I P : Finset ι), T.H1 → T.H3 → T.H4 →
    T.breaks = 3 → T.IsNontrivialCI I → T.IsPosRun P → I ⊆ P → I = P ∧ Even I.card

/-- **Lemma 9.5 (b).** -/
def S9ThreeBStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (r s : ι) (I : Finset ι), T.H1 → T.H3 → T.H4 →
    T.breaks = 3 → T.BAdj r s → T.bitR r = true → T.bitR s = true →
    T.IsCommonInterval I → 2 ≤ I.card → r ∈ I ∨ s ∈ I

/-! ## The tests -/

/-- **(58)**, **(60)** and the choice of `E` and `F`. The row of `C_B`, read from `x`, is
`x, E, y, F reversed` or `x, F, y, E reversed`. -/
def S9ArcStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (x y : ι), Odd T.len → x ∈ T.α → y ∈ T.α →
    x ≠ y → ¬ T.BAdj x y →
    T.arcE x y ≠ [] ∧ T.arcF x y ≠ [] ∧
    (labelsAfter T.β x = T.arcE x y ++ y :: (T.arcF x y).reverse ∨
      labelsAfter T.β x = T.arcF x y ++ y :: (T.arcE x y).reverse) ∧
    Odd (eqCount T.bitR (x :: T.arcE x y ++ [y])) ∧
    Even (eqCount T.bitR (x :: T.arcF x y ++ [y])) ∧
    T.breaks = eqCount T.bitR (x :: T.arcE x y ++ [y]) +
      eqCount T.bitR (x :: T.arcF x y ++ [y]) ∧
    Even ((T.arcE x y).length + (T.bitR x).toNat + (T.bitR y).toNat) ∧
    Odd ((T.arcF x y).length + (T.bitR x).toNat + (T.bitR y).toNat)

/-- **(57)**, **(60)**, **(61)** and the parity facts used later: every test graph is good; there is
no conflict in a test at a label, and in a test at an edge there is one exactly in the case (60). -/
def S9TestGoodStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 5 ≤ T.len →
    (∀ d r, r ∈ T.α → T.bitR r = true → (T.testR d r).Good ∧ ¬ (T.testR d r).Conflict) ∧
    (∀ x ∈ T.α, ¬ T.BAdj x (cycNext T.α x) → (T.testE x).Good ∧
      ((T.testE x).Conflict ↔ (T.arcF x (cycNext T.α x)).length = 1 ∧ T.bitR x = false ∧
        T.bitR (cycNext T.α x) = false))

/-- Without conflict the number of vertices of `Θ - Q` is even, and `|Q|` is the number of
`1`-ends. -/
def S9EvenStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι), Θ.Good → ¬ Θ.Conflict →
    Θ.Q ⊆ Θ.verts ∧ Θ.Q.card = (if Θ.hasZ then 2 else 3) ∧ Even (Θ.verts \ Θ.Q).card

/-- **Lemma 9.6.** For the vertex at position `j` of its path, `p` is the sum of the bits `j`
and `j + 1`. -/
def S9MatchBitsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι) (f : TV ι → TV ι), Θ.Valid → ¬ Θ.Conflict →
    Θ.IsPM f →
    (∀ j < Θ.A.length, ¬ (Θ.bitA f j = true ∧ Θ.bitA f (j + 1) = true)) ∧
    (∀ j < Θ.E.length, ¬ (Θ.bitE f j = true ∧ Θ.bitE f (j + 1) = true)) ∧
    (∀ j < Θ.F.length, ¬ (Θ.bitF f j = true ∧ Θ.bitF f (j + 1) = true)) ∧
    (∀ i ∈ Θ.E, ((Θ.bitA f (Θ.A.idxOf i) != Θ.bitA f (Θ.A.idxOf i + 1)) !=
      (Θ.bitE f (Θ.E.idxOf i) != Θ.bitE f (Θ.E.idxOf i + 1))) = Θ.t i) ∧
    (∀ i ∈ Θ.F, ((Θ.bitA f (Θ.A.idxOf i) != Θ.bitA f (Θ.A.idxOf i + 1)) !=
      (Θ.bitF f (Θ.F.idxOf i) != Θ.bitF f (Θ.F.idxOf i + 1))) = Θ.t i) ∧
    (Θ.hasZ = true → Θ.bitA f 0 ≠ Θ.bitA f Θ.A.length)

/-- **Lemma 9.8.** -/
def S9TestRStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (d : Bool) (r : ι), Odd T.len → 5 ≤ T.len →
    r ∈ T.α → T.bitR r = true → (T.testR d r).Succeeds → T.Closed 1 (-1)

/-- **Lemma 9.10.** The hypothesis `D ≥ 5` of the paper is used only for `¬ BAdj`. -/
def S9TestEStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (x : ι), Odd T.len → 5 ≤ T.len →
    x ∈ T.α → ¬ T.BAdj x (cycNext T.α x) → (T.testE x).Succeeds → T.Closed 1 (-1)

/-- **Lemmas 9.8 and 9.10** for the tests of `(G, σ)`. -/
def S9TestFlowStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι), T.H1 → T.H3 → T.H4 →
    T.IsTest Θ → Θ.Succeeds → T.Closed 1 (-1)

/-! ## Failed tests: the steps of the proof of Lemma 9.11 -/

/-- *Counting* and *No leaves*: a maximal Tutte set, with `Q` added. -/
def S9TutteStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι), Θ.Valid → Θ.Q ⊆ Θ.verts →
    Even (Θ.verts \ Θ.Q).card → ¬ Θ.HasPM →
    ∃ S, Θ.Q ⊆ S ∧ S ⊆ Θ.verts ∧
      S.card + 2 ≤ ((Θ.comps S).filter fun K ↦ Odd K.card).card + Θ.Q.card ∧
      ∀ K ∈ Θ.comps S, Odd K.card → 1 < K.card → ∀ x ∈ K, 2 ≤ Θ.degIn K x

/-- *Counting*: weighted degrees. The first part gives the parity of `c(K)`, the second is the
formula for the sum of all costs. -/
def S9CountStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι), Θ.Valid →
    (∀ K ⊆ Θ.verts, Θ.cost K + 2 * Θ.wIn K + (if TV.z ∈ K then 2 else 0) = 4 * K.card) ∧
    (∀ S ⊆ Θ.verts, ∑ K ∈ Θ.comps S, Θ.cost K + 2 * Θ.endsIn S + 2 * Θ.wIn S +
      (if TV.z ∈ S then 2 else 0) = 4 * S.card + 4) ∧
    ∀ S, Θ.endsIn S = (Θ.ones.filter fun x ↦ decide (x ∈ S)).length + Θ.zerosIn S

/-- **(64)**. It holds for every set `K` of vertices, because `numRunsA K = 0` if `K` contains
the circuit `Z`. -/
def S9CostStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι), Θ.Valid → ∀ K ⊆ Θ.verts,
    Θ.cost K = 2 * Θ.numRunsA K + 2 * TestGraph.numRuns .v Θ.E K +
      2 * TestGraph.numRuns .v Θ.F K + 2 * Θ.spokeCut K

/-- *The cost of a component*: the lower bounds. -/
def S9CostBoundStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι), Θ.Good → ∀ K ⊆ Θ.verts, K.Nonempty →
    K ≠ {TV.z} → 4 ≤ Θ.cost K ∧
      (Θ.ContainsZ K → ¬ Θ.Conflict → Disjoint K Θ.Q → 6 ≤ Θ.cost K)

/-- The labels at the positions `p, …, p + ℓ - 1` of `A` and at the positions `q, …, q + ℓ - 1` of
`E` or of `F` are the same, `ℓ ≥ 2`, and none of their path vertices is in `X`. -/
def TestGraph.CommonBlock {ι : Type} [DecidableEq ι] (Θ : TestGraph ι) (X : Finset (TV ι)) :
    Prop :=
  ∃ G p q ℓ, (G = Θ.E ∨ G = Θ.F) ∧ 2 ≤ ℓ ∧ p + ℓ ≤ Θ.A.length ∧ q + ℓ ≤ G.length ∧
    ((Θ.A.drop p).take ℓ).toFinset = ((G.drop q).take ℓ).toFinset ∧
    ∀ i ∈ (Θ.A.drop p).take ℓ, TV.u i ∉ X ∧ TV.v i ∉ X

/-- *No leaves* (second part) and *Components of cost 4* (first part): a component with more than
one vertex and without leaves contains vertices `u_i` and `v_i`; if it has cost `4` and does not
contain `z`, its two runs form a common block of `A` and of `E` or `F` that avoids `S`. -/
def S9BigCompStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι), Θ.Valid → ∀ S K : Finset (TV ι),
    Θ.IsComp S K → 1 < K.card → (∀ x ∈ K, 2 ≤ Θ.degIn K x) → ¬ Θ.ContainsZ K →
    (∃ i, TV.u i ∈ K) ∧ (∃ i, TV.v i ∈ K) ∧
      (Θ.cost K = 4 → TV.z ∉ K → Θ.CommonBlock S)

/-- *Components of cost 4* (second part): in a test of `(G, σ)` there is no such block that
avoids `Q`. -/
def S9NoBlockStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι), T.H1 → T.H3 → T.H4 →
    T.IsTest Θ → ¬ Θ.CommonBlock Θ.Q

/-- *There is a component with more than one vertex*: no set `S` with `z ∉ S`, `Q ⊆ S` and
`a(S) + w(S) ≤ 1` meets every edge of the test graph. -/
def S9NotAllSingleStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι), T.H1 → T.H3 → T.H4 →
    T.IsTest Θ → ¬ Θ.Conflict → ∀ S ⊆ Θ.verts, Θ.Q ⊆ S → TV.z ∉ S →
    Θ.zerosIn S + Θ.wIn S ≤ 1 → ∃ x ∈ Θ.verts \ S, ∃ y ∈ Θ.verts \ S, Θ.Adj x y

/-- **Lemma 9.11.** Parts (a)–(e) are `Barrier`, the last assertion is (f). -/
def S9FailedStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (Θ : TestGraph ι), T.H1 → T.H3 → T.H4 →
    T.IsTest Θ → ¬ Θ.Conflict → ¬ Θ.HasPM →
    ∃ S K, Θ.Barrier S K ∧ (Θ.hasZ = true → 2 ≤ Θ.E.length)

/-! ## The runs of `K` -/

/-- **Lemma 9.12.** -/
def S9RunsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι) (S K : Finset (TV ι)), Θ.Good →
    Θ.Barrier S K →
    (TV.z ∈ K → ∃ p q k ℓ, Θ.ShapeZ K p q k ℓ) ∧
    (TV.z ∉ K → (∃ p ℓ k ℓ' h, Θ.ShapeTwo K p ℓ k ℓ' h) ∨ (∃ p ℓ, Θ.ShapeBB K p ℓ) ∨
      ∃ p ℓ p' ℓ' k m, Θ.ShapeAA K p ℓ p' ℓ' k m)

/-- **Lemma 9.13.** The paper's rank of the label at position `j` is `j + 1`. -/
def S9RankStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (Θ : TestGraph ι) (S K : Finset (TV ι)), Θ.Good →
    Θ.Barrier S K →
    (∀ p q k ℓ, Θ.ShapeZ K p q k ℓ → Odd (q - p) ∧
      ∀ j i, Θ.A[j]? = some i → TV.u i ∉ K → (TV.u i ∈ S ↔ Odd (j + 1 + p))) ∧
    (TV.z ∉ K →
      (∀ i, Θ.A.head? = some i → TV.u i ∈ S) ∧
      (∀ p ℓ, TestGraph.OneRun .u Θ.A K p ℓ → Odd ℓ →
        ∀ j i, Θ.A[j]? = some i → TV.u i ∉ K → (TV.u i ∈ S ↔ Odd (j + 1))) ∧
      (∀ p ℓ p' ℓ', TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ' → Odd ℓ → Odd ℓ' →
        ∀ j i, Θ.A[j]? = some i → TV.u i ∉ K → (TV.u i ∈ S ↔ Odd (j + 1))) ∧
      ∀ p ℓ p' ℓ', TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ' → Even ℓ → Even ℓ' →
        ∀ j i, Θ.A[j]? = some i → TV.u i ∉ K →
          (TV.u i ∈ S ↔ if p + ℓ ≤ j ∧ j < p' then Even (j + 1) else Odd (j + 1)))

end SignedPermutationSnarks
end GraphPuzzles
