module

public import GraphPuzzles.SignedPermutationSnarks.S7Defs

@[expose] public section

/-!
# Signed permutation snarks: statements of Section 7

`T.SameDisplay U` says that `U` is a cut form of the signed display of `T`. A nontrivial common
interval `I` is studied in any cut form in which it is a block. Ranks are counted from `0`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Cut forms (Lemma 7.1 and the paragraph after it) -/

/-- Notions that do not depend on the cut form. -/
def S7SameStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι), T.SameDisplay U →
    U.SameDisplay T ∧ (∀ V, U.SameDisplay V → T.SameDisplay V) ∧ U.len = T.len ∧
    U.labels = T.labels ∧ (U.Closed 1 (-1) ↔ T.Closed 1 (-1)) ∧ U.breaks = T.breaks ∧
    (∀ J, U.IsCommonInterval J ↔ T.IsCommonInterval J) ∧ (U.NoCommonAdj ↔ T.NoCommonAdj)

/-- The moves (M1)–(M4) of Section 8, which are iterated forms of Lemma 7.1 (b)–(d), and the
move of both closing edges. -/
def S7MovesStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι),
    (∀ U : Strip ι, (U.α ~r T.α ∨ U.α ~r T.α.reverse) → U.β = T.β →
      (∀ i ∈ T.α, U.ρ i = T.ρ i) → T.SameDisplay U) ∧
    (∀ U : Strip ι, U.α = T.α → U.β = T.β.reverse → (∀ i ∈ T.α, U.ρ i = T.ρ i) →
      T.SameDisplay U) ∧
    (∀ (U : Strip ι) (B B' : List ι), U.α = T.α → T.β = B ++ B' → U.β = B' ++ B →
      (∀ i ∈ B, U.ρ i = -T.ρ i) → (∀ i ∈ B', U.ρ i = T.ρ i) → T.SameDisplay U) ∧
    (∀ U : Strip ι, U.α = T.α → U.β = T.β → (∀ i ∈ T.α, U.ρ i = -T.ρ i) → T.SameDisplay U) ∧
    (∀ p q, q ≤ T.len → T.shiftPN p q = T.cutAt p q ∧ T.SameDisplay (T.cutAt p q))

/-- Common intervals and blocks of cut forms. -/
def S7BlockStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (J : Finset ι),
    (∀ U : Strip ι, T.SameDisplay U → U.IsBlock J → J.card < T.len → T.IsCommonInterval J) ∧
    (∀ p q, T.IsBlockAt J p q → (T.cutAt p q).IsBlockAt J 0 0 ∧ T.FrontForm J (T.cutAt p q)) ∧
    (T.IsCommonInterval J → T.IsCommonInterval (T.labels \ J) ∧
      ∃ p q, p < T.len ∧ q < T.len ∧ T.FrontForm J (T.cutAt p q))

/-- The strip of a common interval is determined by the display up to reversals of the rows and
a common sign of the ratios. -/
def S7RatioStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι) (J : Finset ι), T.SameDisplay U →
    T.IsBlock J → U.IsBlock J → J.card < T.len →
    (∃ s : ℤˣ, ∀ i ∈ J, U.ρ i = s * T.ρ i) ∧
    ((U.restrict J).α = (T.restrict J).α ∨ (U.restrict J).α = (T.restrict J).α.reverse) ∧
    ((U.restrict J).β = (T.restrict J).β ∨ (U.restrict J).β = (T.restrict J).β.reverse) ∧
    ((U.restrict J).IsPrimitive ↔ (T.restrict J).IsPrimitive) ∧
    ((U.restrict J).IsConstant ↔ (T.restrict J).IsConstant)

/-- Doubly odd intervals, read from any cut form in which the interval is a block. -/
def S7DoublyOddStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι) (J : Finset ι), T.SameDisplay U → U.IsBlock J →
    2 ≤ J.card → J.card + 2 ≤ T.len →
    (T.DoublyOdd J ↔
      Odd ((U.restrict J).ratioClass 1).card ∧ Odd ((U.restrict J).ratioClass (-1)).card)

/-- A standard replacement read from any cut form is a cut form of a standard replacement in the
sense of `Strip.IsReplacement`; so (H3) applies to it. -/
def S7ReplStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U U' : Strip ι) (I : Finset ι), T.SameDisplay U →
    U.IsBlock I → 2 ≤ I.card → I.card + 2 ≤ T.len → U.StdRepl I U' →
    (∃ V, T.IsReplacement V ∧ V.SameDisplay U') ∧ (T.H3 → U'.breaks = 1)

/-- The standing hypotheses do not depend on the cut form. -/
def S7HypStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι), T.SameDisplay U →
    (T.H1 → U.H1) ∧ (T.H2 → U.H2) ∧ (T.H3 → U.H3) ∧ (T.H4 → U.H4) ∧
    (∀ J, T.DoublyOdd J → U.DoublyOdd J)

/-! ## Standard replacements (Lemma 7.3) -/

/-- **Lemma 7.3 (a).** -/
def S7StandardAStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T T' : Strip ι) (I : Finset ι), T.IsBlock I → I.card < T.len →
    T.StdRepl I T' → T'.Closed 1 (-1) → T.Closed 1 (-1)

/-- **Lemma 7.3 (b)**, for every replacement of a block by a label and every deletion of a
block that leaves at least three labels. The edges of `C_B` outside the footprint of `I` are the
pairs of `B`-adjacent labels outside `I`. -/
def S7StandardBStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T T' : Strip ι) (I : Finset ι), T.IsBlock I →
    ((I.card + 2 ≤ T.len ∧ ∃ r ∈ I, ∃ τ : ℤˣ, T' = T.contract I r τ) ∨
      (I.card + 3 ≤ T.len ∧ T' = T.erase I)) →
    3 ≤ T'.len ∧
    (∀ i i', i ∉ I → i' ∉ I → T.BAdj i i' →
      T'.BAdj i i' ∧ (T'.IsBreakEdge i i' ↔ T.IsBreakEdge i i')) ∧
    T.breaksOutside I ≤ T'.breaks

/-- **Lemma 7.3 (c).** -/
def S7StandardCStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I : Finset ι) (r : ι) (τ : ℤˣ), T.IsBlock I →
    I.card + 2 ≤ T.len → r ∈ I → (∀ i ∈ I, T.ρ i = τ) → (T.contract I r τ).breaks = T.breaks

/-- The form in which Lemma 7.3 (b) is used under (H3): at most one break lies outside the
footprint of a replaceable or erasable common interval. -/
def S7FootprintStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι) (I : Finset ι), T.H1 → T.H3 → T.SameDisplay U →
    U.IsBlock I → 2 ≤ I.card → I.card + 2 ≤ T.len → (U.IsReplaceable I ∨ U.IsErasable I) →
    U.breaksOutside I ≤ 1

/-! ## The exceptional display (Lemmas 7.4 and 7.5) -/

/-- The rows of the arrays (7.1) and (7.2) satisfy the conditions checked in the paper. -/
def S7ArrayStatement : Prop :=
  (∀ r, S7OddRow (s7OddQ r) (s7OddX r) (s7OddY r)) ∧
    ∀ j, S7EvenRow j (s7QPlus j) (s7PlusX j) (s7PlusY j) ∧
      S7EvenRow j (s7QMinus j) (s7MinusX j) (s7MinusY j)

/-- **Lemma 7.4 (a).** The labels `1, 2, 3, 4` are `c 1, …, c 4`; `A` and `B` list the labels of
the initial block. -/
def S7PentOddStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (A B : List ι) (c : Fin 5 → ι),
    A.toFinset = B.toFinset →
    T.α = A ++ [c 1, c 2, c 3, c 4] → T.β = B ++ [c 2, c 4, c 1, c 3] →
    T.ρ (c 1) = -1 → T.ρ (c 2) = -1 → T.ρ (c 3) = 1 → T.ρ (c 4) = 1 →
    (∃ r : Fin 3, (T.restrict A.toFinset).Extends (s7OddQ r 0) (s7OddQ r 1) (s7OddQ r 2)
      (s7OddQ r 3)) →
    T.Closed 1 (-1)

/-- **Lemma 7.4 (b).** The labels `0, …, 4` are `c 0, …, c 4`. -/
def S7PentEvenStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (A B : List ι) (c : Fin 5 → ι) (j : Fin 5),
    A.toFinset = B.toFinset →
    T.α = A ++ [c 0, c 1, c 2, c 3, c 4] →
    T.β = B ++ [c (j + 2), c (j + 4), c (j + 1), c (j + 3), c j] →
    T.ρ (c j) = 1 → T.ρ (c (j + 1)) = 1 → T.ρ (c (j + 2)) = 1 → T.ρ (c (j + 3)) = -1 →
    T.ρ (c (j + 4)) = -1 →
    ((T.restrict A.toFinset).Extends (s7QPlus j 0) (s7QPlus j 1) (s7QPlus j 2) (s7QPlus j 3) ∨
     (T.restrict A.toFinset).Extends (s7QMinus j 0) (s7QMinus j 1) (s7QMinus j 2)
      (s7QMinus j 3)) →
    T.Closed 1 (-1)

/-- The rows and the ratios of an exceptional strip: consecutive labels of the second row differ
by `2` throughout or by `-2` throughout. -/
def S7PentRowsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.IsExceptional →
    ∃ (c : Fin 5 → ι) (j : Fin 5) (s : ℤˣ), Function.Injective c ∧
      T.α = [c 0, c 1, c 2, c 3, c 4] ∧
      ((T.β = [c (j + 2), c (j + 4), c (j + 1), c (j + 3), c j] ∧ T.ρ (c j) = s ∧
          T.ρ (c (j + 1)) = s ∧ T.ρ (c (j + 2)) = s ∧ T.ρ (c (j + 3)) = -s ∧
          T.ρ (c (j + 4)) = -s) ∨
       (T.β = [c (j - 2), c (j - 4), c (j - 1), c (j - 3), c j] ∧ T.ρ (c j) = s ∧
          T.ρ (c (j - 1)) = s ∧ T.ρ (c (j - 2)) = s ∧ T.ρ (c (j - 3)) = -s ∧
          T.ρ (c (j - 4)) = -s))

/-- The quadruples used in the odd case of Lemma 7.5. -/
def S7OddQuadStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 3 ≤ T.len →
    (T.IsPrimitive ∨ T.IsConstant) → Odd (T.ratioClass 1).card →
    T.Extends 1 1 1 1 ∨ T.Extends 4 1 1 2 ∨ T.Extends 4 1 3 4

/-- **Lemma 7.5** for a replaceable interval, which occupies the first places of both rows. -/
def S7ExpandOddStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I : Finset ι) (r : ι) (τ : ℤˣ),
    T.IsBlockAt I 0 0 → 2 ≤ I.card → T.IsReplaceable I → r ∈ I →
    Odd ((T.restrict I).ratioClass τ).card → (T.contract I r τ).IsExceptional → T.Closed 1 (-1)

/-- **Lemma 7.5** for an erasable interval, which occupies the first places of both rows. -/
def S7ExpandEvenStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I : Finset ι), T.IsBlockAt I 0 0 →
    T.IsErasable I → (T.erase I).IsExceptional → T.Closed 1 (-1)

/-! ## The first consequence of (H3) -/

/-- **Lemma 7.7.** -/
def S7NoConstantStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι) (I : Finset ι), T.H1 → T.H3 → T.SameDisplay U →
    U.IsBlock I → Odd I.card → 2 ≤ I.card → I.card + 2 ≤ T.len → ¬ (U.restrict I).IsConstant

end SignedPermutationSnarks
end GraphPuzzles
