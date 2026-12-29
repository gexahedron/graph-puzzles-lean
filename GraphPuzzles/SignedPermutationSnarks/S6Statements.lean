module

public import GraphPuzzles.SignedPermutationSnarks.S6Defs

@[expose] public section

/-!
# Two positive rims: statements

The lemmas and steps of Section 6 of *Graph Puzzles V.8* (Proposition 2.5) in the language of
strips. See `S6Defs.lean` for the conventions.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Cut forms and common intervals -/

/-- Changes of the cut form of a display with positive rims. -/
def S6RotStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι),
    (∀ a b, ((T.S6rot a b).Closed 1 1 ↔ T.Closed 1 1) ∧
      ((T.S6rot a b).Colourable ↔ T.Colourable) ∧ (T.S6rot a b).labels = T.labels ∧
      (∀ J, (T.S6rot a b).IsCommonInterval J ↔ T.IsCommonInterval J)) ∧
    (T.revA.Colourable ↔ T.Colourable) ∧ (T.revB.Colourable ↔ T.Colourable) ∧
    (T.swap.Colourable ↔ T.Colourable) ∧
    (∀ J, T.revA.IsCommonInterval J ↔ T.IsCommonInterval J) ∧
    (∀ J, T.revB.IsCommonInterval J ↔ T.IsCommonInterval J) ∧
    (∀ J, T.swap.IsCommonInterval J ↔ T.IsCommonInterval J) ∧
    (∀ J, T.IsCommonInterval J → ∃ a b, (T.S6rot a b).IsBlockAt J 0 0) ∧
    (∀ (K : Finset ι) (a b : ℕ), ∃ a' b',
      (T.S6rot a b).restrict K = (T.restrict K).S6rot a' b')

/-- Being a minimal counterexample does not depend on the cut form. -/
def S6CexSymStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S6MinCex →
    (∀ a b, (T.S6rot a b).S6MinCex) ∧ T.revA.S6MinCex ∧ T.revB.S6MinCex ∧ T.swap.S6MinCex

/-- Blocks and common intervals. -/
def S6IntervalStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι),
    (∀ J, T.IsBlock J → J.card < T.len → T.IsCommonInterval J) ∧
    (∀ I J, T.IsBlock I → ((T.restrict I).IsBlock J ↔ T.IsBlock J ∧ J ⊆ I)) ∧
    (∀ I J, T.IsBlock I → I.card < T.len → J ⊆ I → T.IsCommonInterval J → T.IsBlock J) ∧
    (∀ J, T.IsCommonInterval J → T.IsCommonInterval (T.labels \ J)) ∧
    (∀ i ∈ T.α, 2 ≤ T.len → T.IsCommonInterval {i}) ∧
    (∀ J K, T.IsCommonInterval J → (J ∩ K).Nonempty → ¬ T.labels ∩ K ⊆ J →
      (T.restrict K).IsCommonInterval (J ∩ K))

/-- **Lemma 6.1.** -/
def S6OverlapStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I J : Finset ι),
    T.IsCommonInterval I → T.IsCommonInterval J →
    ((I ∩ J).Nonempty → I ∪ J ≠ T.labels →
      T.IsCommonInterval (I ∩ J) ∧ T.IsCommonInterval (I ∪ J)) ∧
    (¬ I ⊆ J → ¬ J ⊆ I → T.IsCommonInterval (I \ J) ∧ T.IsCommonInterval (J \ I))

/-- Common intervals after several disjoint common intervals are replaced by single labels: `K`
contains exactly one label of every `I ∈ 𝒥` and all labels outside these intervals, and `L` is a
common interval of the smaller display. -/
def S6LiftCIStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (𝒥 : Finset (Finset ι)) (K L : Finset ι),
    (∀ I ∈ 𝒥, T.IsCommonInterval I) → (∀ I ∈ 𝒥, ∀ J ∈ 𝒥, I ≠ J → Disjoint I J) →
    K ⊆ T.labels → (∀ I ∈ 𝒥, (I ∩ K).card = 1) → (∀ i ∈ T.α, i ∉ K → ∃ I ∈ 𝒥, i ∈ I) →
    (T.restrict K).IsCommonInterval L →
    T.IsCommonInterval (L ∪ 𝒥.biUnion fun I ↦ if (I ∩ L).Nonempty then I else ∅)

/-! ## A minimal counterexample -/

/-- **Lemma 6.2**, for a common interval at the first places of both rows. -/
def S6ColourStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I : Finset ι), Odd T.len → ¬ T.Colourable →
    T.IsBlockAt I 0 0 → 2 ≤ I.card →
    (Even I.card → I.card + 3 ≤ T.len →
      Odd (T.erase I).len ∧ 5 ≤ (T.erase I).len ∧ ¬ (T.erase I).Colourable) ∧
    (Odd I.card → I.card + 2 ≤ T.len → ∀ r ∈ I, ∀ τ : ℤˣ,
      Odd (T.contract I r τ).len ∧ 5 ≤ (T.contract I r τ).len ∧
        ¬ (T.contract I r τ).Colourable)

/-- The replacement step: in a minimal counterexample let `I` be a common interval of odd size
at least `3` with one label of `𝒪` and `τ = 1`, or with no label of `𝒪` and `τ = -1`. Then some
jump of ratio `τ` does not extend over the strip of `I`. -/
def S6ReplaceStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I : Finset ι) (τ : ℤˣ), T.S6MinCex →
    T.IsBlockAt I 0 0 → Odd I.card → 3 ≤ I.card →
    (I ∩ T.ratioClass 1).card = (if τ = 1 then 1 else 0) →
    ¬ ∀ a a' b b' : ZMod 5, IsJump τ a a' b b' → (T.restrict I).Extends a a' b b'

/-- **Lemma 6.3.** -/
def S6BasicStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I : Finset ι), T.S6MinCex → T.IsCommonInterval I →
    (I.card ≠ 2 ∧ I.card ≠ 3) ∧ (2 ≤ I.card → ¬ I ⊆ T.ratioClass (-1))

/-! ## Tests for strips with one label of ratio `1` -/

/-- **Lemma 6.4.** -/
def S6NormalStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι),
    (∀ nA nB, T.S6Ext nA nB ∧ T.revA.S6Ext nA nB ∧ T.revB.S6Ext nA nB ∧
      T.revA.revB.S6Ext nA nB) → T.S6Jumps

/-- **Lemma 6.5.** -/
def S6TestStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι) (E : S6Test ι), T.S6One s → E.Valid T s →
    E.HasPM T s → T.Extends (E.curA 0) (E.curA T.len) (E.curB 0) (E.curB T.len)

/-- **Lemma 6.6**, first half: the two colour classes of `H - D` have the same size, and Hall's
theorem gives a set `Y` of vertices of colour `1` with `|N(Y)| ≤ |Y| - 1`. -/
def S6HallSetStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι) (E : S6Test ι), T.S6One s → E.Valid T s →
    E.Balanced T → ¬ E.HasPM T s → ∃ Y, E.HallSet T s Y

/-- **Lemma 6.6**, second half: the payments. -/
def S6HallPayStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι) (E : S6Test ι) (Y : Finset (MV ι)),
    T.S6One s → E.Valid T s → E.HallSet T s Y → ∃ ζA ζB, E.Zeta T s ζA ζB

/-- **Lemma 6.6.** -/
def S6HallStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι) (E : S6Test ι), T.S6One s → E.Valid T s →
    E.Balanced T → ¬ E.HasPM T s → ∃ ζA ζB, E.Zeta T s ζA ζB

/-- **(Z3), (Z4).** -/
def S6PortionStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (R : S6Row ι) (ζ : ι → Bool) (p q : ℕ), R.IsPortion p q →
    S6SegOK R.l p q (R.pref p) (R.pref q) ζ (R.cost ζ p q)

/-! ## Odd common intervals with one label of `𝒪` -/

/-- The first test of Lemma 6.7: all labels are ordinary. -/
def S6FirstTestStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι) (nA nB : Bool), T.S6One s → Odd T.len →
    3 ≤ T.len →
    T.S6Ext nA nB ∨ ∃ (ζA ζB : ι → Bool) (c₁ c₂ : ℕ),
      S6SegOK T.α 0 T.len true (!nA) ζA c₁ ∧ S6SegOK T.β 0 T.len true (!nB) ζB c₂ ∧
      c₁ + c₂ + T.S6pay ∅ s ζA ζB ≤ nA.toNat + nB.toNat ∧
      (nA = true → ∀ i, T.α[0]? = some i → ζA i = true) ∧
      (nB = true → ∀ i, T.β[0]? = some i → ζB i = true)

/-- The second test of Lemma 6.7: the omitted labels are the last label `t` of both rows and the
label `q` before it in the second row; `q` has the rank `p` in the first row (the paper's rank
is `p + 1`). -/
def S6SecondTestStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s t q : ι) (p : ℕ), T.S6One s → Odd T.len →
    5 ≤ T.len → t ≠ s → q ≠ s → T.α[T.len - 1]? = some t → T.β[T.len - 1]? = some t →
    T.β[T.len - 2]? = some q → T.α[p]? = some q → 0 < p → p + 2 < T.len →
    T.Extends 3 4 3 4 ∨ ∃ (ζA ζB : ι → Bool) (c₁ c₂ c₃ : ℕ),
      S6SegOK T.α 0 p false true ζA c₁ ∧ S6SegOK T.α (p + 1) (T.len - 1) true false ζA c₂ ∧
      S6SegOK T.β 0 (T.len - 2) false true ζB c₃ ∧
      c₁ + c₂ + c₃ + T.S6pay {t, q} s ζA ζB ≤ 3 ∧
      (∀ i, T.β[T.len - 3]? = some i → ζB i = true)

/-- The conclusion drawn from the first test. -/
def S6OddFirstStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι) (nA nB : Bool), T.S6OddCtx s →
    T.S6Ext nA nB ∨ (nA = true ∧ nB = true ∧
      ∃ t, t ≠ s ∧ T.α[0]? = some t ∧ T.β[0]? = some t)

/-- The conclusion drawn from the second test. -/
def S6OddSecondStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s t : ι), T.S6OddCtx s → t ≠ s →
    T.α[T.len - 1]? = some t → T.β[T.len - 1]? = some t → T.Extends 3 4 3 4

/-- **Lemma 6.7.** -/
def S6OddStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I : Finset ι), T.S6MinCex → T.IsCommonInterval I →
    Odd I.card → 3 ≤ I.card → (I ∩ T.ratioClass 1).card ≠ 1

/-! ## Even primitive strips with one label of ratio `1` -/

/-- One row of a test that omits only `r`: the table `eq:pos:rows`, the portions and their preferred
values, and the costs. -/
def S6TableStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (l : List ι) (r : ι) (n κ : Bool), l.Nodup → r ∈ l →
    Even l.length → 4 ≤ l.length → S6Place n κ (l.idxOf r) l.length →
    (2 * ((S6sRow l r n κ).f1 : ℤ) - (S6sRow l r n κ).f + 4 * (S6sRow l r n κ).q0 -
        4 * (S6sRow l r n κ).q1 = if κ then 6 else -2) ∧
    (S6sRow l r n κ).f1 + 3 * (S6sRow l r n κ).q0 =
      S6kval n κ (l.idxOf r) l.length + (S6sRow l r n κ).q1 ∧
    (0 < l.idxOf r → (S6sRow l r n κ).IsPortion 0 (l.idxOf r) ∧
      (S6sRow l r n κ).pref 0 = true ∧ (S6sRow l r n κ).pref (l.idxOf r) = κ) ∧
    (l.idxOf r + 1 < l.length → (S6sRow l r n κ).IsPortion (l.idxOf r + 1) l.length ∧
      (S6sRow l r n κ).pref (l.idxOf r + 1) = κ ∧ (S6sRow l r n κ).pref l.length = !n) ∧
    (∀ ζ, (S6sRow l r n κ).rowCost ζ =
      (if 0 < l.idxOf r then (S6sRow l r n κ).cost ζ 0 (l.idxOf r) else 0) +
      (if l.idxOf r + 1 < l.length then (S6sRow l r n κ).cost ζ (l.idxOf r + 1) l.length
        else 0)) ∧
    (S6sRow l r n κ).cur 0 = S6lo n ∧ (S6sRow l r n κ).cur l.length = S6hi n ∧
    (S6sRow l r n κ).cur (l.idxOf r + 1) - (S6sRow l r n κ).cur (l.idxOf r) =
      (if κ then -2 else 2) ∧
    (∀ s, s ≠ r → S6D1 l r n κ → S6D2 l s r n κ → (S6sRow l r n κ).Valid s)

/-- The use of a test that omits only `r`: the quadruple extends, or there is a function `ζ`
within the budget. The increment at `r` is `2` in the first row if `κ = false` and `-2` if
`κ = true`. -/
def S6OmitStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s r : ι) (nA nB κ : Bool), T.S6One s →
    Even T.len → 4 ≤ T.len → r ∈ T.α → r ≠ s →
    S6Place nA κ (T.rkA r) T.len → S6Place nB (!κ) (T.rkB r) T.len →
    S6D1 T.α r nA κ → S6D1 T.β r nB (!κ) → S6D2 T.α s r nA κ → S6D2 T.β s r nB (!κ) →
    T.S6Ext nA nB ∨ ∃ (ζA ζB : ι → Bool) (c₁ c₂ c₃ c₄ : ℕ),
      S6RowOK T.α r nA κ ζA c₁ c₂ ∧ S6RowOK T.β r nB (!κ) ζB c₃ c₄ ∧
      c₁ + c₂ + c₃ + c₄ + T.S6pay {r} s ζA ζB + 4 ≤
        S6kval nA κ (T.rkA r) T.len + S6kval nB (!κ) (T.rkB r) T.len

/-- The Claim for two rows of type N. The rank `p` of `a` in the second row is counted from
`0`. -/
def S6ClaimStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s a b : ι), T.S6PrimCtx s → T.α[0]? = some a →
    T.β[0]? = some b → a ≠ s →
    ((2 ≤ T.rkB a ∧ ¬ T.S6Ext true true) ∨ (T.rkB a = 1 ∧ b ≠ s)) →
    b ≠ s ∧ ∃ W : Finset ι, b ∈ W ∧ a ∉ W ∧ s ∉ W ∧
      (∃ p, (T.segA p W.card).toFinset = W) ∧ (T.segB 0 (W.card + 1)).toFinset = insert a W

/-- Two rows of type N, Case 1. -/
def S6NNaStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s a b : ι), T.S6PrimCtx s → T.α[0]? = some a →
    T.β[0]? = some b → a ≠ s → b ≠ s → T.S6Ext true true

/-- Two rows of type N, Case 2. -/
def S6NNbStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι), T.S6PrimCtx s → T.β[0]? = some s →
    T.S6Ext true true

/-- Two rows of type C. -/
def S6CCStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι), T.S6PrimCtx s → T.S6Ext false false

/-- The first row of type N, the second of type C. -/
def S6NCStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι), T.S6PrimCtx s → T.S6Ext true false

/-- **Lemma 6.8.** -/
def S6SingletonStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (s : ι), T.S6PrimCtx s → T.S6Jumps

/-! ## Even common intervals with one label of `𝒪` -/

/-- **Lemma 6.9**, with the remark before it. -/
def S6NestStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S6MinCex →
    (∀ I, T.S6Thin I → Even I.card ∧ 4 ≤ I.card) ∧
    (∀ I J, T.S6Thin I → T.S6Thin J →
      ((∃ s ∈ T.ratioClass 1, s ∈ I ∧ s ∈ J) → I ⊆ J ∨ J ⊆ I) ∧
      ((¬ ∃ s ∈ T.ratioClass 1, s ∈ I ∧ s ∈ J) → Disjoint I J))

/-- **Lemma 6.10.** -/
def S6ThinStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (I : Finset ι), T.S6MinCex → T.S6Thin I →
    T.IsBlock I → (T.restrict I).S6Jumps

/-! ## A test on the whole display -/

/-- A perfect matching suffices (Lemma 6.11). The label `r` of ratio `1` stands at the first
place of both rows of `T`, and `T.erase {r}` is the paper's strip. -/
def S6RootMatchStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (r : ι) (t : ι → Bool), Odd T.len → 3 ≤ T.len →
    T.α[0]? = some r → T.β[0]? = some r → T.ρ r = 1 → (T.erase {r}).HasMult t 1 →
    (T.erase {r}).HasPM t ((T.erase {r}).endSet true false true false) → T.Closed 1 1

/-- There is no obstruction if `|P| ≥ 4` (Lemma 6.11). -/
def S6RootObsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (r : ι) (t : ι → Bool) (P : Finset ι), Odd T.len →
    T.α[0]? = some r → T.β[0]? = some r → T.S6PrimCI P → 4 ≤ P.card → r ∈ P →
    (∃ i ∈ P, i ≠ r ∧ T.ρ i = 1) → (T.erase {r}).HasMult t 1 →
    ¬ ∃ 𝒥 sα sβ, (T.erase {r}).IsObstruction t true false true false 𝒥 sα sβ

/-- **Lemma 6.11.** -/
def S6RootStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (P : Finset ι), Odd T.len → 3 ≤ T.len →
    Odd (T.ratioClass 1).card → T.S6PrimCI P → 2 ≤ P.card → 2 ≤ (P ∩ T.ratioClass 1).card →
    T.Closed 1 1

/-! ## Conclusion -/

/-- Proposition 2.5 for positive displays without a nontrivial common interval. -/
def S6NoCIStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 5 ≤ T.len →
    Odd (T.ratioClass 1).card → 3 ≤ (T.ratioClass 1).card → (¬ ∃ J, T.IsNontrivialCI J) →
    T.Closed 1 1

/-- After the maximal thin intervals of a minimal counterexample are replaced by labels of
ratio `1`, every common interval with at least two labels contains two labels of ratio `1`. -/
def S6ReducedStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (𝒥 : Finset (Finset ι)) (L : Finset ι),
    T.S6MinCex → T.S6MaxThin 𝒥 → (T.restrict (T.S6core 𝒥)).IsCommonInterval L → 2 ≤ L.card →
    2 ≤ (L ∩ T.ratioClass 1).card

/-- The choice of `P`: for some set of disjoint thin intervals of a minimal counterexample (all
maximal ones, or all but one) the display in which they are replaced has a closed current
system. -/
def S6CoreStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S6MinCex →
    ∃ 𝒥 : Finset (Finset ι), (∀ I ∈ 𝒥, T.S6Thin I) ∧
      (∀ I ∈ 𝒥, ∀ J ∈ 𝒥, I ≠ J → Disjoint I J) ∧ (T.restrict (T.S6core 𝒥)).Closed 1 1

/-- The replaced intervals are put back one after another. -/
def S6ExpandStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (𝒥 : Finset (Finset ι)),
    (∀ I ∈ 𝒥, T.S6Thin I) → (∀ I ∈ 𝒥, ∀ J ∈ 𝒥, I ≠ J → Disjoint I J) →
    (∀ I ∈ 𝒥, ∀ a b, (T.S6rot a b).IsBlockAt I 0 0 → ((T.S6rot a b).restrict I).S6Jumps) →
    (T.restrict (T.S6core 𝒥)).Closed 1 1 → T.Closed 1 1

/-- There is no minimal counterexample. -/
def S6NoCexStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), ¬ T.S6MinCex

end SignedPermutationSnarks
end GraphPuzzles
