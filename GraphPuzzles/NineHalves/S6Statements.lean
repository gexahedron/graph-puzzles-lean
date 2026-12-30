module

public import GraphPuzzles.NineHalves.S6Defs

@[expose] public section

/-! # Minimal shores, splitting and exposed vertices -/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness

/-! ### Substantial cuts and the region -/

/-- The text after v1 Definition 6.1: the complement of a shore is a shore, and both shores of a substantial
cut of a counterexample have odd order and at least nine vertices. -/
def LocSubstantialStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter → ∀ Z, F.IsSubstantial Z →
    F.IsSubstantial Zᶜ ∧ (Odd Z.card ∧ Odd Zᶜ.card) ∧ 9 ≤ Z.card ∧ 9 ≤ Zᶜ.card

/-- Every counterexample has a region. -/
def LocExistsStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter → ∃ X I, F.IsRegion X I

/-- The central part of the proof of v1 Lemma 6.3. Let two cyclic cuts with five edges have four non-empty
corners, and let the corner `X ∩ Z` be odd. Then the corners `X ∩ Z` and `(X ∪ Z)ᶜ` are left by five edges,
and one of the corners `X \ Z` and `Z \ X` has two vertices. -/
def LocCornerStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → 7 ≤ n →
    ∀ X Z : Finset (Frame.Vertex n), IsCyclicCut F.graph X → cutCard F.graph X = 5 →
    IsCyclicCut F.graph Z → cutCard F.graph Z = 5 →
    (X ∩ Z).Nonempty → (X \ Z).Nonempty → (Z \ X).Nonempty → (X ∪ Z)ᶜ.Nonempty →
    Odd (X ∩ Z).card →
    cutCard F.graph (X ∩ Z) = 5 ∧ cutCard F.graph (X ∪ Z)ᶜ = 5 ∧
      ((X \ Z).card = 2 ∨ (Z \ X).card = 2)

/-- **v1 Lemma 6.3** (`loc:nosplit`). In the global case there is no substantial cut, so the statement holds for
every region. -/
def LocNosplitStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n) (X : Finset (Frame.Vertex n)) (I : Finset (Fin n)),
    F.IsRegion X I → ∀ Z, F.IsSubstantial Z → ¬ Splits Z X

/-- The form in which v1 Lemma 6.3 is applied: a substantial cut splits no label of the region, and `X` lies on
one side of it. -/
def LocLabelStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n) (X : Finset (Frame.Vertex n)) (I : Finset (Fin n)),
    F.IsRegion X I → ∀ Z, F.IsSubstantial Z →
    (∀ u ∈ I, ¬ Frame.IsSplit Z u) ∧ (X ⊆ Z ∨ Disjoint X Z)

/-! ### Inactive labels and the directions -/

/-- **v1 Lemma 6.4** (`loc:inactive`). Part (ii) says that for one of the rims `p` the edges of `p` at `I` are odd
steps and the edges of the other rim at `I` are even steps. In part (iii) the direction of any one
rim `d` can be chosen so that `p` is a given rim. -/
def LocInactiveStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n) (X : Finset (Frame.Vertex n)) (I : Finset (Fin n)),
    F.IsRegion X I →
    (∀ u ∈ I, ¬ F.IsActive u) ∧
    (∃ p, F.OddSteps p I) ∧
    (∀ d p, (F.reverse d).OddSteps p I ↔ F.OddSteps (!p) I) ∧
    ∀ d p, F.OddSteps p I ∨ (F.reverse d).OddSteps p I

/-! ### Alternating pairs at the region -/

/-- **v1 Lemma 6.6** (`loc:exposed`), part (i). It holds for every counterexample. -/
def LocExposedStatement1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter →
    ∀ (M : Finset (Frame.Edge n)) (s : Frame.Vertex n → ℤ), IsAlternating F.graph M s →
    IsBisection F.graph s ∧
    ∀ U : Finset (Frame.Vertex n), Violates F.graph 9 5 s U →
      F.IsSubstantial U ∧ ((Frank.missed F.graph M).filter fun v ↦ v ∈ U).card = 1

end NineHalves
end GraphPuzzles
