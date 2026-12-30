module

public import GraphPuzzles.NineHalves.S4Defs

@[expose] public section

/-! # Activity, parity and small subgraphs -/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness

/-! ### Choices -/

/-- The text after v1 Definition 4.1: every choice is a label path with the edges `B_x B_t` and
`A_t A_y`; the exposed vertices of its matching are `A_x` and `B_y`; its lifted path read backwards
is (6); and the signing of the choice is the unique signing that is positive at `A_t`, `A_y`,
negative at `B_t`, `B_x`, and alternates along all rim edges except these two. -/
def AcChoiceStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → Odd n →
    ∀ x t y : Fin n, F.IsChoice x t y →
    (x ≠ y ∧ x ≠ t ∧ y ≠ t) ∧ F.IsLabelPath true [x, t, y] ∧
    F.pathRim true [x, t, y] = [F.rimEdge true x t, F.rimEdge false t y] ∧
    Frank.missed F.graph (F.choiceMatching x t y) = {(false, x), (true, y)} ∧
    (Frame.liftedPath true [x, t, y]).reverse =
      [(true, y), (false, y), (false, t), (true, t), (true, x), (false, x)] ∧
    ∀ s : Frame.Vertex n → ℤ, IsSigning s →
      (s = F.choiceSigning x t y ↔
        (s (false, t) = 1 ∧ s (false, y) = 1 ∧ s (true, t) = -1 ∧ s (true, x) = -1) ∧
        ∀ e : Bool × Fin n, e ≠ F.rimEdge true x t → e ≠ F.rimEdge false t y →
          s (e.1, e.2) = -s (e.1, F.succ e.1 e.2))

/-- **v1 Lemma 4.2** (`ac:signing`). -/
def AcSigningStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → Odd n →
    ∀ x t y : Fin n, F.IsChoice x t y →
    (IsAlternating F.graph (F.choiceMatching x t y) (F.choiceSigning x t y) ↔
      F.IsAdmissible x t y) ∧
    (F.IsAdmissible x t y →
      Frank.missed F.graph (F.choiceMatching x t y) = {(false, x), (true, y)} ∧
      F.choiceSigning x t y (false, x) = 1 ∧ F.choiceSigning x t y (true, y) = -1)

/-- **v1 Lemma 4.3** (`ac:blocked`). -/
def AcBlockedStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter → ∀ x t y : Fin n, F.IsChoice x t y →
    F.IsAdmissible x t y →
    (∃ U : Finset (Frame.Vertex n), 0 < ∑ v ∈ U, F.choiceSigning x t y v ∧
      Violates F.graph 9 5 (F.choiceSigning x t y) U) ∧
    ∀ U : Finset (Frame.Vertex n), 0 < ∑ v ∈ U, F.choiceSigning x t y v →
      Violates F.graph 9 5 (F.choiceSigning x t y) U →
      (IsCyclicCut F.graph U ∧ cutCard F.graph U = 5 ∧ ∀ u, Frame.IsSplit U u ↔ u = t) ∧
      ((false, t) ∈ U ∧ (false, y) ∈ U ∧ (true, y) ∈ U ∧
        (true, t) ∉ U ∧ (true, x) ∉ U ∧ (false, x) ∉ U) ∧
      (Frame.IsFull U (F.succ false t) ∧ Frame.IsFull U (F.pred false t) ∧
        Frame.IsFull Uᶜ (F.succ true t) ∧ Frame.IsFull Uᶜ (F.pred true t)) ∧
      ((U.card % 4 = 3 ∧ Uᶜ.card % 4 = 3) ∧
        (¬ InducesCircuit F.graph 5 U ∧ ¬ InducesCircuit F.graph 5 Uᶜ) ∧
        7 ≤ U.card ∧ 7 ≤ Uᶜ.card)

/-- **v1 Lemma 4.4** (`ac:parity`), the parity rule for inactive labels. -/
def AcParityStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → Odd n → ∀ t : Fin n,
    (¬ F.IsActive t ↔
      F.dist false t (F.succ true t) % 2 = F.dist false (F.pred true t) t % 2 ∧
      F.dist true t (F.succ false t) % 2 = F.dist true (F.pred false t) t % 2 ∧
      F.dist false t (F.succ true t) % 2 ≠ F.dist true t (F.succ false t) % 2)

/-! ### Pentagons

The labels `0`, `1`, `2` of v1 Lemma 4.5 are `p`, `F.succ false p` and `F.succ false (F.succ false p)`;
the hypothesis `s_B(0) = 2` is `F.succ true p = F.succ false (F.succ false p)`. -/

/-- The symmetry in the proof of v1 Lemma 4.5: after the reversal of both rims the label `2` takes the
place of `0`, the hypothesis holds again, and the parity of `d_B(0, 1)` is unchanged. -/
def AcPentagonSymStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), Odd n → 5 ≤ n → ∀ p q w : Fin n,
    F.succ false p = q → F.succ false q = w → F.succ true p = w →
    ((F.reverse false).reverse true).succ false w = q ∧
    ((F.reverse false).reverse true).succ false q = p ∧
    ((F.reverse false).reverse true).succ true w = p ∧
    ((F.reverse false).reverse true).pred true w = F.succ true w ∧
    (((F.reverse false).reverse true).dist true w q % 2 = F.dist true p q % 2)

/-- The first part of the proof of v1 Lemma 4.5: if `(x, 0, y)` is an admissible choice, then `y = 1`,
`x` is the predecessor `u` of `0` on `B`, and `r = d_B(0, 1)` is even. -/
def AcPentagonChoiceStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter → ∀ p : Fin n,
    F.succ true p = F.succ false (F.succ false p) →
    ∀ x y, F.IsChoice x p y → F.IsAdmissible x p y →
      y = F.succ false p ∧ x = F.pred true p ∧ Even (F.dist true p (F.succ false p))

/-- **v1 Lemma 4.5** (`ac:pentagon`). -/
def AcPentagonStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter → ∀ p : Fin n,
    F.succ true p = F.succ false (F.succ false p) →
    Odd (F.dist true p (F.succ false p)) ∧ ¬ F.IsActive p ∧
      ¬ F.IsActive (F.succ false (F.succ false p))

/-! ### Shores with seven vertices -/

/-- The normalization at the beginning of the proof of v1 Lemma 4.6: a counterexample with a cyclic cut
of five edges that has a shore of seven vertices gives, after exchanging and reversing rims and
renaming the labels, a frame in the normalized situation. -/
def AcSevenShapeStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter → ∀ X, IsCyclicCut F.graph X →
    cutCard F.graph X = 5 → X.card = 7 → ∃ F' : Frame n, F'.SevenConfig

/-- The parts "The labels `k` and `x`" and "Parities" of the proof of v1 Lemma 4.6. -/
def AcSevenParityStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.SevenConfig →
    4 ≤ (F.succ true 2).val ∧ 4 ≤ (F.succ true 1).val ∧ F.succ true 2 ≠ F.succ true 1 ∧
    Even (F.dist true 3 1) ∧ Odd (F.dist true 0 1) ∧ Even (F.succ true 2).val

/-- The part "The case of even `x`" of the proof of v1 Lemma 4.6. -/
def AcSevenEvenStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.SevenConfig → ¬ Even (F.succ true 1).val

/-- The parts "The case of odd `x`" and "The intervals of `U`" of the proof of v1 Lemma 4.6: the
label path `k, 2, 3, 0, 1, x` gives a violating set whose full labels form a set `I` as in
`Frame.SevenSet`. -/
def AcSevenSetStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.SevenConfig → Odd (F.succ true 1).val →
    ∃ I p q a b, F.SevenSet I p q a b

/-- The part "The second pair of roots" of the proof of v1 Lemma 4.6. -/
def AcSevenRootStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.SevenConfig → ¬ ∃ I p q a b, F.SevenSet I p q a b

/-- **v1 Lemma 4.6** (`ac:seven`). -/
def AcSevenStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter → ∀ X, IsCyclicCut F.graph X →
    cutCard F.graph X = 5 → X.card ≠ 7

end NineHalves
end GraphPuzzles
