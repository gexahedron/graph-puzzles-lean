module

public import GraphPuzzles.FrankNonStrong.StatementsRim

@[expose] public section

/-!
# Frank number of non-strong snarks: the statements of Section 5, cyclic cuts

Lemmas 5.20–5.22 and 5.24–5.29 of *Graph Puzzles IV.10*. The sets `A` and `B` of the subsection
"Excluding cyclic five-edge cuts" are given by `IsMinimalPair G A B`: disjoint shores of cyclic
5-edge cuts, each inclusion-minimal among all shores of cyclic 5-edge cuts. If a cyclic 5-edge cut
exists, a pair of this kind is obtained by choosing a minimal such shore inside each of its two
shores. `IsShore G X k` says that `X` is a shore of a cyclic `k`-edge cut, `IsLarge` that the 6-edge
cut is large; `portEnds` are the ports as vertices.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-- **Lemma 5.20** (`nh:indep`). -/
def IndepStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ A B : Finset V, IsMinimalPair G A B →
    (∀ x ∈ portEnds G A, ∀ y ∈ portEnds G A, ¬ IsNbr G x y) ∧
      ∀ x ∈ portEnds G B, ∀ y ∈ portEnds G B, ¬ IsNbr G x y

/-- **Lemma 5.21** (`nh:split`). In (ii) the shore `D` is the vertex set of a circuit with six
vertices, and `D ∩ B` is a path `x y z` whose ends are ports of `B`. -/
def SplitStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ A B : Finset V, IsMinimalPair G A B →
    (∀ C, IsShore G C 5 → ¬ Splits C A ∧ ¬ Splits C B) ∧
    ∀ C, IsShore G C 6 → Splits C A → Splits C B →
      ∃ D, (D = C ∨ D = Cᶜ) ∧ D.card = 6 ∧ HasCircuitOn G D ∧
        (D ∩ A).card = 3 ∧ (D ∩ B).card = 3 ∧
        ∃ x y z, D ∩ B = {x, y, z} ∧ IsNbr G x y ∧ IsNbr G y z ∧
          x ∈ portEnds G B ∧ z ∈ portEnds G B

/-- **Lemma 5.22** (`nh:choice`). The reading `r` numbers the vertices of `A` by `1, …, A.card`
along the rim. In (iv) the consecutive vertices are `r i` and `r (i + 1)`; to have the same type
does not depend on the direction. -/
def ChoiceStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ A B : Finset V, IsMinimalPair G A B →
    ∃ w ∈ B, ∃ (C : Finset E) (r : ℕ → V), IsRim G w C ∧
      IsReading G C (Finset.univ.erase w) r ∧
      (w ∉ portEnds G B ∧ ∀ a, IsAnchor G w a → a ∈ B) ∧
      (∀ a, IsNbr G w a → ∀ x ∈ portEnds G B, ∀ y ∈ portEnds G B, IsNbr G a x → IsNbr G a y →
        x = y) ∧
      IsBlock r A ∧
      ∀ i, r i ∈ A → r (i + 1) ∈ A →
        (OddType G w C r i ∧ OddType G w C r (i + 1)) ∨
          (EvenType G w C r i ∧ EvenType G w C r (i + 1)) →
        ∀ p' q', IsMate G w C (r i) p' → IsMate G w C (r (i + 1)) q' → p' ∉ A ∨ q' ∉ A

/-- **Lemma 5.24** (`nh:nofive`). -/
def NoFiveStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G →
    (∀ X, ¬ IsShore G X 5) ∧ NoCyclicCutBelow G 6

/-- **Lemma 5.25** (`nh:sixports`). -/
def SixPortsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ H : Finset V, IsShore G H 6 →
    Even H.card ∧ DistinctPorts G H

/-- **Lemma 5.26** (`nh:bipshore`). The parts of `G[H]` are the vertices of `H` with `χ = true` and
with `χ = false`; the names are chosen such that the first is not smaller. -/
def BipShoreStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ H : Finset V, IsShore G H 6 →
    ∀ χ : V → Bool, (∀ e, Inside G H e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) →
    ∀ a b : ℕ, (H.filter fun x ↦ χ x = true).card = a → (H.filter fun x ↦ χ x = false).card = b →
    b ≤ a → (a = b ∧ H.card = 6) ∨ (a = b + 2 ∧ H.card ≤ 10)

/-- **Lemma 5.27** (`nh:eight`). -/
def EightStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G →
    (∀ H, IsShore G H 6 → H.card ≠ 8) ∧ ∀ H, IsLarge G H → 10 ≤ H.card ∧ 10 ≤ Hᶜ.card

/-- **Lemma 5.28** (`nh:center`). The complement of a shore of a large cut is a shore of a large
cut, so the minimum over all `X` with `IsLarge G X` is the minimum over all shores. -/
def CenterStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ A : Finset V, IsLarge G A →
    (∀ X, IsLarge G X → A.card ≤ X.card) →
    ∃ w ∈ A, w ∉ portEnds G A ∧ ∀ X, IsLarge G X → ∀ e ∈ ports G X, ¬ AtVertex G e w

/-- **Lemma 5.29** (`nh:nolarge`). -/
def NoLargeStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ X, ¬ IsLarge G X

end FrankNonStrong
end GraphPuzzles
