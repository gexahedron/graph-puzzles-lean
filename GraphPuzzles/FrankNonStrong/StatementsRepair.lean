module

public import GraphPuzzles.FrankNonStrong.StatementsRim

@[expose] public section

/-!
# Frank number of non-strong snarks: the statements of Section 5, the second repair

Lemmas 5.16–5.19 and 5.23 of *Graph Puzzles IV.10*. A rim omitting `w` is an edge set `C` with
`IsRim G w C`, and a directed rim with mark `m = r 0` is a reading `r`; the length is `n = N - 1`.
The ranks of `r i` are taken with `i < n`.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The hypotheses of Lemma 5.16: `m, p, q` are `r 0`, `r 1`, `r 2`; `p` and `q` are not anchors and
have odd type; `p'` and `q'` are their mates (`p^*` and `q^*` in the paper). -/
structure IsRepairSetting (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) (p' q' : V) :
    Prop where
  rim : IsRim G w C
  reading : IsReading G C (Finset.univ.erase w) r
  notAnchorP : ¬ IsAnchor G w (r 1)
  notAnchorQ : ¬ IsAnchor G w (r 2)
  oddP : OddType G w C r 1
  oddQ : OddType G w C r 2
  mateP : IsMate G w C (r 1) p'
  mateQ : IsMate G w C (r 2) q'

/-- The conclusion of Lemma 5.16 for the anchor `a₁ = r i₁` and the set `S`. The last field is (iv):
`w ∈ S`, and the vertices of the rim outside `S` have the ranks `h, …, h'`. -/
structure IsRepairSet (G : LoopMultigraph V E) (w : V) (r : ℕ → V) (p' q' : V) (i₁ : ℕ)
    (S : Finset V) : Prop where
  lt : i₁ < Fintype.card V - 1
  odd : Odd i₁
  anchor : IsAnchor G w (r i₁)
  cyclic : IsCyclicCut G S
  size : cutCard G S = 5 ∨ cutCard G S = 6
  memP : p' ∈ S
  notMemQ : q' ∉ S
  notMemA : r i₁ ∉ S
  rankQ : ∃ j < Fintype.card V - 1, Odd j ∧ r j = q'
  six : cutCard G S = 6 → w ∈ S ∧ ∃ h h', 2 ≤ h ∧ Even h ∧ h ≤ h' ∧ Odd h' ∧
    h' < Fintype.card V - 1 ∧ (∀ i < Fintype.card V - 1, r i ∉ S ↔ h ≤ i ∧ i ≤ h') ∧
    r h' ≠ r i₁ ∧ r h' ≠ q'

end Defs

/-- **Lemma 5.16, second repair** (`nh:repair`). -/
def RepairStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → GirthAtLeast G 6 → ¬ HasPair G →
    ∀ (w : V) (C : Finset E) (r : ℕ → V) (p' q' : V), IsRepairSetting G w C r p' q' →
    ¬ IsAnchor G w (r 0) ∧ ∃ i₁ S, IsRepairSet G w r p' q' i₁ S

/-- **Lemma 5.17** (`nh:hexomit`). The reading `r` begins at `α = r 0`, and `β = r b` is the next
anchor, so the gap with ends `α`, `β` leads from `α` to `β`. The hexagon is `w α v₁ v₂ v₃ β`, with
the edges `e₁₂` and `e₂₃` at `v₂`. The vertices `α⁺` and `β⁺` are `r 1` and `r (b + 1)`. -/
def HexOmitStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → GirthAtLeast G 6 → ¬ HasPair G →
    ∀ (w : V) (C : Finset E) (r : ℕ → V) (b : ℕ) (γ v₁ v₂ v₃ : V) (e₁₂ e₂₃ : E), IsRim G w C →
    IsGap G w C (Finset.univ.erase w) r b γ → [w, r 0, v₁, v₂, v₃, r b].Nodup →
    IsNbr G (r 0) v₁ → G.Joins e₁₂ v₁ v₂ → G.Joins e₂₃ v₂ v₃ → IsNbr G v₃ (r b) →
    Xor (e₁₂ ∉ C) (e₂₃ ∉ C) ∧ (e₁₂ ∉ C → v₁ = r 1 ∧ v₃ = r (b + 1))

/-- **Lemma 5.18** (`nh:hexshore`). "In the situation of Lemma 5.16" means: for every anchor and
every set `S` with the properties (i)–(iv) of that lemma. The vertices `v₀, …, v₅` are `r h, …, r (h
+ 5)`. -/
def HexShoreStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → GirthAtLeast G 6 → ¬ HasPair G →
    ∀ (w : V) (C : Finset E) (r : ℕ → V) (p' q' : V), IsRepairSetting G w C r p' q' →
    ∀ i₁ S, IsRepairSet G w r p' q' i₁ S → cutCard G S = 6 → (S.card = 6 ∨ Sᶜ.card = 6) →
    Sᶜ.card = 6 ∧ ∃ h, h + 5 < Fintype.card V - 1 ∧
      Sᶜ = (Finset.range 6).image (fun j ↦ r (h + j)) ∧ IsMate G w C (r h) (r (h + 5)) ∧
      r i₁ = r (h + 1) ∧ q' = r (h + 3)

/-- **Lemma 5.19** (`nh:bip`). -/
def BipStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 6 → GirthAtLeast G 6 → ¬ HasPair G →
    ∀ w : V, (∃ C, IsRim G w C) →
    (∀ X : Finset V, IsShore G X 6 → (∃ e ∈ ports G X, AtVertex G e w) →
      X.card = 6 ∨ Xᶜ.card = 6) →
    IsBipOn G (closedNbhd G w)ᶜ

/-- **Lemma 5.23** (`nh:Abip`), in the setting of the subsection "Excluding cyclic five-edge cuts":
`A` and `B` are disjoint minimal shores of cyclic 5-edge cuts of a counterexample. -/
def ABipStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ A B : Finset V, IsMinimalPair G A B →
    IsBipOn G A

end FrankNonStrong
end GraphPuzzles
