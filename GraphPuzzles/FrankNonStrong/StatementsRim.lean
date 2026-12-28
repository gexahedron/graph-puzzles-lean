module

public import GraphPuzzles.FrankNonStrong.StatementsOc

@[expose] public section

/-!
# Frank number of non-strong snarks: the statements of Section 5, first part

Lemmas 5.2–5.10 and 5.15 and Theorem 5.1 (`sec:nearham` of *Graph Puzzles IV.10*): the Hamilton
path test, transitions of a rim, five-edge cuts and intervals, types of vertices.

A rim omitting `w` is an edge set `C` with `IsRim G w C`; its vertex set is `univ.erase w` and its
length is `n = N - 1`. A directed rim with a mark is a reading `r`; the mark is `r 0`, and `r (n -
1)` is its predecessor. "`G` has a rim" is `HasNearHamiltonCircuit G`. The mate of a vertex and the
types are `IsMate`, `OddType` and `EvenType` of `Shared.lean`.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `q 0, q 1, …, q (N - 1)` is a Hamilton path. The paper numbers its vertices from `1`. -/
def IsHamiltonPath (G : LoopMultigraph V E) (q : ℕ → V) : Prop :=
  (Finset.range (Fintype.card V)).image q = Finset.univ ∧
    ∀ i, i + 1 < Fintype.card V → ∃ e, G.Joins e (q i) (q (i + 1))

/-- The edges of the transition `R_a` of the rim `C` omitting `w`, where `a = r 0`: the chords of
`C`, the matching `T_a`, and the spokes at the other two anchors. -/
noncomputable def transition (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) :
    Finset E := by
  classical
  exact chordSet G w C ∪ markMatching G C (Finset.univ.erase w) r ∪
    Finset.univ.filter fun e ↦ AtVertex G e w ∧ ¬ G.Joins e w (r 0)

/-- The hypotheses of Lemma 5.7 on a shore `A` and a rim `C` omitting `w`: `w` is outside `A`, the
vertices of `A` are consecutive on the rim, `r` numbers them `1, …, A.card` along the rim, and `A`
contains no anchor. The vertices next to `A` on the rim are `r 0` and `r (A.card + 1)`. -/
structure IsRimBlock (G : LoopMultigraph V E) (A : Finset V) (w : V) (C : Finset E) (r : ℕ → V) :
    Prop where
  rim : IsRim G w C
  reading : IsReading G C (Finset.univ.erase w) r
  outside : w ∉ A
  block : IsBlock r A
  noAnchor : ∀ a, IsAnchor G w a → a ∉ A

end Defs

/-! ### The Hamilton path test -/

/-- **Proof of Lemma 5.2, first paragraph.** For a Hamilton path `q` of a snark let `J` be the
perfect matching of the edges from `q (2 i)` to `q (2 i + 1)`. The 2-factor `G - J` has exactly two
odd circuits, one through each end of the path. The conclusion of the proof of Theorem 5.1 uses this
again. -/
def HamPathFactorStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → ∀ q : ℕ → V, IsHamiltonPath G q →
    ∃ J : Finset E, (∀ e, e ∈ J ↔ ∃ i, 2 * i + 1 < Fintype.card V ∧
        G.Joins e (q (2 * i)) (q (2 * i + 1))) ∧
      (∀ x, G.degreeIn J x = 1) ∧ IsTwoFactor G Jᶜ ∧
      ∃ K₁ K₂ : Finset V, K₁ ≠ K₂ ∧ oddComponents G Jᶜ = {K₁, K₂} ∧
        q 0 ∈ K₁ ∧ q (Fintype.card V - 1) ∈ K₂

/-- **Lemma 5.2, Hamilton path test** (`nh:hampath`). The neighbour `a'` of `a = q 0` has the odd
distance `2 i + 1` from `a` along the path, and `b'` has the odd distance `2 j + 1` from
`b = q (N - 1)`. The graph is simple, so `aa'` is outside the path exactly if the distance is not
one. -/
def HamPathStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 →
    ∀ q : ℕ → V, IsHamiltonPath G q →
    (∃ i, 1 ≤ i ∧ 2 * i + 1 < Fintype.card V ∧ IsNbr G (q 0) (q (2 * i + 1))) →
    (∃ j, 1 ≤ j ∧ 2 * j + 1 < Fintype.card V ∧
      IsNbr G (q (Fintype.card V - 1)) (q (Fintype.card V - 1 - (2 * j + 1)))) → HasPair G

/-! ### Transitions -/

/-- **Lemma 5.3, transition** (`nh:transition`). The reading `r` of the rim `C` begins at the anchor
`a = r 0`, and the anchors `b`, `c` have the ranks `β < γ`. Any anchor can be `a`.
(i) `transition G w C r` is a rim omitting `a`.
(ii) It has the reading `r'` with mark `w = r' 0` and `r' 1 = b`; such a reading is unique. In it
the edges of `T_a` are exactly the edges from an odd rank to the next rank, and the other edges,
apart from the two at `w`, are the chords of `C`. The anchors of the transition are `w`, `a⁻ = r (n
- 1)` of odd rank `i` and `a⁺ = r 1` of even rank `j`, and `i < j`.
(iii) Every edge of `C` belongs to at least one and not to all three of `T_a`, `T_b`, `T_c`. -/
def TransitionStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (C : Finset E) (r : ℕ → V) (β γ : ℕ), IsRim G w C →
    IsReading G C (Finset.univ.erase w) r → AnchorRanks G w (Fintype.card V - 1) r β γ →
    IsRim G (r 0) (transition G w C r) ∧
    (∃ r' : ℕ → V, IsReading G (transition G w C r) (Finset.univ.erase (r 0)) r' ∧
      r' 0 = w ∧ r' 1 = r β ∧ r' (Fintype.card V - 2) = r γ ∧
      markMatching G (transition G w C r) (Finset.univ.erase (r 0)) r' =
        markMatching G C (Finset.univ.erase w) r ∧
      (∀ l, 0 < l → 2 * l + 1 < Fintype.card V - 1 → IsMate G w C (r' (2 * l)) (r' (2 * l + 1))) ∧
      ∃ i j, Odd i ∧ Even j ∧ r' i = r (Fintype.card V - 2) ∧ r' j = r 1 ∧
        AnchorRanks G (r 0) (Fintype.card V - 1) r' i j) ∧
    ∀ e ∈ C,
      (e ∈ markMatching G C (Finset.univ.erase w) r ∨
        e ∈ markMatching G C (Finset.univ.erase w) (fun i ↦ r (β + i)) ∨
        e ∈ markMatching G C (Finset.univ.erase w) fun i ↦ r (γ + i)) ∧
      ¬ (e ∈ markMatching G C (Finset.univ.erase w) r ∧
        e ∈ markMatching G C (Finset.univ.erase w) (fun i ↦ r (β + i)) ∧
        e ∈ markMatching G C (Finset.univ.erase w) fun i ↦ r (γ + i))

/-- **Lemma 5.4** (`nh:everyrim`). -/
def EveryRimStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → HasNearHamiltonCircuit G →
    ¬ HasPair G → ∀ w : V, ∃ C, IsRim G w C

/-! ### Five-edge cuts and intervals -/

/-- **Lemma 5.5** (`nh:ports`). -/
def PortsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 →
    ∀ A : Finset V, IsShore G A 5 → Odd A.card ∧ DistinctPorts G A

/-- **Lemma 5.6, compression** (`nh:compress`). The gap `J` is read from `ρ 0` to `ρ b`, and `I`
consists of its vertices `ρ s, …, ρ (s + 2 k)`, where `s + 2 k ≤ b`; the position `x` in
`1, …, 2 k + 1` is the vertex `ρ (s + (x - 1))`. The last condition says: an edge of `D_J` with both
ends in `I` is a pair of `μ`. Hence it is not a loop, and the hole and the pairs of `μ` that are not
edges of `D_J` consist of vertices whose edge of `D_J` leaves `I`. -/
def CompressStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (C : Finset E) (D : V → V) (ρ : ℕ → V) (b : ℕ) (γ : V), IsRim G w C →
    IsMateMap G w C D → IsGap G w C (Finset.univ.erase w) ρ b γ →
    ∀ s k, 1 ≤ k → s + 2 * k ≤ b →
    ∃ (μ : ℕ → ℕ) (h : ℕ), IsHoled k μ h ∧ PassesPathTest k μ ∧
      ∀ x ∈ Finset.Icc 1 (2 * k + 1), ∀ y ∈ Finset.Icc 1 (2 * k + 1),
        gapMap D (ρ 0) (ρ b) (ρ (s + (x - 1))) = ρ (s + (y - 1)) → x ≠ y ∧ μ x = y

/-- **Lemma 5.7** (`nh:interval`). The position `x` of `A` is the vertex `r x`, and `A` has `2 k +
1` vertices.
(i) The ports are the positions `1`, `2 k + 1` and three further positions `l, s, h`.
(ii) `μ` is a holed matching with hole `h`, it passes the path test, and it consists of the pair
`{l, s}` and of the chords with both ends in `A`.
(iii) `ν` is given on the shifted positions `1, …, 2 k + 3`, so that the position `x` of `A` is `x +
1` there; it contains the chords inside `A`, passes the path test, and its hole is `l` or `s` and is
odd (`t`, which is `t + 1` after the shift). -/
def IntervalStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (A : Finset V) (w : V) (C : Finset E) (r : ℕ → V) (k : ℕ), IsShore G A 5 →
    A.card = 2 * k + 1 → IsRimBlock G A w C r →
    ∃ l s h : ℕ, [1, l, s, h, 2 * k + 1].Nodup ∧
      l ∈ Finset.Icc 1 (2 * k + 1) ∧ s ∈ Finset.Icc 1 (2 * k + 1) ∧ h ∈ Finset.Icc 1 (2 * k + 1) ∧
      portEnds G A = {r 1, r l, r s, r h, r (2 * k + 1)} ∧
      (∃ μ : ℕ → ℕ, IsHoled k μ h ∧ PassesPathTest k μ ∧ Even h ∧ μ l = s ∧
        (∀ x ∈ Finset.Icc 1 (2 * k + 1), ∀ y ∈ Finset.Icc 1 (2 * k + 1),
          IsMate G w C (r x) (r y) → μ x = y) ∧
        ∀ x ∈ Finset.Icc 1 (2 * k + 1), x ≠ l → x ≠ s → x ≠ h → IsMate G w C (r x) (r (μ x))) ∧
      ∃ (ν : ℕ → ℕ) (t : ℕ), (t = l ∨ t = s) ∧ Odd t ∧
        IsHoled (k + 1) ν (t + 1) ∧ PassesPathTest (k + 1) ν ∧
        ∀ x ∈ Finset.Icc 1 (2 * k + 1), ∀ y ∈ Finset.Icc 1 (2 * k + 1),
          IsMate G w C (r x) (r y) → ν (x + 1) = y + 1

/-- **Lemma 5.8** (`nh:passage`). -/
def PassageStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → HasNearHamiltonCircuit G →
    ¬ HasPair G → ∀ (A : Finset V) (v : V), IsShore G A 5 → v ∉ A →
    (∀ x ∈ closedNbhd G v, ∀ y ∈ A, ¬ IsNbr G x y) →
    ∃ w ∈ closedNbhd G v, ∃ C r, IsRimBlock G A w C r

/-- **Lemma 5.9** (`nh:reach`). -/
def ReachStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → ∀ A : Finset V, IsShore G A 5 →
    2 * A.card ≤ Fintype.card V → ∃ w C r, IsRimBlock G A w C r

/-- **Lemma 5.10** (`nh:girth`). -/
def GirthSixStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → GirthAtLeast G 6

/-! ### Types, and the theorem -/

/-- **Lemma 5.15** (`nh:endtypes`). For the anchor `a = r 0`, the vertex `a⁺ = r 1` has even type
and `a⁻ = r (n - 1)` has odd type. -/
def EndTypesStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (C : Finset E) (r : ℕ → V), IsRim G w C →
    IsReading G C (Finset.univ.erase w) r → IsAnchor G w (r 0) →
    EvenType G w C r 1 ∧ OddType G w C r (Fintype.card V - 2)

/-- **Theorem 5.1** (`thm:nearham`). Its proof uses (2), hence the census, and through Lemma 5.14
the closed computation. -/
def NearHamStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → HasNearHamiltonCircuit G →
    ¬ Nonempty (EndpointIso G petersen) → HasPair G

end FrankNonStrong
end GraphPuzzles
