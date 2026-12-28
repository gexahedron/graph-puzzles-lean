module

public import GraphPuzzles.FrankNonStrong.StatementsPre

@[expose] public section

/-!
# Frank number of non-strong snarks: the statements of Section 4

One critical edge in a cyclically 5-edge-connected snark (`sec:onecrit` of *Graph Puzzles IV.10*).

* A central pair `(w, Φ)` with odd circuit `R` is `IsCentralPair G w Φ R`; `M_0` is
  `chordSet G w Φ`; `T_0` is a set `T₀` with `IsEvenMatching`; `D_0` is a map `D` on `R` with
  `IsChordMap`, whose fixed points are the anchors.
* A mark with a reading direction is a reading `r` with `m = r 0`; `T_m` is `markMatching G Φ R r`
  as an edge set and a map `T` with `IsMarkMap` on vertices.
* A sign function takes the value `true` for positive. It is given on all vertices and alternates
  along `M_0 ∪ T_0 ∪ T_m` (`IsSignFunction`).
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A `(p, r)`-direction, given by the circulations `F` and `U` that it defines on `H = G - uv`. In
`H` the edges at `u` have colour `X` and those at `v` have colour `Y`. `F` directs the edges of
colours `X`, `Z`, and `U` those of colours `Y`, `Z`; `up` is directed from `u` to `p` and `rv` from
`r` to `v`. -/
structure IsPairDirection (G : LoopMultigraph V E) (e : E) (u r : V) (eP eR : E) (X Y : Fin 3)
    (c : E → Fin 3) (F U : E → ℤ) : Prop where
  signsF : IsSigns (Finset.univ.filter fun f ↦ f ≠ e ∧ c f ≠ Y) F
  signsU : IsSigns (Finset.univ.filter fun f ↦ f ≠ e ∧ c f ≠ X) U
  divF : ∀ x, divergence G F x = 0
  divU : ∀ x, divergence G U x = 0
  up : valueAt G F eP u = 1
  rv : valueAt G U eR r = 1

/-- `T₀` is the union of perfect matchings of the even circuits of `Φ`. -/
structure IsEvenMatching (G : LoopMultigraph V E) (w : V) (Φ : Finset E) (R : Finset V)
    (T₀ : Finset E) : Prop where
  sub : T₀ ⊆ Φ
  zero : ∀ x ∈ R, G.degreeIn T₀ x = 0
  one : ∀ x, x ∉ R → x ≠ w → G.degreeIn T₀ x = 1

/-- `D` is the map of `D_0` on `R`: it fixes the anchors, and it exchanges the two ends in `R` of
every path of `M_0 ∪ T_0`. -/
def IsChordMap (G : LoopMultigraph V E) (w : V) (Φ : Finset E) (R : Finset V) (T₀ : Finset E)
    (D : V → V) : Prop :=
  ∀ x ∈ R, (IsAnchor G w x → D x = x) ∧
    (¬ IsAnchor G w x → D x ∈ R ∧ D x ≠ x ∧ FConn G (chordSet G w Φ ∪ T₀) x (D x))

/-- A sign function for the mark `r 0`, extended to all vertices: the ends of every edge of
`M_0 ∪ T_0 ∪ T_m` have opposite signs. The value at `w` has no meaning.

[R14] In the paper a sign function is given on `R` and alternates along `D_0 ∪ T_m`. The proof of
Lemma 4.4 extends it to `V \ {w}` as here, and the restriction of such a function to `R` is a sign
function, because the paths of `D_0` have odd length. -/
def IsSignFunction (G : LoopMultigraph V E) (w : V) (Φ : Finset E) (R : Finset V) (T₀ : Finset E)
    (r : ℕ → V) (σ : V → Bool) : Prop :=
  ∀ e ∈ chordSet G w Φ ∪ T₀ ∪ markMatching G Φ R r, σ (G.endAt e 0) ≠ σ (G.endAt e 1)

/-- The sign of a vertex as a number. -/
def signOf (σ : V → Bool) (x : V) : ℤ := if σ x then 1 else -1

/-- The situation of the contact test without the sign of `m⁻`: the mark `r 0` is positive, the
anchors `a₁ = r i₁` of odd rank and `a₂ = r i₂` of even rank are positive (`i₂ = 0` is allowed), and
the third anchor `a₃` is negative. By the ranks and signs the three anchors are different. -/
structure IsContact (G : LoopMultigraph V E) (w : V) (Φ : Finset E) (R : Finset V) (T₀ : Finset E)
    (r : ℕ → V) (σ : V → Bool) (i₁ i₂ : ℕ) (a₃ : V) : Prop where
  pair : IsCentralPair G w Φ R
  even : IsEvenMatching G w Φ R T₀
  reading : IsReading G Φ R r
  sign : IsSignFunction G w Φ R T₀ r σ
  mark : σ (r 0) = true
  lt₁ : i₁ < R.card
  odd₁ : Odd i₁
  anchor₁ : IsAnchor G w (r i₁)
  pos₁ : σ (r i₁) = true
  lt₂ : i₂ < R.card
  even₂ : Even i₂
  anchor₂ : IsAnchor G w (r i₂)
  pos₂ : σ (r i₂) = true
  anchor₃ : IsAnchor G w a₃
  neg₃ : σ a₃ = false

/-- `F` is directed along the circuits of `Φ`, on `R` in the reading direction. `U` is zero on the
edges of `Φ` outside `T = T_0 ∪ T_m`; an edge outside `Φ` leaves its positive end and enters its
negative end (a spoke leaves a positive anchor and enters a negative one); an edge of `T` enters its
positive end and leaves its negative end. -/
structure IsContactAssignment (G : LoopMultigraph V E) (w : V) (Φ : Finset E) (R : Finset V)
    (T₀ : Finset E) (r : ℕ → V) (σ : V → Bool) (F U : E → ℤ) : Prop where
  signsF : IsSigns Φ F
  divF : ∀ x, divergence G F x = 0
  along : ∀ i, ∀ e ∈ Φ, G.Joins e (r i) (r (i + 1)) → valueAt G F e (r i) = 1
  signsU : IsSigns (Finset.univ \ (Φ \ (T₀ ∪ markMatching G Φ R r))) U
  outer : ∀ e, e ∉ Φ → ∀ x, x ≠ w → AtVertex G e x → valueAt G U e x = signOf σ x
  inner : ∀ e ∈ T₀ ∪ markMatching G Φ R r, ∀ x, AtVertex G e x → valueAt G U e x = -signOf σ x

/-- `h` with the edge `s` reversed. -/
def flipAt (h : E → ℤ) (s : E) : E → ℤ := fun e ↦ if e = s then -h e else h e

/-- The setting of "Gaps and the gap rule": a central pair with `T_0`, `D_0`, and a gap read from
`α = ρ 0` to `β = ρ b`, with third anchor `γ`. -/
structure IsGapSetting (G : LoopMultigraph V E) (w : V) (Φ : Finset E) (R : Finset V)
    (T₀ : Finset E) (D : V → V) (ρ : ℕ → V) (b : ℕ) (γ : V) : Prop where
  pair : IsCentralPair G w Φ R
  even : IsEvenMatching G w Φ R T₀
  chords : IsChordMap G w Φ R T₀ D
  gap : IsGap G w Φ R ρ b γ

end Defs

/-- **Lemma 4.2** (`oc:claim`). The colouring `c` of `G - {u, v}` has colour `X` at `P = {p, q}` and
`Y` at `Q = {r, s}`. The condition `η(p) = -1` says that the `Y`-edge at `p` enters `p` in `U`, and
`ε(r) = 1` that the `X`-edge at `r` leaves `r` in `F`. Every choice of `p` and `r` is covered, since
the names in `EdgeNbhd` can be exchanged. That `uv` is critical follows from the colouring. -/
def DirectionPairStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 →
    ∀ (e : E) (u v p q r s : V) (eP eQ eR eS : E), EdgeNbhd G e u v p q r s eP eQ eR eS →
    ∀ (X Y : Fin 3) (c : E → Fin 3), X ≠ Y → IsShoreColouring G ({u, v} : Finset V)ᶜ c →
    c eP = X → c eQ = X → c eR = Y → c eS = Y →
    ∀ F U : E → ℤ, IsPairDirection G e u r eP eR X Y c F U →
      (∃ f, AtVertex G f p ∧ c f = Y ∧ valueAt G U f p = -1) →
      (∃ f, AtVertex G f r ∧ c f = X ∧ valueAt G F f r = 1) → HasPair G

/-- **Lemma 4.3** (`oc:three`). The end `u` of the critical edge is either of its two ends. -/
def ThreeNeighboursStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (e : E) (u v : V), G.Joins e u v → IsCriticalEdge G e → ∃ Φ R, IsCentralPair G u Φ R

/-- **Proof of Lemma 4.4, "The assignments"**, with the divergences (1) (`oc:div`). Nothing is
assumed on the sign of `m⁻`. The assignments are `f = F + 2U` and `g`, obtained from `2F - U` by
reversing the spoke `s₁` at `a₁`. All other divergences vanish. Lemma 5.16 uses this construction.
-/
def ContactAssignStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G →
    ∀ (w : V) (Φ : Finset E) (R : Finset V) (T₀ : Finset E) (r : ℕ → V) (σ : V → Bool) (i₁ i₂ : ℕ)
      (a₃ : V), IsContact G w Φ R T₀ r σ i₁ i₂ a₃ → ∀ s₁, G.Joins s₁ w (r i₁) →
    ∃ F U : E → ℤ, IsContactAssignment G w Φ R T₀ r σ F U ∧
      (∀ e, fOf F U e ≠ 0) ∧ (∀ e, flipAt (gOf F U) s₁ e ≠ 0) ∧
      (∀ x, divergence G (fOf F U) x = if x = r 0 then 2 else if x = w then -2 else 0) ∧
      (∀ x, divergence G (flipAt (gOf F U) s₁) x =
        if x = r i₁ then 2 else if x = r 0 ∨ x = w then -1 else 0) ∧
      IsStrong G (orientationOf (fOf F U)) ∧ IsStrong G (orientationOf (flipAt (gOf F U) s₁))

/-- **Lemma 4.4, contact test** (`oc:contact`). The vertex `m⁻` has rank `R.card - 1`. -/
def ContactStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 →
    ∀ (w : V) (Φ : Finset E) (R : Finset V) (T₀ : Finset E) (r : ℕ → V) (σ : V → Bool) (i₁ i₂ : ℕ)
      (a₃ : V), IsContact G w Φ R T₀ r σ i₁ i₂ a₃ → σ (r (R.card - 1)) = false → HasPair G

/-- **Lemma 4.5** (`oc:gaps`). For a reading that begins at an anchor, the anchors have ranks
`0 < β < γ`, and the gaps have lengths `β`, `γ - β` and `R.card - γ`. -/
def GapsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (Φ : Finset E) (R : Finset V) (r : ℕ → V), IsCentralPair G w Φ R →
    IsReading G Φ R r → IsAnchor G w (r 0) →
    ∃ β γ, AnchorRanks G w R.card r β γ ∧ Odd β ∧ Odd (γ - β) ∧ Odd (R.card - γ) ∧
      3 ≤ β ∧ 3 ≤ γ - β ∧ 3 ≤ R.card - γ ∧
      (GirthAtLeast G 6 → 5 ≤ β ∧ 5 ≤ γ - β ∧ 5 ≤ R.card - γ)

/-- **Lemma 4.6** (`oc:neighbour`). The mark is `m = ρ i` in the gap, and `T` is the map of `T_m`.
The path `Π_J(m)` is given by its vertex set `K` and a numbering `p` in which `D_J` and `T_m`
alternate; it begins at `m`, ends at `γ` and has even length, that is, `K.card` is odd. The
neighbours of `m` in the gap have an even index. -/
def NeighbourStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (Φ : Finset E) (R : Finset V) (T₀ : Finset E) (D : V → V) (ρ : ℕ → V) (b : ℕ) (γ : V),
    IsGapSetting G w Φ R T₀ D ρ b γ →
    ∀ i ≤ b, ∀ T : V → V, IsMarkMap R.card (fun j ↦ ρ (i + j)) T →
    ∃ (K : Finset V) (p : ℕ → V), K ⊆ R ∧ Odd K.card ∧ p 0 = ρ i ∧
      IsAltPath K (gapMap D (ρ 0) (ρ b)) T p ∧ p (K.card - 1) = γ ∧
      (0 < i → EvenOn p K.card (ρ (i - 1))) ∧ (i < b → EvenOn p K.card (ρ (i + 1)))

/-- **Lemma 4.7** (`oc:move`). Here `x, v, y` are `ρ i, ρ (i + 1), ρ (i + 2)`. On `Π_J(x)` the
vertices `y` and `v` have the indices `2 j + 1` and `2 j + 2`; the reversal of the part from `x` to
`y` is a numbering of `Π_J(y)` on the same vertex set `K`; and outside `K` the matchings `T_x` and
`T_y` are equal, so that the circuits are the same. The case `y, v, x` is obtained by reading the
gap from its other end. -/
def MoveStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (Φ : Finset E) (R : Finset V) (T₀ : Finset E) (D : V → V) (ρ : ℕ → V) (b : ℕ) (γ : V),
    IsGapSetting G w Φ R T₀ D ρ b γ →
    ∀ i, i + 2 ≤ b → ∀ Tx Ty : V → V, IsMarkMap R.card (fun j ↦ ρ (i + j)) Tx →
    IsMarkMap R.card (fun j ↦ ρ (i + 2 + j)) Ty →
    ∃ (K : Finset V) (p : ℕ → V) (j : ℕ), K ⊆ R ∧ Odd K.card ∧ 2 * j + 2 < K.card ∧ p 0 = ρ i ∧
      p (2 * j + 1) = ρ (i + 2) ∧ p (2 * j + 2) = ρ (i + 1) ∧ p (K.card - 1) = γ ∧
      IsAltPath K (gapMap D (ρ 0) (ρ b)) Tx p ∧
      IsAltPath K (gapMap D (ρ 0) (ρ b)) Ty
        (fun n ↦ if n ≤ 2 * j + 1 then p (2 * j + 1 - n) else p n) ∧
      ∀ z ∈ R, z ∉ K → Tx z = Ty z

/-- **Lemma 4.8, gap rule** (`oc:gaprule`). For the mark `m = ρ i` in the gap, `D_J ∪ T_m` is one
path through all vertices of `R`: there is a numbering `p` of `R` in which `D_J` and `T_m`
alternate, from `m` to `γ`, and the neighbours of `m` in the gap have an even index. -/
def GapRuleStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (Φ : Finset E) (R : Finset V) (T₀ : Finset E) (D : V → V) (ρ : ℕ → V) (b : ℕ) (γ : V),
    IsGapSetting G w Φ R T₀ D ρ b γ →
    ∀ i ≤ b, ∀ T : V → V, IsMarkMap R.card (fun j ↦ ρ (i + j)) T →
    ∃ p : ℕ → V, p 0 = ρ i ∧ IsAltPath R (gapMap D (ρ 0) (ρ b)) T p ∧ p (R.card - 1) = γ ∧
      (0 < i → EvenOn p R.card (ρ (i - 1))) ∧ (i < b → EvenOn p R.card (ρ (i + 1)))

/-! ### The case of a rim -/

/-- **Lemma 4.5 for a rim** `C` omitting `w`. Its length is `(univ.erase w).card = N - 1`. -/
def RimGapsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (C : Finset E) (r : ℕ → V), IsRim G w C →
    IsReading G C (Finset.univ.erase w) r → IsAnchor G w (r 0) →
    ∃ β γ, AnchorRanks G w (Fintype.card V - 1) r β γ ∧
      Odd β ∧ Odd (γ - β) ∧ Odd (Fintype.card V - 1 - γ) ∧
      3 ≤ β ∧ 3 ≤ γ - β ∧ 3 ≤ Fintype.card V - 1 - γ ∧
      (GirthAtLeast G 6 → 5 ≤ β ∧ 5 ≤ γ - β ∧ 5 ≤ Fintype.card V - 1 - γ)

/-- **Lemma 4.8 for a rim** (Section 5, "Rims and transitions"): `T_0` is empty and `D_0` consists
of the chords, so `D` sends a vertex to its mate and fixes the anchors. The mark is the vertex `ρ i`
of the gap from `ρ 0` to `ρ b`. For `i = 0` the first step of the path is the virtual edge, `p 1 = ρ
b`. -/
def RimGapRuleStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → ¬ HasPair G →
    ∀ (w : V) (C : Finset E) (D : V → V) (ρ : ℕ → V) (b : ℕ) (γ : V), IsRim G w C →
    IsMateMap G w C D → IsGap G w C (Finset.univ.erase w) ρ b γ →
    ∀ i ≤ b, ∀ T : V → V, IsMarkMap (Fintype.card V - 1) (fun j ↦ ρ (i + j)) T →
    ∃ p : ℕ → V, p 0 = ρ i ∧
      IsAltPath (Finset.univ.erase w) (gapMap D (ρ 0) (ρ b)) T p ∧ p (Fintype.card V - 2) = γ ∧
      (0 < i → EvenOn p (Fintype.card V - 1) (ρ (i - 1))) ∧
      (i < b → EvenOn p (Fintype.card V - 1) (ρ (i + 1)))

/-- **Theorem 4.1** (`thm:onecrit`). -/
def OneCritStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → NoCyclicCutBelow G 5 → IsNonStrong G → ¬ HasPair G →
    HasNearHamiltonCircuit G

end FrankNonStrong
end GraphPuzzles
