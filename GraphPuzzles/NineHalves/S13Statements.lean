module

public import GraphPuzzles.NineHalves.S13Defs

@[expose] public section

/-! # The four-cut induction and modular flow statements -/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness

universe u v u' v'

/-! ## 1. Flows, signings and colourings -/

/-- **Signing criterion** (`pre:jaeger`, first assertion). A cubic graph with an `(a, c)`-balanced signing
has an integer flow all of whose values have absolute value in `{a - c, …, a + c}`, and hence a
circular nowhere-zero `2a/(a - c)`-flow. -/
def FcJaegerStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (a c : ℤ), (∀ v, G.degree v = 3) → 0 < c → c < a →
    HasBalancedSigning G a c →
    (∃ ψ : E → ℤ, IsFlow G ψ ∧ ∀ e, a - c ≤ |ψ e| ∧ |ψ e| ≤ a + c) ∧
      HasCircularFlow G (2 * (a : ℝ) / ((a : ℝ) - c))

/-- **Rounding.** Let `0 ≤ a` and `b` be integers and let `φ` be a real flow whose values have
absolute value in `[a, b + δ]`, where `δ |E| < 1`. Then there is an integer flow whose values have
absolute value in `{a, …, b}`. For `δ = 0` this is Lemma 2.1 of [U26b], in the form used for
`fc:modular`; for `a = 1`, `b = 3` it gives a strict lower bound above four for snarks. -/
def FcRoundStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (a b : ℤ) (δ : ℝ) (φ : E → ℝ), 0 ≤ a → 0 ≤ δ →
    δ * (Fintype.card E : ℝ) < 1 → IsFlow G φ → (∀ e, (a : ℝ) ≤ |φ e| ∧ |φ e| ≤ b + δ) →
    ∃ ψ : E → ℤ, IsFlow G ψ ∧ ∀ e, a ≤ |ψ e| ∧ |ψ e| ≤ b

/-- **Lifting** at modulus nine. A modular `(9, 2)`-flow is the
reduction of an integer flow whose values have absolute value in `{2, …, 7}`. -/
def FcLiftStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (φ : E → ZMod 9), IsFlow G φ → (∀ e, φ e ∈ S9) →
    ∃ ψ : E → ℤ, IsFlow G ψ ∧ ∀ e, ((ψ e : ℤ) : ZMod 9) = φ e ∧ 2 ≤ |ψ e| ∧ |ψ e| ≤ 7

/-- **Modular**. -/
def FcModularStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), HasCircularFlow G (9 / 2) ↔ HasModularFlow G

/-- A loopless cubic graph with a `3`-edge-colouring has a nowhere-zero `4`-flow ([Tut54, p. 83],
first direction; used in the proof of Theorem 1.1). -/
def FcColourFlowStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → (∀ e, G.endAt e 0 ≠ G.endAt e 1) →
    IsColourable G → ∃ ψ : E → ℤ, IsFlow G ψ ∧ ∀ e, 1 ≤ |ψ e| ∧ |ψ e| ≤ 3

/-- A cubic graph with a nowhere-zero `4`-flow has a `3`-edge-colouring ([Tut54, p. 83], second
direction; used in the proof of the additional bounds for snarks). -/
def FcFlowColourStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) →
    (∃ ψ : E → ℤ, IsFlow G ψ ∧ ∀ e, 1 ≤ |ψ e| ∧ |ψ e| ≤ 3) → IsColourable G

/-- A cubic graph without a `3`-edge-colouring has no circular nowhere-zero `r`-flow with
`r < 4 + 1/(|E| + 1)`. This replaces the theorem of Goddyn, Tarsi and Zhang in the proof of
the additional snark bounds. -/
def FcAboveFourStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → ¬ IsColourable G →
    ∀ r : ℝ, r < 4 + 1 / ((Fintype.card E : ℝ) + 1) → ¬ HasCircularFlow G r

/-- The signing of a coloured cubic graph in the proof of The cyclically 5-edge-connected case (Section 12): it satisfies
`2|s(X)| ≤ |δ(X)|` for every set `X` of vertices. -/
def FcColourSigningStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → (∀ e, G.endAt e 0 ≠ G.endAt e 1) →
    IsColourable G → ∃ s : V → ℤ, IsSigning s ∧
      ∀ X : Finset V, 2 * |∑ v ∈ X, s v| ≤ (cutCard G X : ℤ)

/-! ## 2. Displays, model displays and frames -/

/-- The notions of the theorems are carried by an isomorphism. With `EndpointIso.symm` this gives
equivalences. -/
def FcIsoStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (V' : Type u') (E' : Type v') [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V E) (H : LoopMultigraph V' E') (_f : EndpointIso G H),
    (∀ a c : ℤ, HasBalancedSigning G a c → HasBalancedSigning H a c) ∧
    (∀ r : ℝ, HasCircularFlow G r → HasCircularFlow H r) ∧
    (∀ d : ℕ, NoCyclicCutBelow G d → NoCyclicCutBelow H d) ∧
    (IsColourable G → IsColourable H) ∧
    (Nonempty (EndpointIso G petersen) → Nonempty (EndpointIso H petersen))

/-- The model display with rims of length at least three is a cycle permutation graph: it is
simple and cubic and has a display. -/
def FcModelStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n →
    (permGraph π).IsSimple ∧ (∀ v, (permGraph π).degree v = 3) ∧ Nonempty (Display (permGraph π))

/-- The model display is the graph of a frame. -/
def FcFrameStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (π : Equiv.Perm (Fin n)),
    Nonempty (EndpointIso (permGraph π) (Frame.ofPerm π).graph)

/-- **Short rims** (`pre:basic`) for the model display: a cyclically `5`-edge-connected cycle
permutation graph has `n ≥ 5` and no two labels adjacent on both rims; for `n = 5` it is the
Petersen graph, and for even `n` it has a `3`-edge-colouring. -/
def FcBasicStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → NoCyclicCutBelow (permGraph π) 5 →
    5 ≤ n ∧ NoCommonAdjacency π ∧ (n = 5 → Nonempty (EndpointIso (permGraph π) petersen)) ∧
      (Even n → IsColourable (permGraph π))

/-! ## 3. Section 9 -/

/-- **Reduce**. The set `I` of labels is given by the positions on the first
rim; `FrankPermutation.CommonInterval π I` says that it is an interval of both rims and
`FrankPermutation.over π I` is the set of the vertices over `I`. -/
def FcReduceStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → ¬ IsColourable (permGraph π) →
    (Odd n ∧ 5 ≤ n) ∧
    (¬ NoCyclicCutBelow (permGraph π) 5 →
      ∃ I : Finset (Fin n), FrankPermutation.CommonInterval π I ∧ Odd I.card ∧ 3 ≤ I.card ∧
        I.card + 2 ≤ n ∧
        FrankPermutation.rimCross π (FrankPermutation.over π I) false = 2 ∧
        FrankPermutation.rimCross π (FrankPermutation.over π I) true = 2 ∧
        FrankPermutation.spokeCross π (FrankPermutation.over π I) = 0)

/-- With this numbering the graph is isomorphic to
`permGraph (joinPerm σ ρ)`, and the vertices over `I` become the odd shore. -/
def FcNumberStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (I : Finset (Fin n)), FrankPermutation.CommonInterval π I →
    ∃ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q))
      (f : EndpointIso (permGraph π) (permGraph (joinPerm σ ρ))),
      p = I.card ∧ p + q = n ∧
        ∀ v, v ∈ FrankPermutation.over π I ↔ f.vertexEquiv v ∈ oddShore p q

/-- **Closures**. The graphs `O = permGraph σ` and `C = permGraph (capPerm ρ)`
have no `3`-edge-colouring and fewer vertices than `G`, `p ≥ 5` and `q ≥ 4`. That they and
`E = permGraph ρ` are cycle permutation graphs is `FcModelStatement`. -/
def FcClosuresStatement : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)), IsSplit p q σ ρ →
    ¬ IsColourable (permGraph σ) ∧ ¬ IsColourable (permGraph (capPerm ρ)) ∧
      p < p + q ∧ q + 1 < p + q ∧ 5 ≤ p ∧ 4 ≤ q

/-- The sum of the entries of a word is zero. -/
def FcWordSumStatement : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (h : IsSplit p q σ ρ) (w : Word),
    w ∈ wordsOdd σ ρ h.pos ∨ w ∈ wordsEven σ ρ h.pos →
      (∀ i, w i ∈ S9) ∧ w 0 + w 1 + w 2 + w 3 = 0

/-- **Glue**. -/
def FcGlueStatement : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (h : IsSplit p q σ ρ) (w : Word),
    w ∈ wordsOdd σ ρ h.pos → -w ∈ wordsEven σ ρ h.pos →
      HasCircularFlow (permGraph (joinPerm σ ρ)) (9 / 2)

/-- **Words** (i). -/
def FcWordsStatement1 : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (h : IsSplit p q σ ρ),
    HasModularFlow (permGraph σ) →
      ∃ x ∈ S9, ∃ y ∈ S9, loopWord x y ∈ wordsOdd σ ρ h.pos

/-- **Words** (ii). -/
def FcWordsStatement2 : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (h : IsSplit p q σ ρ),
    HasModularFlow (permGraph (capPerm ρ)) → ∃ w ∈ wordsEven σ ρ h.pos, w 0 + w 1 ∈ S9

/-- Opening the even rim paths: a modular flow on `E` with the values `x`
and `y` on the closing edges gives the word `(-x, x, -y, y)` of the even shore. -/
def FcEvenWordStatement : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (h : IsSplit p q σ ρ)
    (φ : PermE q → ZMod 9), IsFlow (permGraph ρ) φ → (∀ e, φ e ∈ S9) →
      loopWord (φ (closing h.pos' false)) (φ (closing h.pos' true)) ∈ wordsEven σ ρ h.pos

/-- If `C` has no `3`-edge-colouring, then
no circuit of the `2`-factor `F` of `E` contains both closing edges. The edge `closing b` ends at
the vertex number `0` of the rim `b`, so the statement says that these two vertices lie in
different components of `F`. -/
def FcApartStatement : Prop :=
  ∀ (q : ℕ) (ρ : Equiv.Perm (Fin q)) (hq : 0 < q), Even q → 4 ≤ q →
    ¬ IsColourable (permGraph (capPerm ρ)) →
      ¬ FConn (permGraph ρ) (rimFactor q fun _ ↦ true) (false, ⟨0, hq⟩) (true, ⟨0, hq⟩)

/-- Modular flows on `E` with prescribed
values on the two closing edges. -/
def FcEvenFlowStatement : Prop :=
  ∀ (q : ℕ) (ρ : Equiv.Perm (Fin q)) (hq : 0 < q), Even q → 4 ≤ q →
    ¬ IsColourable (permGraph (capPerm ρ)) → ∀ x ∈ S9, ∀ y ∈ S9,
      ∃ φ : PermE q → ZMod 9, IsFlow (permGraph ρ) φ ∧ (∀ e, φ e ∈ S9) ∧
        φ (closing hq false) = x ∧ φ (closing hq true) = y

/-- **Words** (iii). -/
def FcWordsStatement3 : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (h : IsSplit p q σ ρ),
    ∀ x ∈ S9, ∀ y ∈ S9, loopWord x y ∈ wordsEven σ ρ h.pos

/-- **Recurrence**. -/
def FcRecurrenceStatement : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (h : IsSplit p q σ ρ),
    wordsOdd σ ρ h.pos = {w | w ∈ DSet σ} ∧ wordsEven σ ρ h.pos = {w | w ∈ DSet ρ}

/-- **Perms**. -/
def FcPermsStatement : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)), IsSplit p q σ ρ →
    (Nonempty (EndpointIso (permGraph σ) petersen) → IsOddPetersenPerm σ) ∧
    (Nonempty (EndpointIso (permGraph (capPerm ρ)) petersen) → IsEvenPetersenPerm ρ)

/-- Boundary data of the two Petersen pieces, at modulus nine. -/
def FcPetersenStatement : Prop :=
  (∀ (p : ℕ) (σ : Equiv.Perm (Fin p)), IsOddPetersenPerm σ →
    ∀ w : Word, (∀ i, w i ∈ S9) → w 0 + w 1 + w 2 + w 3 = 0 → w 0 + w 1 ∈ S9 → w ∈ DSet σ) ∧
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)),
    IsOddPetersenPerm σ → IsEvenPetersenPerm ρ → ∃ w ∈ DSet σ, -w ∈ DSet ρ

/-- The induction step of the proof of Theorem 1.1: if each of `O` and `C` is the Petersen graph
or has a circular nowhere-zero `9/2`-flow, then `G` has one. -/
def FcStepStatement : Prop :=
  ∀ (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)), IsSplit p q σ ρ →
    (Nonempty (EndpointIso (permGraph σ) petersen) ∨ HasCircularFlow (permGraph σ) (9 / 2)) →
    (Nonempty (EndpointIso (permGraph (capPerm ρ)) petersen) ∨
      HasCircularFlow (permGraph (capPerm ρ)) (9 / 2)) →
    HasCircularFlow (permGraph (joinPerm σ ρ)) (9 / 2)

/-! ## 4. The theorems for the model display -/

/-- **The cyclically 5-edge-connected case** for the model display. -/
def ModelCyc5Statement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → NoCyclicCutBelow (permGraph π) 5 →
    ¬ Nonempty (EndpointIso (permGraph π) petersen) → HasBalancedSigning (permGraph π) 9 5

/-- **Theorem 1.1** for the model display. -/
def ModelMainStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n →
    ¬ Nonempty (EndpointIso (permGraph π) petersen) → HasCircularFlow (permGraph π) (9 / 2)

/-- The circular flow number of the Petersen graph is `5` ([LS08, Corollary 2.6], cited in the
last sentence of the proof of the additional bounds for snarks), and the Petersen graph has no `3`-edge-colouring.
This is not part of `CorollaryStatement`. -/
def FcPetersenFiveStatement : Prop :=
  ¬ IsColourable petersen ∧ HasCircularFlow petersen 5 ∧
    ∀ r : ℝ, r < 5 → ¬ HasCircularFlow petersen r

end NineHalves
end GraphPuzzles
