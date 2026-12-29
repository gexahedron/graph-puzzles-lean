module

public import GraphPuzzles.SignedPermutationSnarks.Defs
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

/-!
# Signed permutation snarks: statements

Every statement shared between the parts of the formalization of *Graph Puzzles V.8* is a
`def …Statement : Prop` of this file. Ranks are counted from `0` (see `Defs.lean`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

open LoopMultigraph SignedFlowSix RemovableCircuits

/-! ## Section 1: the theorems -/

/-- **Theorem 1.2.** A flow-admissible signed permutation snark has a nowhere-zero `5`-flow,
unless it is the Petersen graph with a signature switching equivalent to that of `P^σ`. -/
def MainStatement : Prop :=
  ∀ (S : SG) (_D : Display S.graph), S.IsCubic → Loopless S → Uncolourable S →
    S.FlowAdmissible → S.HasNZFlow 5 ∨ IsPSigma S

/-- **Theorem 1.4.** The same for cyclically `5`-edge-connected cubic graphs with a display of
odd length. -/
def C5Statement : Prop :=
  ∀ (S : SG) (D : Display S.graph), S.IsCubic → Loopless S → IsCyc5 S → Odd D.A.edges.card →
    S.FlowAdmissible → S.HasNZFlow 5 ∨ IsPSigma S

/-- Theorem 5 of Kompišová and Máčajová (2022): `Φ(P^σ) = Φ_c(P^σ) = 6`. A cited result. -/
def KMPetersenStatement : Prop := pSigma.IsFlowNumber 6 ∧ pSigma.IsCircularFlowNumber 6

/-- **Corollary 1.3.** `Φ - Φ_c ≤ 1` for flow-admissible signed permutation snarks, given the
flow numbers of `P^σ`. -/
def GapStatement : Prop :=
  KMPetersenStatement →
    ∀ (S : SG) (_D : Display S.graph), S.IsCubic → Loopless S → Uncolourable S →
      S.FlowAdmissible → ∀ (k : ℕ) (r : ℝ), S.IsFlowNumber k → S.IsCircularFlowNumber r →
        (k : ℝ) - r ≤ 1

/-! ## Section 2: the three propositions, in the language of strips -/

/-- **Proposition 2.5** (both rims positive). The strip of a cut form has `ε_A = ε_B = 1`; the
odd class is the ratio class of odd size. -/
def PPStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 5 ≤ T.len →
    (∀ τ : ℤˣ, Odd (T.ratioClass τ).card → 3 ≤ (T.ratioClass τ).card) →
    (¬ T.Colourable ∨ ¬ ∃ J, T.IsNontrivialCI J) → T.Closed 1 1

/-- **Proposition 2.6** (`C_A` positive, `C_B` negative). -/
def PNStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 3 ≤ T.len → 3 ≤ T.breaks →
    T.Closed 1 (-1) ∨ (T.len = 5 ∧ T.breaks = 5 ∧ T.NoCommonAdj)

/-- **Proposition 2.4** (both rims negative), for the model display. -/
def NNStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool), Odd n → 3 ≤ n →
    RimNeg neg false → RimNeg neg true → HasIntFlow (model π neg) 4

/-- **Lemma 2.7**, for the model display. -/
def LiftStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool), 4 ≤ n →
    ∀ φ : (model π neg).E → Fin 2 → ZMod 5, IsFlowIn (model π neg) φ → (∀ e, φ e 0 ≠ 0) →
      ∃ ψ : (model π neg).E → Fin 2 → ℤ, IsFlowIn (model π neg) ψ ∧
        ∀ e i, ((ψ e i : ℤ) : ZMod 5) = φ e i ∧ 1 ≤ |ψ e i| ∧ |ψ e i| ≤ 4

/-- **Lemma 2.3 (a)**, for the model display: every edge cut has at least three edges, and for
`n ≥ 4` a cut with exactly three edges has a single vertex on one side. -/
def ModelCutStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (X : Finset (Bool × Fin n)), 3 ≤ n → X.Nonempty →
    X ≠ Finset.univ →
      3 ≤ (cutEdges (permGraph π) X).card ∧
      (4 ≤ n → (cutEdges (permGraph π) X).card = 3 → X.card = 1 ∨ Xᶜ.card = 1)

/-! ## Section 2: strips -/

/-- **Lemma 2.8.** -/
def SymmetryStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (a a' b b' : ZMod 5), T.Extends a a' b b' →
    (∀ c : ZMod 5, c ≠ 0 → T.Extends (c * a) (c * a') (c * b) (c * b')) ∧
    T.revA.Extends (-a') (-a) b b' ∧ T.revB.Extends a a' (-b') (-b) ∧
    T.negRho.Extends a a' (-b) (-b') ∧ T.swap.Extends b b' a a'

/-- **Lemma 2.9.** The block `J` occupies the `α`-ranks `p, …, p + |J| - 1` and the `β`-ranks
`q, …, q + |J| - 1`; in `T /_τ J` it is represented by its label `r`. -/
def GlueStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (J : Finset ι) (p q : ℕ), T.IsBlockAt J p q →
    (∀ (r : ι) (τ : ℤˣ) (x y : ℕ → ZMod 5), r ∈ J → (T.contract J r τ).IsCS x y →
      (T.restrict J).Extends (x p) (x (p + 1)) (y q) (y (q + 1)) →
      ∃ x' y', T.IsCS x' y' ∧ x' 0 = x 0 ∧ x' T.len = x (T.contract J r τ).len ∧
        y' 0 = y 0 ∧ y' T.len = y (T.contract J r τ).len) ∧
    (∀ (x y : ℕ → ZMod 5), J ≠ T.labels → (T.erase J).IsCS x y →
      (T.restrict J).Extends (x p) (x p) (y q) (y q) →
      ∃ x' y', T.IsCS x' y' ∧ x' 0 = x 0 ∧ x' T.len = x (T.erase J).len ∧
        y' 0 = y 0 ∧ y' T.len = y (T.erase J).len)

/-- Changes of the cut form. A strip with the signs `ε_A`, `ε_B` has a closed current system
if and only if the strip of another cut form of the same signed display has one: the closing
edge of a rim is moved by one place, the direction of a rim is reversed, the signature is
switched at all vertices of `C_B`, or the rims are exchanged. -/
def ClosedSymStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (εA εB : ℤˣ),
    ((T.rotA εA).Closed εA εB ↔ T.Closed εA εB) ∧ ((T.rotB εB).Closed εA εB ↔ T.Closed εA εB) ∧
    (T.revA.Closed εA εB ↔ T.Closed εA εB) ∧ (T.revB.Closed εA εB ↔ T.Closed εA εB) ∧
    (T.negRho.Closed εA εB ↔ T.Closed εA εB) ∧ (T.swap.Closed εB εA ↔ T.Closed εA εB)

/-- The number of breaks does not depend on the cut form (**Lemma 7.1**), and it is odd. -/
def BreaksSymStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), 1 ≤ T.len →
    (T.rotA 1).breaks = T.breaks ∧ (T.rotB (-1)).breaks = T.breaks ∧
    T.revA.breaks = T.breaks ∧ T.revB.breaks = T.breaks ∧ T.negRho.breaks = T.breaks ∧
    Odd T.breaks

/-- A common interval occupies the first places of both rows after the closing edges are
moved. -/
def IntervalBlockStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (εA εB : ℤˣ) (J : Finset ι),
    T.IsCommonInterval J →
      ∃ a b : ℕ, (((fun U : Strip ι ↦ U.rotB εB)^[b]) (((fun U : Strip ι ↦ U.rotA εA)^[a]) T)).IsBlockAt
        J 0 0

/-! ## Section 3: perfect matchings -/

/-- **Lemma 3.1.** `w` is a symmetric weight function, positive exactly on the edges. -/
def WeightedStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (w : V → V → ℕ) (d : ℕ),
    Even (Fintype.card V) → 1 ≤ d → (∀ a b, w a b = w b a) → (∀ a b, 0 < w a b ↔ H.Adj a b) →
    (∀ a, ∑ b, w a b = d) → (∀ X : Finset V, Odd X.card → d ≤ ∑ a ∈ X, ∑ b ∈ Xᶜ, w a b) →
    ∃ M : H.Subgraph, M.IsPerfectMatching

/-! ## Section 4: currents from perfect matchings -/

/-- The number of selected ends. -/
def bcount (c c' e e' : Bool) : ℕ := c.toNat + c'.toNat + e.toNat + e'.toNat

/-- **Lemma 4.1.** -/
def EncodeStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (t : ι → Bool) (d : ZMod 5) (lam : ℤˣ)
    (c c' e e' : Bool), 2 ≤ T.len → d ≠ 0 → T.HasMult t lam →
    T.HasPM t (T.endSet c c' e e') →
    T.Extends (d * hh 0 c) (d * hh T.len c') (sg lam * d * hh 0 e) (sg lam * d * hh T.len e')

/-- Equation (4.4): the parity of `t` on a block, for `t` with multiplier `lam`. -/
def BlockSumStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (t : ι → Bool) (lam : ℤˣ) (J : Finset ι) (p q : ℕ),
    T.HasMult t lam → T.IsBlockAt J p q →
    (Strip.tOdd t J ↔ Odd (J.card * (p + q) + (J.filter fun i ↦ T.ρ i ≠ lam).card))

/-- **Lemma 4.2 (a).** -/
def FourAStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (t : ι → Bool) (c c' e e' : Bool), 2 ≤ T.len →
    bcount c c' e e' ≤ 1 → (Odd (bcount c c' e e') ↔ Strip.tOdd t T.labels) →
    T.HasPM t (T.endSet c c' e e')

/-- **Lemma 4.2 (b).** -/
def FourBStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (t : ι → Bool) (c c' e e' : Bool), 2 ≤ T.len →
    bcount c c' e e' = 2 → ¬ Strip.tOdd t T.labels → ¬ T.HasPM t (T.endSet c c' e e') →
    ∃ 𝒥 sα sβ, T.IsObstruction t c c' e e' 𝒥 sα sβ

/-- **Lemma 4.2 (c).** -/
def FourCStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (t : ι → Bool), 2 ≤ T.len →
    Strip.tOdd t T.labels →
    ((¬ T.HasPM t (T.endSet true true true false) ∧ ¬ T.HasPM t (T.endSet true true false true)) ∨
     (¬ T.HasPM t (T.endSet true false true true) ∧ ¬ T.HasPM t (T.endSet false true true true))) →
    ∃ 𝒥 sα sβ, T.IsObstruction t true true true true 𝒥 sα sβ

/-- Equation (4.7) and the remark after it: `s_α` alternates along the compressed row, and
the number of entries is odd if and only if the two ends of the row are both in `Q` or both
outside `Q`. -/
def AltStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (t : ι → Bool) (c c' e e' : Bool)
    (𝒥 : Finset (Finset ι)) (sα sβ : ι → Bool), 1 ≤ T.len →
    T.IsObstruction t c c' e e' 𝒥 sα sβ →
    (∀ i ∈ T.α, (∀ J ∈ 𝒥, i ∉ J) →
      sα i = (c != decide (Odd (Strip.entriesBefore 𝒥 T.α i)))) ∧
    (∀ i ∈ T.α, (∀ J ∈ 𝒥, i ∉ J) →
      sβ i = (e != decide (Odd (Strip.entriesBefore 𝒥 T.β i)))) ∧
    (Odd (Strip.numEntries 𝒥 T.α) ↔ c = c') ∧ (Odd (Strip.numEntries 𝒥 T.β) ↔ e = e')

/-- Equation (4.8): positions and ranks. -/
def PosStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (𝒥 : Finset (Finset ι)),
    (∀ J ∈ 𝒥, T.IsBlock J) → (∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J') →
    (∀ i ∈ T.α, (∀ J ∈ 𝒥, i ∉ J) →
      (Strip.entriesBefore 𝒥 T.α i +
          (𝒥.filter fun J ↦ Even J.card ∧ ∀ a ∈ J, T.rkA a < T.rkA i).card) % 2 = T.rkA i % 2 ∧
      (Strip.entriesBefore 𝒥 T.β i +
          (𝒥.filter fun J ↦ Even J.card ∧ ∀ a ∈ J, T.rkB a < T.rkB i).card) % 2 = T.rkB i % 2) ∧
    (Strip.numEntries 𝒥 T.α + (𝒥.filter fun J ↦ Even J.card).card) % 2 = T.len % 2 ∧
    (Strip.numEntries 𝒥 T.β + (𝒥.filter fun J ↦ Even J.card).card) % 2 = T.len % 2

/-! ## Section 5: extension over a strip -/

/-- **Lemma 5.1 (a).** -/
def EasyAStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (τ : ℤˣ), Odd T.len →
    (T.IsPrimitive ∨ T.IsConstant) → Odd (T.ratioClass τ).card →
    ∀ a a' b b' : ZMod 5, IsJump τ a a' b b' → T.Extends a a' b b'

/-- **Lemma 5.1 (b).** -/
def EasyBStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Even T.len → 2 ≤ T.len →
    Even (T.ratioClass 1).card → (T.IsPrimitive ∨ T.IsConstant) →
    (∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → T.Extends a a b b) ∧
    (∀ (τ : ℤˣ) (a a' b b' : ZMod 5), (T.ratioClass τ).Nonempty → IsJump τ a a' b b' →
      a' ≠ -a → b' ≠ -b → T.Extends a a' b b')

/-- **Lemma 5.1 (c).** -/
def EasyCStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Even T.len → Odd (T.ratioClass 1).card →
    T.Extends 2 1 1 1 ∧ T.Extends 4 3 1 1

/-- **Lemma 5.2.** The compressed strip `T / 𝒥` is `T.restrict (T.compLabels 𝒥 rep)`, the
block `J` being represented by its label `rep J`. -/
def CompressStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (t : ι → Bool) (𝒥 : Finset (Finset ι))
    (rep : Finset ι → ι) (c c' e e' : Bool),
    (∀ J ∈ 𝒥, T.IsBlock J ∧ 2 ≤ J.card ∧ rep J ∈ J) →
    (∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J') → 2 ≤ Strip.numEntries 𝒥 T.α →
    (∀ J ∈ 𝒥, Strip.tOdd t J ∨
      (Odd J.card ∧ ∀ J', J' ⊆ J → T.IsBlock J' → Even J'.card → ¬ Strip.tOdd t J')) →
    (T.restrict (T.compLabels 𝒥 rep)).HasPM (Strip.compBits t 𝒥 rep)
      ((T.restrict (T.compLabels 𝒥 rep)).endSet c c' e e') →
    T.HasPM t (T.endSet c c' e e')

/-- The integral form of the max-flow min-cut theorem of Ford and Fulkerson: an integral flow
from `s` to `t` whose value is the capacity of a cut. -/
def MaxFlowMinCutStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (cap : V → V → ℕ) (s t : V), s ≠ t →
    ∃ (f : V → V → ℕ) (W : Finset V), (∀ a b, f a b ≤ cap a b) ∧
      (∀ v, v ≠ s → v ≠ t → ∑ a, f a v = ∑ b, f v b) ∧ s ∈ W ∧ t ∉ W ∧
      (∑ b, (f s b : ℤ)) - ∑ a, (f a s : ℤ) = ∑ a ∈ W, ∑ b ∈ Wᶜ, (cap a b : ℤ)

/-- **Lemma 5.3.** -/
def NetStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (P : SegProblem ι) (I : Finset ι), P.Valid I →
    (¬ ∃ ε, P.IsSolution ε) →
    ∃ X Y : Finset ι, X ⊆ I ∧ Y ⊆ I ∧ 2 ≤ P.m Y - P.M X - ((X \ Y) ∪ (Y \ X)).card

/-- **Lemma 5.4.** -/
def OddThroughStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 3 ≤ T.len →
    (∀ i ∈ T.α, T.ρ i = 1) → ∀ a : ZMod 5, a ≠ 0 → T.Extends a a a a

/-- **Lemma 5.5.** The first `p` labels of the second row have ratio `1` and the others ratio
`-1` (`p` is the paper's `π`). In the second alternative the block `{β_1, …, β_q}` has the
least `α`-rank `a` counted from `0`, so `a` is odd where the paper's rank is even. -/
def SplitStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (p : ℕ), Odd T.len → 1 ≤ p → p < T.len → Even p →
    (∀ k i, T.β[k]? = some i → if k < p then T.ρ i = 1 else T.ρ i = -1) →
    T.Extends 2 1 3 1 ∨
      ∃ q a : ℕ, Even q ∧ 2 ≤ q ∧ q ≤ p ∧ Odd a ∧ T.IsBlockAt (T.β.take q).toFinset a 0

end SignedPermutationSnarks
end GraphPuzzles
