module

public import GraphPuzzles.FiveFlowOddness.Defs
public import GraphPuzzles.SixFlow.Tutte

@[expose] public section

/-!
# Nowhere-zero 5-flows on cubic graphs of oddness at most four: the steps of the proof

Every step of the proof is a `def …Statement : Prop` of this file. The lanes of the campaign
prove them; `Main.lean` assembles the theorem.
-/

namespace GraphPuzzles
namespace FiveFlowOddness

open LoopMultigraph SixFlow

universe u v

/-! ### Flows from valuations (Jaeger), integer flows (Tutte) -/

/-- Jaeger's balanced valuations, cubic graphs, flow number five. -/
def SignStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ w, G.degree w = 3) → ∀ σ : V → ℤ, (∀ w, σ w = 1 ∨ σ w = -1) →
    (∀ X : Finset V, 5 * |∑ w ∈ X, σ w| ≤ 3 * (cutCard G X : ℤ)) → HasFiveFlow G

/-- A nowhere-zero `ℤ₅`-flow lifts to a nowhere-zero integer 5-flow. -/
def IntegerStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), HasFiveFlow G →
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5

/-! ### Vertices of degree two -/

/-- The induction hypothesis extends to graphs with vertices of degree two. -/
def SuppressStatement : Prop := ∀ n : ℕ, SmallerOK.{u, v} n → SmallerOK₂.{u, v} n

/-! ### Flows on shores -/

/-- Flows on the two shores with the same values on the cut give a flow of the graph. -/
def GlueStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (x : E → ZMod 5),
    Realizes G X x → Realizes G Xᶜ x → HasFiveFlow G

/-- The values of a shore flow on the cut are nonzero with outward sum zero. -/
def PortTupleStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (x : E → ZMod 5),
    Realizes G X x → IsPortTuple G X x

/-- Basic facts on shores. -/
def ShoreBasicStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V),
    (∀ x, 0 < shoreCount G X x ↔ Realizes G X x) ∧
    ports G Xᶜ = ports G X ∧ cutCard G Xᶜ = cutCard G X ∧
    (∀ (x : E → ZMod 5) (e : E), e ∈ ports G X → outVal G Xᶜ x e = -outVal G X x e) ∧
    (IsCyclicCut G Xᶜ ↔ IsCyclicCut G X) ∧
    (∀ (x : E → ZMod 5) (c : ZMod 5), c ≠ 0 → Realizes G X x → Realizes G X fun e ↦ c * x e)

open Classical in
/-- The number of edge functions on `T` with prescribed divergence is a constant when the
divergence is balanced and zero otherwise. -/
def DemandCountStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (T : Finset E), (∀ e ∈ T, Inside G X e) →
    ∃ c : ℕ, ∀ δ : V → ZMod 5,
      demandCount G X T δ = if IsBalancedFor G X T δ then c else 0

/-- The number of shore flows is a constant plus a sum of coefficients of the opposite pairs of
cut edges, for a cut of at most five edges. -/
def LinearFormStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V), (ports G X).card ≤ 5 →
    ∃ (C : ℤ) (b : E → E → ℤ), ∀ x, IsPortTuple G X x →
      (shoreCount G X x : ℤ) = C + ∑ p ∈ (ports G X).offDiag.filter
        (fun p ↦ outVal G X x p.1 + outVal G X x p.2 = 0), b p.1 p.2

/-! ### The arithmetic of four and five cut edges -/

section Arith

variable {E : Type v} [DecidableEq E]

/-- Nonzero values on `P` with sum zero. -/
def IsTuple (P : Finset E) (y : E → ZMod 5) : Prop :=
  (∀ e ∈ P, y e ≠ 0) ∧ ∑ e ∈ P, y e = 0

/-- A constant plus a sum of coefficients of the opposite pairs. -/
def HasLinearForm (P : Finset E) (n : (E → ZMod 5) → ℤ) : Prop :=
  ∃ (C : ℤ) (b : E → E → ℤ), ∀ y, IsTuple P y →
    n y = C + ∑ p ∈ P.offDiag.filter (fun p ↦ y p.1 + y p.2 = 0), b p.1 p.2

/-- Every tuple counted by `n` has the pair `a`, `b` opposite or the pair `c`, `d` opposite. -/
def Hits (P : Finset E) (n : (E → ZMod 5) → ℤ) (a b c d : E) : Prop :=
  ∀ y, IsTuple P y → 0 < n y → y a + y b = 0 ∨ y c + y d = 0

/-- No tuple counted by `n` has the pair `a`, `b` opposite or the pair `c`, `d` opposite. -/
def Avoids (P : Finset E) (n : (E → ZMod 5) → ℤ) (a b c d : E) : Prop :=
  ∀ y, IsTuple P y → 0 < n y → y a + y b ≠ 0 ∧ y c + y d ≠ 0

end Arith

/-- Four cut edges: two counts with disjoint supports are separated by one pairing. -/
def Arith4Statement : Prop :=
  ∀ (E : Type v) [DecidableEq E] (P : Finset E), P.card = 4 →
    ∀ nA nB : (E → ZMod 5) → ℤ, HasLinearForm P nA → HasLinearForm P nB →
    (∀ y, IsTuple P y → 0 ≤ nA y ∧ 0 ≤ nB y) → (∀ y, IsTuple P y → nA y = 0 ∨ nB y = 0) →
    (∃ y, IsTuple P y ∧ 0 < nA y) → (∃ y, IsTuple P y ∧ 0 < nB y) →
    ∃ a b, a ∈ P ∧ b ∈ P ∧ a ≠ b ∧
      ((Hits P nA a b a b ∧ Avoids P nB a b a b) ∨ (Hits P nB a b a b ∧ Avoids P nA a b a b))

/-- Five cut edges: two counts with disjoint supports which both realize the three pairs of a
triangle are separated by a matching of one or two pairs. -/
def Arith5Statement : Prop :=
  ∀ (E : Type v) [DecidableEq E] (P : Finset E), P.card = 5 →
    ∀ nA nB : (E → ZMod 5) → ℤ, HasLinearForm P nA → HasLinearForm P nB →
    (∀ y, IsTuple P y → 0 ≤ nA y ∧ 0 ≤ nB y) → (∀ y, IsTuple P y → nA y = 0 ∨ nB y = 0) →
    (∃ t₁ t₂ t₃, t₁ ∈ P ∧ t₂ ∈ P ∧ t₃ ∈ P ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
      ∀ p q, (p = t₁ ∧ q = t₂) ∨ (p = t₁ ∧ q = t₃) ∨ (p = t₂ ∧ q = t₃) →
        (∃ y, IsTuple P y ∧ 0 < nA y ∧ y p + y q = 0) ∧
        (∃ y, IsTuple P y ∧ 0 < nB y ∧ y p + y q = 0)) →
    ∃ a b c d, a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P ∧ a ≠ b ∧ c ≠ d ∧
      ((c = a ∧ d = b) ∨ (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b)) ∧
      ((Hits P nA a b c d ∧ Avoids P nB a b c d) ∨ (Hits P nB a b c d ∧ Avoids P nA a b c d))

/-! ### Cuts, cycles and shores -/

/-- A bridgeless cubic graph has no loop. -/
def LooplessStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), G.IsBridgeless → (∀ w, G.degree w = 3) →
    ∀ e, G.endAt e 0 ≠ G.endAt e 1

/-- A minimum counterexample is connected. -/
def ConnectedStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), MinCounter G → G.IsConnected

/-- Three times the order of a vertex set of a cubic graph is twice the number of its inner
edges plus the size of its cut. -/
def CutCountStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ w, G.degree w = 3) → ∀ X : Finset V,
    3 * X.card = 2 * insideCard G Finset.univ X + cutCard G X

/-- A nonempty vertex set with at least as many inner edges of `S` as vertices contains a cycle
of `S`. -/
def PigeonStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (S : Finset E) (X : Finset V), X.Nonempty →
    X.card ≤ insideCard G S X → HasCycleIn G S X

/-- A nonempty vertex set without a cycle in a cubic graph has a cut of at least its order plus
two edges. -/
def ForestStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ w, G.degree w = 3) → ∀ X : Finset V, X.Nonempty →
    ¬ HasCycle G X → X.card + 2 ≤ cutCard G X

/-- A vertex set with a cycle in a loopless graph has at least two vertices. -/
def CycleCardStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ e, G.endAt e 0 ≠ G.endAt e 1) → ∀ X : Finset V,
    HasCycle G X → 2 ≤ X.card

/-- A minimum counterexample has no cut of fewer than two edges with a cycle on both shores. -/
def BaseStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), MinCounter G → NoCyclicCutBelow G 2

/-- Without cyclic cuts of fewer than three edges the graph is 3-edge-connected. -/
def ThreeConnStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ w, G.degree w = 3) → G.IsBridgeless → G.IsConnected →
    NoCyclicCutBelow G 3 → IsThreeEdgeConnected G

/-- The shores of a smallest cyclic cut of three to five edges. -/
def GoodShoreStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ w, G.degree w = 3) → G.IsBridgeless → G.IsConnected →
    ∀ (d : ℕ) (X : Finset V), 3 ≤ d → d ≤ 5 → NoCyclicCutBelow G d → IsCyclicCut G X →
    cutCard G X = d → GoodShore G X

/-- Without cyclic cuts of fewer than six edges, a graph of order at least nine has girth at
least six. -/
def GirthStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ w, G.degree w = 3) → G.IsBridgeless → G.IsConnected →
    NoCyclicCutBelow G 6 → 9 ≤ Fintype.card V → Girth6 G

/-! ### The even subgraph on a shore and in a replaced graph -/

/-- An even edge set has an even number of edges in every cut. -/
def FactorPortsEvenStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E) (X : Finset V), G.IsEvenEdgeSet F →
    Even ((ports G X).filter fun e ↦ e ∈ F).card

/-- The odd components inside the two shores are different components. -/
def FullOddAddStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E) (X : Finset V),
    fullOdd G F X + fullOdd G F Xᶜ ≤ (oddComponents G F).card

/-- With degrees two and three the number of components with an odd number of vertices of
degree three is even. -/
def ParityStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E), (∀ w, G.degree w = 2 ∨ G.degree w = 3) →
    Even (oddComps₃ G F).card

/-- For a cubic graph the two notions of odd component agree. -/
def OddCompsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E), (∀ w, G.degree w = 3) →
    oddComps₃ G F = oddComponents G F

/-- Every cut edge of `F` is joined inside the shore to another cut edge of `F`. -/
def PartnerStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E) (X : Finset V), G.IsEvenEdgeSet F →
    ∀ a ∈ ports G X, a ∈ F → ∃ a' ∈ ports G X, a' ∈ F ∧ a' ≠ a ∧
      InConn G F X (innerEnd G X a) (innerEnd G X a')

/-- Adjacency in the factor of a replaced graph. -/
def FactorAdjStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (F : Finset E) (k j : ℕ) (att : E → Fin k)
    (tree : Fin j → Fin 2 → Fin k) (J : Finset (Fin j)),
    (∀ (a b : V) (ha : a ∈ X) (hb : b ∈ X),
      FAdj (capGraph G X att tree) (capFactor G X F J) (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) ↔
        FAdj G F a b) ∧
    (∀ (a : V) (ha : a ∈ X) (t : Fin k),
      FAdj (capGraph G X att tree) (capFactor G X F J) (.inl ⟨a, ha⟩) (.inr t) ↔
        ∃ e ∈ ports G X, e ∈ F ∧ innerEnd G X e = a ∧ att e = t) ∧
    (∀ t t' : Fin k,
      FAdj (capGraph G X att tree) (capFactor G X F J) (.inr t) (.inr t') ↔
        ∃ n ∈ J, (tree n 0 = t ∧ tree n 1 = t') ∨ (tree n 0 = t' ∧ tree n 1 = t))

/-- Walks of `F` inside the shore survive in the replaced graph. -/
def InConnCapStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (F : Finset E) (k j : ℕ) (att : E → Fin k)
    (tree : Fin j → Fin 2 → Fin k) (J : Finset (Fin j)) (a b : V) (ha : a ∈ X) (hb : b ∈ X),
    InConn G F X a b →
      FConn (capGraph G X att tree) (capFactor G X F J) (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩)

/-- The factor of a replaced graph is even when it is even at the new vertices. -/
def CapFactorEvenStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (F : Finset E) (k j : ℕ) (att : E → Fin k)
    (tree : Fin j → Fin 2 → Fin k) (J : Finset (Fin j)), G.IsEvenEdgeSet F →
    (∀ t : Fin k, Even (((ports G X).filter fun e ↦ e ∈ F ∧ att e = t).card +
      ((J ×ˢ (Finset.univ : Finset (Fin 2))).filter fun p ↦ tree p.1 p.2 = t).card)) →
    (capGraph G X att tree).IsEvenEdgeSet (capFactor G X F J)

/-- The odd components of the factor of a replaced graph are the odd components of `F` inside
the shore and components through the new vertices. -/
def FactorCoreStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (F : Finset E) (k j : ℕ) (att : E → Fin k)
    (tree : Fin j → Fin 2 → Fin k) (J : Finset (Fin j)), (∀ w, G.degree w = 3) →
    (oddComps₃ (capGraph G X att tree) (capFactor G X F J)).card ≤
      fullOdd G F X +
        (((Finset.univ : Finset (Fin k)).image fun t ↦
          comp (capGraph G X att tree) (capFactor G X F J) (.inr t)).filter fun K ↦
            Odd (cubicCount (capGraph G X att tree) K)).card

/-! ### Replaced graphs -/

/-- A flow of a replaced graph gives a flow on the shore, conserved at the new vertices. -/
def CapRealizeStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (k j : ℕ) (att : E → Fin k)
    (tree : Fin j → Fin 2 → Fin k), HasFiveFlow (capGraph G X att tree) →
    ∃ (x : E → ZMod 5) (g : Fin j → ZMod 5), Realizes G X x ∧ (∀ n, g n ≠ 0) ∧
      ∀ t : Fin k, (∑ e ∈ (ports G X).filter (fun e ↦ att e = t), outVal G X x e) =
        (∑ n, if tree n 0 = t then g n else 0) - ∑ n, if tree n 1 = t then g n else 0

/-- Degrees in a replaced graph. -/
def CapDegreeStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V) (k j : ℕ) (att : E → Fin k)
    (tree : Fin j → Fin 2 → Fin k),
    (∀ (a : V) (ha : a ∈ X), (capGraph G X att tree).degree (.inl ⟨a, ha⟩) = G.degree a) ∧
    (∀ t : Fin k, (capGraph G X att tree).degree (.inr t) =
      ((ports G X).filter fun e ↦ att e = t).card +
        ((Finset.univ : Finset (Fin j × Fin 2)).filter fun p ↦ tree p.1 p.2 = t).card)

/-- One new vertex: the replaced graph is a contraction and stays bridgeless. -/
def CapBridgelessOneStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V), G.IsBridgeless →
    (capGraph G X (att1 (E := E)) (noTree (k := 1))).IsBridgeless

/-- Two new vertices, each with at least two cut edges, joined or not. -/
def CapBridgelessTwoStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V), GoodShore G X → ∀ S : Finset E,
    2 ≤ ((ports G X).filter fun e ↦ e ∈ S).card → 2 ≤ ((ports G X).filter fun e ↦ e ∉ S).card →
    (capGraph G X (att2 S) (noTree (k := 2))).IsBridgeless ∧
      (capGraph G X (att2 S) tree1).IsBridgeless

/-- Three new vertices on a path, with at least two, one and two cut edges. -/
def CapBridgelessThreeStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X : Finset V), GoodShore G X → ∀ S T : Finset E, Disjoint S T →
    2 ≤ ((ports G X).filter fun e ↦ e ∈ S).card → 2 ≤ ((ports G X).filter fun e ↦ e ∈ T).card →
    1 ≤ ((ports G X).filter fun e ↦ e ∉ S ∧ e ∉ T).card →
    (capGraph G X (att3 S T) tree2).IsBridgeless

/-! ### Cyclic cuts of two to five edges -/

/-- A minimum counterexample without cyclic cuts of fewer than `d` edges has none of `d`
edges. -/
def CutStatement (d : ℕ) : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), MinCounter G → NoCyclicCutBelow G d → NoCyclicCutBelow G (d + 1)

/-- Four cut edges: closing the pairs `{a, b}` and `{c, d}` by two new vertices of degree two. -/
def Pair4Statement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E) (X : Finset V), CutCtx G F X 4 →
    (∃ x, Realizes G X x) ∧
    ∀ a b : E, a ∈ ports G X → b ∈ ports G X → a ≠ b → (a ∈ F ↔ b ∈ F) →
      ((fports G F X).card ≤ 2 ∨ fullOdd G F X ≤ 3) → RealizesPair G X a b

/-- Four cut edges: two adjacent new vertices, one at `{a, b}` and one at `{c, d}`. -/
def Tree4Statement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E) (X : Finset V), CutCtx G F X 4 →
    ∀ a b : E, a ∈ ports G X → b ∈ ports G X → a ≠ b →
      (((fports G F X).card = 2 ∧ (a ∈ F ↔ b ∉ F)) ∨
        ((fports G F X).card = 4 ∧ fullOdd G F X = 0)) → RealizesApart G X a b

/-- Five cut edges: closing the pair `{p, q}` by a new vertex of degree two and the other three
cut edges by a new vertex of degree three. -/
def Pair5Statement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E) (X : Finset V), CutCtx G F X 5 →
    (∀ p q : E, p ∈ ports G X → q ∈ ports G X → p ≠ q →
      ((fports G F X).card = 0 ∨ ((fports G F X).card = 2 ∧ p ∉ F ∧ q ∉ F) ∨
        ((fports G F X).card = 4 ∧ p ∈ F ∧ q ∈ F ∧ fullOdd G F X ≤ 3)) →
      RealizesPair G X p q) ∧
    ((fports G F X).card = 4 → ∀ p q p' q' : E, p ∈ fports G F X → q ∈ fports G F X →
      p' ∈ fports G F X → q' ∈ fports G F X → p ≠ q → p' ≠ q' → ¬ RealizesPair G X p q →
      ¬ RealizesPair G X p' q' → ({p, q} : Finset E) = {p', q'})

/-- Five cut edges: a path of three new vertices with `{a, b}` at one end, `{c, d}` at the
other end and `m` in the middle. -/
def Path5Statement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F : Finset E) (X : Finset V), CutCtx G F X 5 →
    ∀ a b m c d : E, ports G X = {a, b, m, c, d} → a ≠ b → a ≠ m → a ≠ c → a ≠ d → b ≠ m →
      b ≠ c → b ≠ d → m ≠ c → m ≠ d → c ≠ d →
      (((fports G F X).card = 2 ∧ (a ∈ F ↔ b ∉ F) ∧ (c ∈ F ↔ d ∉ F) ∧ m ∉ F) ∨
        ((fports G F X).card = 4 ∧ a ∈ F ∧ b ∈ F ∧ m ∈ F ∧ (c ∈ F ↔ d ∉ F) ∧
          fullOdd G F X = 0)) →
      ∃ x, Realizes G X x ∧ outVal G X x a + outVal G X x b ≠ 0 ∧
        outVal G X x c + outVal G X x d ≠ 0

/-! ### The cyclically 6-edge-connected case -/

/-- A matching of consecutive pairs on the circuits of an even subgraph. -/
def FrameExistsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ e, G.endAt e 0 ≠ G.endAt e 1) → ∀ F : Finset E,
    (∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2) → ∃ N, IsFrame G F N

/-- With girth at least six the missed vertices of the circuits and their neighbours on the
circuits can avoid the neighbours of a vertex outside the circuits. -/
def FrameAvoidStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ w, G.degree w = 3) → (∀ e, G.endAt e 0 ≠ G.endAt e 1) →
    Girth6 G → ∀ F : Finset E, (∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2) →
    (isolated G F).card ≤ 1 → ∃ N, IsFrame G F N ∧ Avoiding G F N

/-- The missed vertices correspond to the odd components. -/
def TerminalStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E), (∀ w, G.degree w = 3) → G.IsEvenEdgeSet F →
    IsFrame G F N →
    (terminals G N).card ≤ (oddComponents G F).card ∧ Even (terminals G N).card

/-- An even subgraph with at most four odd components and the least number of isolated vertices
has at most one isolated vertex. -/
def IsoStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E), (∀ w, G.degree w = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) → G.IsEvenEdgeSet F → (oddComponents G F).card ≤ 4 →
    (∀ F', G.IsEvenEdgeSet F' → (oddComponents G F').card ≤ 4 →
      (isolated G F).card ≤ (isolated G F').card) →
    IsFrame G F N → (isolated G F).card ≤ 1

/-- Balanced signs exist, and with four missed vertices two of them split the four vertices in
different ways. -/
def BalancedStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E), (∀ w, G.degree w = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) → G.IsEvenEdgeSet F → IsFrame G F N →
    (terminals G N).card ≤ 4 →
    (∃ b, IsBalanced G F N b) ∧
      ((terminals G N).card = 4 → ∃ b₁ b₂, IsBalanced G F N b₁ ∧ IsBalanced G F N b₂ ∧
        (∃ w ∈ terminals G N, b₁ w ≠ b₂ w) ∧ ∃ w ∈ terminals G N, b₁ w ≠ -b₂ w)

/-- A balanced sign sums to at most two in absolute value on every vertex set. -/
def BoundStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E) (b : V → ℤ), IsBalanced G F N b →
    (terminals G N).card ≤ 4 → ∀ X : Finset V, |∑ w ∈ X, b w| ≤ 2

/-- A balanced sign extends to a valuation. -/
def ValuationStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E) (b : V → ℤ), (∀ w, G.degree w = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) → G.IsEvenEdgeSet F → IsFrame G F N →
    (terminals G N).card ≤ 4 → IsBalanced G F N b → ∃ σ, IsValuation G F N b σ

/-- A vertex set violating the condition of the valuation lemma is a bad cut. -/
def ViolationStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E) (b σ : V → ℤ), (∀ w, G.degree w = 3) →
    IsThreeEdgeConnected G → N ⊆ F → IsValuation G F N b σ → (∀ X : Finset V, |∑ w ∈ X, b w| ≤ 2) →
    ∀ X : Finset V, 3 * (cutCard G X : ℤ) < 5 * |∑ w ∈ X, σ w| → IsBadCut G F N b X

/-- A graph with a bad cut has at least ten vertices. -/
def SmallStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E) (b : V → ℤ) (X : Finset V),
    (∀ w, G.degree w = 3) → (∀ e, G.endAt e 0 ≠ G.endAt e 1) → G.IsEvenEdgeSet F →
    IsFrame G F N → (isolated G F).card ≤ 1 → (terminals G N).card ≤ 4 → IsBalanced G F N b →
    IsBadCut G F N b X → 10 ≤ Fintype.card V

/-- Two bad cuts for signs that split the four missed vertices differently give two disjoint
corners whose union has a cut of six edges, two of them in `N`. -/
def CornerPairStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E) (b₁ b₂ : V → ℤ) (X₁ X₂ : Finset V),
    (∀ w, G.degree w = 3) → (∀ e, G.endAt e 0 ≠ G.endAt e 1) → G.IsEvenEdgeSet F →
    IsFrame G F N → (terminals G N).card = 4 → IsBalanced G F N b₁ → IsBalanced G F N b₂ →
    (∃ w ∈ terminals G N, b₁ w ≠ b₂ w) → (∃ w ∈ terminals G N, b₁ w ≠ -b₂ w) →
    IsBadCut G F N b₁ X₁ → IsBadCut G F N b₂ X₂ →
    ∃ Q₁ Q₂ : Finset V, Disjoint Q₁ Q₂ ∧ IsCorner G F N Q₁ ∧ IsCorner G F N Q₂ ∧
      cutCard G (Q₁ ∪ Q₂) = 6 ∧ crossCard G N (Q₁ ∪ Q₂) = 2

/-- Two such corners do not exist. -/
def CornerFinalStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (F N : Finset E) (Q₁ Q₂ : Finset V),
    (∀ w, G.degree w = 3) → (∀ e, G.endAt e 0 ≠ G.endAt e 1) → NoCyclicCutBelow G 6 →
    Girth6 G → G.IsEvenEdgeSet F → IsFrame G F N → (isolated G F).card ≤ 1 →
    Avoiding G F N → (terminals G N).card = 4 → Disjoint Q₁ Q₂ → IsCorner G F N Q₁ →
    IsCorner G F N Q₂ → cutCard G (Q₁ ∪ Q₂) = 6 → crossCard G N (Q₁ ∪ Q₂) = 2 → False

/-- A minimum counterexample has a cyclic cut of fewer than six edges. -/
def EndgameStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), MinCounter G → NoCyclicCutBelow G 6 → False

end FiveFlowOddness
end GraphPuzzles
