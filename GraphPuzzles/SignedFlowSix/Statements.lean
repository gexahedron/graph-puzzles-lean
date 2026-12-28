module

public import GraphPuzzles.SignedFlowSix.Defs

@[expose] public section

/-!
# Signed cubic graphs with flow number 6: statements

Formal statements for *Graph Puzzles V.7*. The proofs are in the other files of
this directory; `Claims.lean` collects them.
-/

namespace GraphPuzzles
namespace SignedFlowSix

open LoopMultigraph

/-! ## Section 2: flows -/

/-- Lemma 2.1. A nonempty cubic signed graph with a circular `r`-flow for some `r < 4` has flow number
and circular flow number `3`. -/
def BelowFourStatement : Prop :=
  ∀ S : SG, S.IsCubic → Nonempty S.V → ∀ r : ℝ, r < 4 → S.HasCircularFlow r →
    S.IsFlowNumber 3 ∧ S.IsCircularFlowNumber 3

/-- The function on the edge ends of a ring that is `ψ i` on the piece `P i` and has the
contributions `x i` and `-x i` on the link `i`. -/
def ringFlow {k : ℕ} (P : Fin k → TT) (x : Fin k → ℝ) (ψ : ∀ i, (P i).S.E → Fin 2 → ℝ) :
    (ring k P).E → Fin 2 → ℝ :=
  fun (e : (Σ i : Fin k, (P i).S.E) ⊕ Fin k) j ↦ match e with
    | .inl ⟨i, e⟩ => ψ i e j
    | .inr i => if j = 0 then x i else -(x i)

/-- Lemma 2.2. Flows on a ring and flows of its pieces. -/
def RingFlowStatement : Prop :=
  ∀ (k : ℕ) (P : Fin k → TT),
    (∀ φ : (ring k P).E → Fin 2 → ℝ, (ring k P).IsFlow φ → ∀ i,
      (P i).IsFlowFromTo (φ (.inr ((finRotate k).symm i)) 0) (φ (.inr i) 0)
        (fun e j ↦ φ (.inl ⟨i, e⟩) j)) ∧
    (∀ (x : Fin k → ℝ) (ψ : ∀ i, (P i).S.E → Fin 2 → ℝ),
      (∀ i, (P i).IsFlowFromTo (x ((finRotate k).symm i)) (x i) (ψ i)) →
      (ring k P).IsFlow (ringFlow P x ψ))

/-! ## Section 3: the pieces -/

/-- Lemma 3.2. The digon has exactly one flow from `x` to `y`. -/
def DigonStatement : Prop :=
  ∀ (x y : ℝ) (φ : Fin 2 → Fin 2 → ℝ),
    digon.IsFlowFromTo x y φ ↔
      φ 0 0 = (x + y) / 2 ∧ φ 0 1 = -((x + y) / 2) ∧ φ 1 0 = (x - y) / 2 ∧ φ 1 1 = (x - y) / 2

/-- Lemma 3.3. Flows of a frame: with `j, k, l, h, u, m, v` the contributions of the edges
`0, …, 6` at their ends number `0`. -/
def FrameStatement : Prop :=
  ∀ (P Q : TT) (x y : ℝ) (φ : Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ),
    (frame P Q).IsFlowFromTo x y φ ↔
      (∀ e, φ e 1 = -((frame P Q).S.sgn e) * φ e 0) ∧
      P.IsFlowFromTo (φ (.inl 4) 0) (φ (.inl 5) 0) (fun e i ↦ φ (.inr (.inl e)) i) ∧
      Q.IsFlowFromTo (φ (.inl 5) 0) (φ (.inl 6) 0) (fun e i ↦ φ (.inr (.inr e)) i) ∧
      x = φ (.inl 0) 0 + φ (.inl 1) 0 ∧
      φ (.inl 2) 0 = -φ (.inl 0) 0 - φ (.inl 4) 0 ∧
      φ (.inl 3) 0 = φ (.inl 1) 0 + φ (.inl 6) 0 ∧
      y = φ (.inl 2) 0 + φ (.inl 3) 0

/-- Lemma 3.4. A flow of `D_d` from `x` to `y` gives a flow from `y` to `x` preserving all bounds
on absolute values and integrality when the given flow is integral. -/
def SymmetryStatement : Prop :=
  ∀ (d : ℕ) (x y : ℝ) (φ : (piece d).S.E → Fin 2 → ℝ), (piece d).IsFlowFromTo x y φ →
    ∃ ψ : (piece d).S.E → Fin 2 → ℝ, (piece d).IsFlowFromTo y x ψ ∧
      (∀ B : Set ℝ, (∀ e, |φ e 0| ∈ B) → ∀ e, |ψ e 0| ∈ B) ∧
      ((∀ e, ∃ z : ℤ, φ e 0 = z) → ∀ e, ∃ z : ℤ, ψ e 0 = z)

/-- Lemma 3.5 (i). -/
def IntegerObstructionStatement : Prop :=
  ∀ (d : ℕ) (x y : ℤ) (φ : (piece d).S.E → Fin 2 → ℝ), (piece d).IsFlowFromTo x y φ →
    (∀ e, ∃ z : ℤ, φ e 0 = z ∧ 1 ≤ |z| ∧ |z| ≤ 4) →
    1 ≤ |x| → |x| ≤ 4 → 1 ≤ |y| → |y| ≤ 4 →
    (|x| = 1 ∧ |y| = 3) ∨ (|x| = 3 ∧ |y| = 1) ∨ (|x| = 2 ∧ |y| = 4) ∨ (|x| = 4 ∧ |y| = 2)

/-- Lemma 3.5 (ii). -/
def IntegerFlowStatement : Prop :=
  ∀ (d : ℕ) (x y : ℤ), Odd x → Odd y → |x| ≠ |y| → |x| ≤ 5 → |y| ≤ 5 →
    ∃ φ : (piece d).S.E → Fin 2 → ℝ, (piece d).IsFlowFromTo x y φ ∧
      ∀ e, ∃ z : ℤ, φ e 0 = z ∧ 1 ≤ |z| ∧ |z| ≤ (if |x| ≤ 3 ∧ |y| ≤ 3 then 4 else 5)

/-- Lemma 3.1 and Proposition 3.6 (i). -/
def RingStructureStatement : Prop :=
  ∀ (k : ℕ) (d : Fin k → ℕ), 2 ≤ k →
    (pieceRing d).IsCubic ∧ (pieceRing d).IsConnected ∧ (pieceRing d).IsBridgeless ∧
    Fintype.card (pieceRing d).V = ∑ i, (6 * d i + 2)

/-- Proposition 3.6 (ii), (iii). -/
def RingFlowNumberStatement : Prop :=
  ∀ (k : ℕ) (d : Fin k → ℕ), 2 ≤ k →
    (Even k → (pieceRing d).HasNZFlow 5) ∧ (Odd k → (pieceRing d).IsFlowNumber 6)

/-! ## Section 4: the circular flow number -/

/-- Lemma 4.1. -/
def SeparationStatement : Prop :=
  ∀ (δ : ℝ) (d : ℕ) (x y : ℝ) (φ : (piece d).S.E → Fin 2 → ℝ),
    0 ≤ δ → d * δ < 2 → 1 ≤ |x| → |x| ≤ 3 + δ → 1 ≤ |y| → |y| ≤ 3 + δ →
    (piece d).IsFlowFromTo x y φ → (∀ e, 1 ≤ |φ e 0| ∧ |φ e 0| ≤ 3 + δ) →
    2 - d * δ ≤ |(|x| - |y|)|

/-- Lemma 4.2. -/
def RowsStatement : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 2 * d ≤ n →
    (∃ φ : (piece d).S.E → Fin 2 → ℝ,
      (piece d).IsFlowFromTo n (3 * n - 2 * d) φ ∧
      ∀ e, ∃ z : ℤ, φ e 0 = z ∧ (n : ℤ) ≤ |z| ∧ |z| ≤ 3 * n + 2) ∧
    (∃ φ : (piece d).S.E → Fin 2 → ℝ,
      (piece d).IsFlowFromTo (3 * n + 2) (n + 2 + 2 * d) φ ∧
      ∀ e, ∃ z : ℤ, φ e 0 = z ∧ (n : ℤ) ≤ |z| ∧ |z| ≤ 3 * n + 2)

/-- Theorem 4.3 (Theorem 1.3 is the case `n ≥ 2`). The last clause says that the infimum is
attained. -/
def GapFamilyStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (gapGraph n).IsCubic ∧ (gapGraph n).IsConnected ∧ (gapGraph n).IsBridgeless ∧
    Fintype.card (gapGraph n).V = 6 * n ∧ (gapGraph n).IsFlowNumber 6 ∧
    (gapGraph n).IsCircularFlowNumber (4 + 2 / n) ∧ (gapGraph n).HasCircularFlow (4 + 2 / n)

/-- The 6-flow theorem of Han, Li, Lu and Luo (Bouchet's conjecture): an external theorem,
used only as an explicit hypothesis of `SupremumStatement`. -/
def BouchetBound : Prop := ∀ S : SG, S.FlowAdmissible → S.HasNZFlow 6

/-- The values of `Φ - Φ_c` over the flow-admissible signed cubic graphs. -/
def gapSet : Set ℝ :=
  {x | ∃ (S : SG) (k : ℕ) (r : ℝ), S.IsCubic ∧ S.FlowAdmissible ∧ S.IsFlowNumber k ∧
    S.IsCircularFlowNumber r ∧ x = k - r}

/-- The values of `Φ - Φ_c` over the connected bridgeless ones. -/
def gapSetConn : Set ℝ :=
  {x | ∃ (S : SG) (k : ℕ) (r : ℝ), S.IsCubic ∧ S.IsConnected ∧ S.IsBridgeless ∧
    S.FlowAdmissible ∧ S.IsFlowNumber k ∧ S.IsCircularFlowNumber r ∧ x = k - r}

/-- The part of Theorem 1.5 that does not use the 6-flow theorem: values arbitrarily close
to `2` occur. -/
def GapLowerStatement : Prop := ∀ ε : ℝ, 0 < ε → ∃ x ∈ gapSetConn, 2 - ε < x

/-- Theorem 1.5. -/
def SupremumStatement : Prop := BouchetBound → IsLUB gapSet 2 ∧ IsLUB gapSetConn 2

/-- Conjecture 1.1 (Kompišová and Máčajová). -/
def GapConjecture : Prop :=
  ∀ (S : SG) (k : ℕ) (r : ℝ), S.IsCubic → S.FlowAdmissible → S.IsFlowNumber k →
    S.IsCircularFlowNumber r → (k : ℝ) - r ≤ 1

/-- Conjecture 1.2 (Kompišová and Máčajová). -/
def FamilyConjecture : Prop := ∀ S : SG, S.FlowAdmissible → ¬ S.HasNZFlow 5 → InM S

/-! ## Section 5: extensions -/

/-- The hypothesis of Lemma 5.2: every proper vertex set with at least two elements that
induces a balanced subgraph is left by at least four edges. -/
def NoSmallBalancedCut (S : SG) : Prop :=
  ∀ X : Finset S.V, 2 ≤ X.card → X ≠ Finset.univ → S.BalancedOn X → 4 ≤ (S.boundary X).card

/-- Lemma 5.1. -/
def BalancedCutStatement : Prop :=
  ∀ (k : ℕ) (d : Fin k → ℕ), 2 ≤ k → NoSmallBalancedCut (pieceRing d)

/-- Lemma 5.2. -/
def ExtensionStatement : Prop :=
  ∀ T : SG, T.IsCubic → NoSmallBalancedCut T →
    (∀ S H : SG, ¬ IsEdgeExt S H T) ∧
    (∀ S H : SG, IsVertexExt S H T → Fintype.card H.V = 2 ∧ SignIso S T) ∧
    Irreducible T

/-- Lemma 5.3. -/
def GeneratedStatement : Prop :=
  ∀ (B : SG → Prop) (T M : SG), T.IsCubic → NoSmallBalancedCut T → Generated B M →
    SwitchIso T M → ∃ S, B S ∧ SwitchIso S T

/-- Theorem 5.4. -/
def IrreducibleRingsStatement : Prop :=
  ∀ (k : ℕ) (d : Fin k → ℕ), 2 ≤ k →
    Irreducible (pieceRing d) ∧
    ((∃ i, 1 ≤ d i) → ∀ M : SG, InM M → ¬ SwitchIso (pieceRing d) M)

/-- Corollary 1.4: both conjectures fail. For `n ≥ 2` the graph `G_n` is flow-admissible, has
no nowhere-zero 5-flow and is not switching equivalent to a member of `𝓜`; for `n ≥ 3` its
gap exceeds `1`. -/
def ConjecturesStatement : Prop :=
  ¬ GapConjecture ∧ ¬ FamilyConjecture ∧
  (∀ n : ℕ, 2 ≤ n → (gapGraph n).FlowAdmissible ∧ ¬ (gapGraph n).HasNZFlow 5 ∧
    ∀ M : SG, InM M → ¬ SwitchIso (gapGraph n) M) ∧
  (∀ n : ℕ, 3 ≤ n → ∀ (k : ℕ) (r : ℝ), (gapGraph n).IsFlowNumber k →
    (gapGraph n).IsCircularFlowNumber r → 1 < (k : ℝ) - r)

/-- A rotation or a reflection of the cyclic index set `Fin k`. -/
def IsDihedral {k : ℕ} (σ : Fin k ≃ Fin k) : Prop :=
  (∀ i, σ (finRotate k i) = finRotate k (σ i)) ∨
  (∀ i, σ (finRotate k i) = (finRotate k).symm (σ i))

/-- The underlying graph of `R_w` determines the word `w` up to rotation and reflection. -/
def WordRecoveryStatement : Prop :=
  ∀ (k : ℕ) (w w' : Fin k → Bool), 5 ≤ k → (∃ i, w i = false) → (∃ i, w' i = false) →
    GraphIso (wordRing w) (wordRing w') → ∃ σ : Fin k ≃ Fin k, IsDihedral σ ∧ ∀ i, w' i = w (σ i)

/-- Theorem 1.7. For `m ≥ 1` there is a set `W` of words of length `4m+1` with
`2(4m+1)·|W| ≥ C(4m+1, 2m)` whose rings have pairwise non-isomorphic underlying graphs of
order `20m+2` and are cubic, connected, bridgeless and irreducible with flow number 6. -/
def CountStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ W : Finset (Fin (4 * m + 1) → Bool),
    (4 * m + 1).choose (2 * m) ≤ 2 * (4 * m + 1) * W.card ∧
    (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ GraphIso (wordRing w) (wordRing w')) ∧
    ∀ w ∈ W, Fintype.card (wordRing w).V = 20 * m + 2 ∧ (wordRing w).IsCubic ∧
      (wordRing w).IsConnected ∧ (wordRing w).IsBridgeless ∧ Irreducible (wordRing w) ∧
      (wordRing w).IsFlowNumber 6

/-- Corollary 5.5. If every flow-admissible signed graph without a nowhere-zero 5-flow is
switching equivalent to a graph generated from `B`, then for every `m ≥ 1` the class `B`
contains at least `C(4m+1, 2m) / (8m+2)` graphs of order `20m+2` with pairwise non-isomorphic
underlying graphs; in particular the orders of the members of `B` are unbounded. -/
def BasisStatement : Prop :=
  ∀ B : SG → Prop,
    (∀ S : SG, S.FlowAdmissible → ¬ S.HasNZFlow 5 → ∃ M, Generated B M ∧ SwitchIso S M) →
    (∀ m : ℕ, 1 ≤ m → ∃ (W : Finset (Fin (4 * m + 1) → Bool)) (F : (Fin (4 * m + 1) → Bool) → SG),
      (4 * m + 1).choose (2 * m) ≤ 2 * (4 * m + 1) * W.card ∧
      (∀ w ∈ W, B (F w) ∧ Fintype.card (F w).V = 20 * m + 2) ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ GraphIso (F w) (F w')) ∧
    ∀ N : ℕ, ∃ S, B S ∧ N < Fintype.card S.V

/-! ## Section 6: simple graphs of large girth -/

/-- Connected bipartite cubic graphs of arbitrarily large girth exist, together with a proper
3-edge-colouring. -/
def HighGirthStatement : Prop :=
  ∀ g : ℕ, ∃ H : SG, H.IsCubic ∧ H.IsConnected ∧ H.IsSimple ∧ H.IsBipartite ∧
    (∃ col, H.IsProperEdgeColouring col) ∧ H.GirthAtLeast g ∧ Nonempty H.V

/-- Proposition 6.1 (i): the graph `G^H` is simple, cubic, connected and bridgeless, and its
girth is at least the girth of `H`. -/
def ReplStructStatement : Prop :=
  ∀ (G H : SG) (o : H.V) (b : Fin 3 → H.E × Fin 2) (hb : H.IsStar o b)
    (num : G.E × Fin 2 → Fin 3) (γ : ℕ),
    G.IsCubic → G.IsConnected → G.IsBridgeless → G.IsNumbering num →
    H.IsCubic → H.IsConnected → H.IsSimple → H.IsBipartite → 4 ≤ γ → H.GirthAtLeast γ →
    (replace G H o b hb num).IsSimple ∧ (replace G H o b hb num).IsCubic ∧
    (replace G H o b hb num).IsConnected ∧ (replace G H o b hb num).IsBridgeless ∧
    (replace G H o b hb num).GirthAtLeast γ

/-- Proposition 6.1 (ii): `G^H` and `G` have the same nowhere-zero and circular flows. Here `H`
comes with a bipartition `c` and a proper 3-edge-colouring `col` (which exists by König's
theorem; the graphs `H` of `HighGirthStatement` carry one). -/
def ReplFlowStatement : Prop :=
  ∀ (G H : SG) (o : H.V) (b : Fin 3 → H.E × Fin 2) (hb : H.IsStar o b)
    (num : G.E × Fin 2 → Fin 3) (c : H.V → Bool) (col : H.E → Fin 3),
    G.IsCubic → G.IsNumbering num → H.IsCubic →
    (∀ e, c (H.graph.endAt e 0) ≠ c (H.graph.endAt e 1)) → H.IsProperEdgeColouring col →
    (∀ k : ℕ, (replace G H o b hb num).HasNZFlow k ↔ G.HasNZFlow k) ∧
    (∀ r : ℝ, (replace G H o b hb num).HasCircularFlow r ↔ G.HasCircularFlow r)

/-- Proposition 6.1. -/
def ReplacementStatement : Prop :=
  ∀ (G H : SG) (γ : ℕ), G.IsCubic → G.IsConnected → G.IsBridgeless →
    H.IsCubic → H.IsConnected → H.IsSimple → H.IsBipartite →
    (∃ col, H.IsProperEdgeColouring col) → Nonempty H.V → 4 ≤ γ → H.GirthAtLeast γ →
    ∃ T : SG, T.IsSimple ∧ T.IsCubic ∧ T.IsConnected ∧ T.IsBridgeless ∧ T.GirthAtLeast γ ∧
      (∀ k : ℕ, T.HasNZFlow k ↔ G.HasNZFlow k) ∧
      (∀ r : ℝ, T.HasCircularFlow r ↔ G.HasCircularFlow r)

/-- Theorem 1.6. -/
def GirthFamilyStatement : Prop :=
  ∀ n g : ℕ, 2 ≤ n → ∃ T : SG, T.IsSimple ∧ T.IsCubic ∧ T.IsConnected ∧ T.IsBridgeless ∧
    T.GirthAtLeast g ∧ T.IsFlowNumber 6 ∧ T.IsCircularFlowNumber (4 + 2 / n)

end SignedFlowSix
end GraphPuzzles
