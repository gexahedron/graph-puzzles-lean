module

public import GraphPuzzles.FlowPolynomial.Best
public import GraphPuzzles.FlowPolynomial.Subspaces
public import GraphPuzzles.FlowPolynomial.SignLemma
public import GraphPuzzles.FlowPolynomial.Golden
public import GraphPuzzles.FlowPolynomial.Equality
public import GraphPuzzles.FlowPolynomial.PaperTheta
public import GraphPuzzles.FlowPolynomial.PaperProjection
public import GraphPuzzles.FlowPolynomial.PaperMultipole
public import GraphPuzzles.FlowPolynomial.PaperTwoCut
public import GraphPuzzles.FlowPolynomial.PaperRemarks
public import GraphPuzzles.FlowPolynomial.BlanusaPoly
public import GraphPuzzles.FlowPolynomial.BlanusaAut

@[expose] public section

/-!
# Checked statements: *Golden inequalities and snark flow polynomials* (GP V.4)

Graphs are `GraphPuzzles.LoopMultigraph`s: finite, loops and parallel edges allowed.  A cubic
multigraph is one with `G.degree v = 3` for every vertex; "no proper 3-edge-colouring" is
`¬ ∃ g : E → Color, G.ProperOff ∅ g` with `Color = F₂ × F₂`, the project's definition.  The flow
polynomial `flowPoly G : ℤ[X]` is characterised by `flowPoly_eval_card`: its value at `|A|` is
the number of nowhere-zero `A`-flows of `G`, for every finite abelian group `A`.

Numbering follows the paper.  Every statement below depends only on `propext`,
`Classical.choice` and `Quot.sound` (see `Audit.lean`).  The factor `5` of Theorem 240
(AK18, Theorem 1.2) is proved in `GraphPuzzles/AK18/`; this file states the implication
`5 ∣ F_G(0) → 240 ∣ F_G(0)`, and `Final.theorem_240` is the unconditional statement.
`Final.theorem_golden_strict_of_tait` derives strictness for snarks under the hypothesis
of Tait's form of the four-colour theorem.  Planarity is `Planarity.IsPlanar`
(a rotation system satisfying Euler's formula).  In Theorem golden and Corollary
conjugate-eq the direction "planar ⇒ equality" is the golden identity of AK19.  The statements
`theorem_golden'` and `corollary_conjugate_eq'` below take it as the hypothesis
`GoldenIdentityStatement`. The proof is `GoldenIdentity.Claims.golden_identity`,
and `Final.lean` discharges the hypothesis: `Final.theorem_golden` and
`Final.corollary_conjugate_eq` are unconditional.  The directions "equality ⇒ planar" are proved
here without the golden identity.  See `README.md`.

Paper notions: a snark is `IsSnarkMultigraph` (connected, bridgeless, cubic, no proper
`3`-edge-colouring); a simple graph is `Planarity.IsSimple`; a theta graph is
`IsSpanningTheta` (three internally disjoint paths `IsPathES`), `Θ_{u,v}(G)` is `thetaUV G u v`
and `Θ(G)` is `thetaCount G`; a Hamiltonian cycle is `IsHamiltonianCycle`; `G - M` is
`restrictTo G Mᶜ`; components are `Component` (classes of the adjacency relation of
`Planarity.numComponents`), the cycle rank `|E| - |V| + c` is `cycleRank`, and admissible
matchings are `IsAdmissible`.  Suppressing the vertex `w = endAt e (rev i)` of degree `2` is the
contraction `Planarity.contract G e i he` (it deletes `w`; the other edge at `w` now joins the
two other ends).

Golden ratio: `phi = (1 + √5)/2`, `a = 2 - phi`, `b = 3 - phi`, and `evR P x = aeval x P`.
Multipoles (Section 6): a multipole is a multigraph `G` on `V` with dangling edges `D`, the
dangling edge `d` attached at `att d`; `graphA G att` is `A(P)` (the free ends joined at a new
hub) and `graphB G att` is `B(P)` (two copies of `G`, corresponding dangling edges joined);
`IsCubicMP G att` says every vertex meets three edge-ends, dangling edges included; `Dval G att`
is `D(P) = L(P) - W(P)` with `L(P) = (-1)^{|E|+|D|+|V|+1} phi^{|E(A(P))|} F_{A(P)}(b)` and
`W(P) = (-1)^{|D|+1} F_{B(P)}(a)`.  For cubic `P`, `|E| + |D| + |V| + 1 ≡ (|V|+|D|)/2 - 1`
(mod 2), so this is the paper's `L`.  `graphPp`/`attPp` is `P'`, `graphY`/`attY` is `Y` and
`graphZ`/`attZ` is `Z` of Lemma recurrence, for the distinguished dangling edges `inr _`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.FlowPolynomial.Claims

open GraphPuzzles GraphPuzzles.FlowPolynomial GraphPuzzles.LoopMultigraph Polynomial

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Section 2: the flow polynomial -/

/-- **Section 2** (Tutte 1954).  `F_G(|A|)` is the number of nowhere-zero `A`-flows, for every
finite abelian group `A`. -/
theorem flowPoly_eval_card' (G : LoopMultigraph V E) (A : Type) [AddCommGroup A] [Finite A] :
    (flowPoly G).eval (Nat.card A : ℤ) = nzCount A G :=
  flowPoly_eval_card G A

/-- **(eq:dc)** Deletion–contraction for an edge that is not a loop. -/
theorem flowPoly_dc (G : LoopMultigraph V E) (e : E) (he : G.endAt e 0 ≠ G.endAt e 1) :
    flowPoly G = flowPoly (contractEdge G e) - flowPoly (deleteEdge G e) :=
  flowPoly_delete_contract G e he

/-- **Section 2.** A multigraph with a bridge has flow polynomial `0`. -/
theorem flowPoly_bridge (G : LoopMultigraph V E) (hG : ¬ G.IsBridgeless) : flowPoly G = 0 :=
  flowPoly_eq_zero_of_not_bridgeless hG

/-- **Section 6, suppression**: suppressing a vertex `w = endAt e (rev i)` of degree `2` that
carries no loop (`e` is not a loop) does not change the flow polynomial. -/
theorem flowPoly_suppression (G : LoopMultigraph V E) (e : E) (i : Fin 2)
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) (h2 : G.degree (G.endAt e (Fin.rev i)) = 2) :
    flowPoly (Planarity.contract G e i he) = flowPoly G :=
  flowPoly_suppress_two G e i he h2

/-- **(eq:digon)**: let the vertex `w = endAt e₁ (rev i)` of degree `3` be joined to
`z = endAt e₁ i ≠ w` by two parallel edges `e₁ ≠ e₂`, and let `G'` be obtained by deleting `w`
and joining `z` to the other end of the third edge at `w` (contract `e₁` in `G - e₂`).  Then
`F_G = (q - 2) F_{G'}`. -/
theorem flowPoly_digon' (G : LoopMultigraph V E) {e₁ e₂ : E} (h12 : e₁ ≠ e₂) (i : Fin 2)
    (he : G.endAt e₁ i ≠ G.endAt e₁ (Fin.rev i))
    (h2 : G.endAt e₂ 0 = G.endAt e₁ i ∧ G.endAt e₂ 1 = G.endAt e₁ (Fin.rev i) ∨
      G.endAt e₂ 0 = G.endAt e₁ (Fin.rev i) ∧ G.endAt e₂ 1 = G.endAt e₁ i)
    (h3 : G.degree (G.endAt e₁ (Fin.rev i)) = 3) :
    flowPoly G = (X - 2) * flowPoly (Planarity.contract (deleteEdge G e₂) ⟨e₁, h12⟩ i he) :=
  flowPoly_digon_rule G h12 i he h2 h3

/-- **Section 1, remark on the upper golden inequality**: a multigraph with a bridge satisfies
`F_G(φ + 2) = φ^m F_G(φ + 1)²` (both sides vanish), and there is a non-planar cubic graph with a
bridge (`bridgedK33`: two copies of `K₃,₃` with an edge subdivided, joined by an edge). -/
theorem upper_conjecture_bridges :
    (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : LoopMultigraph V E), ¬ G.IsBridgeless →
        evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2) ∧
      Planarity.IsSimple bridgedK33 ∧ (∀ v, bridgedK33.degree v = 3) ∧
      ¬ bridgedK33.IsBridgeless ∧ ¬ Planarity.IsPlanar bridgedK33 :=
  ⟨upper_conjecture_bridge_remark.1, bridgedK33_simple, upper_conjecture_bridge_remark.2⟩

/-! ### Section 3: the sign lemma of Agol and Krushkal -/

/-- **(eq:ak)**, AK16 Lemma 3.3(1).  For a multigraph `K` with four terminals, the graphs
`H₁ = akH1 K p`, `H₂ = akH2 K p`, `H₃ = akH3 K p` of AK16 Figure 6 satisfy
`(-1)^{b₁(H₁)+1} (F_{H₁}(a) + φ F_{H₂}(a) + φ² F_{H₃}(a)) ≥ 0` at `a = 2 - φ`, where `b₁` is the
cycle rank.  For connected `H₁`, `b₁(H₁) + 1 ≡ |V(H₁)| - |E(H₁)|` (mod 2), which is the paper's
form; with `b₁` no connectedness is needed. -/
theorem ak16_lemma_3_3 (K : LoopMultigraph V E) (p : Fin 4 → V) :
    0 ≤ (-1 : ℝ) ^ (b1 (akH1 K p) + 1) *
      (evR (flowPoly (akH1 K p)) aG + phi * evR (flowPoly (akH2 K p)) aG +
        phi ^ 2 * evR (flowPoly (akH3 K p)) aG) :=
  ak_sign_lemma _ K p rfl

/-- **(eq:ak)** in the paper's form: for connected `H₁`, the combination is zero or has the sign
`(-1)^{|V(H₁)| - |E(H₁)|}`. -/
theorem ak_sign_lemma_connected (K : LoopMultigraph V E) (p : Fin 4 → V)
    (hconn : (akH1 K p).IsConnected) :
    0 ≤ (-1 : ℝ) ^ ((Fintype.card (V ⊕ Fin 2) : ℤ) - Fintype.card (E ⊕ Fin 5)) * akSum K p :=
  ak_sign_connected K p hconn

/-- **Section 6, remark after (eq:ak)**: connectedness is needed.  For `K` edgeless on three
vertices and terminals `x₁ = y₂ = 0`, `x₂ = y₁ = 1`, the graph `H₁` is disconnected and the
signed combination is `-φ < 0`. -/
theorem ak_sign_lemma_needs_connected :
    ¬ (akH1 akEx ![0, 1, 1, 0]).IsConnected ∧
      (-1 : ℝ) ^ ((Fintype.card (Fin 3 ⊕ Fin 2) : ℤ) - Fintype.card (Fin 0 ⊕ Fin 5)) *
        akSum akEx ![0, 1, 1, 0] < 0 :=
  ak_connectedness_needed

/-! ### Section 5: divisibility of `F_G(0)` and `F_G(8)` -/

/-- **Lemma small.**  For a cubic multigraph with no proper `3`-edge-colouring,
`(q-1)(q-2)(q-3)(q-4)` divides `F_G`. -/
theorem lemma_small (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    (X - 1) * (X - 2) * (X - 3) * (X - 4) ∣ flowPoly G :=
  small_dvd G hc hnc

/-- **Theorem 240**, unconditional part: `48 ∣ F_G(0)` for every cubic multigraph with no proper
`3`-edge-colouring. -/
theorem theorem_240_48 (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : (48 : ℤ) ∣ (flowPoly G).eval 0 :=
  dvd_48_eval_zero G hc hnc

/-- **Theorem 240**, assembly: the factor `5` (AK18, Theorem 1.2) gives `240 ∣ F_G(0)`. -/
theorem theorem_240_of_five (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) (h5 : (5 : ℤ) ∣ (flowPoly G).eval 0) :
    (240 : ℤ) ∣ (flowPoly G).eval 0 :=
  dvd_240_eval_zero_of_dvd_5 G hc hnc h5

/-- **Theorem 240**, best possible: every integer dividing `F_G(0)` for all cubic multigraphs
without proper `3`-edge-colouring divides `240 = F_{Petersen}(0)`. -/
theorem theorem_240_best {n : ℤ} (h : DividesAllSnarkValues n 0) : n ∣ 240 :=
  dvd_240_of_dividesAll h

/-- **Corollary 336**: `1680 ∣ F_G(8)` for every cubic multigraph with no proper
`3`-edge-colouring. -/
theorem corollary_336_1680 (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : (1680 : ℤ) ∣ (flowPoly G).eval 8 :=
  dvd_1680_eval_eight G hc hnc

/-- **Corollary 336**, the weaker statement `336 ∣ F_G(8)`. -/
theorem corollary_336 (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) : (336 : ℤ) ∣ (flowPoly G).eval 8 :=
  dvd_336_eval_eight G hc hnc

/-- **Corollary 336**, subspace form: `F_G(8) = 168 N`, where `N` is the number of
`3`-dimensional subspaces of the binary cycle space whose supports cover `E(G)`. -/
theorem corollary_336_subspaces (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    (flowPoly G).eval 8 =
      168 * Nat.card {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W} :=
  eval_eight_eq_168_mul_card G hc hnc

/-- **Corollary 336**, subspace form: `N` is a multiple of `10`. -/
theorem corollary_336_subspaces_ten (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    10 ∣ Nat.card {W : Submodule F₂ (E → F₂) // IsCoveringSubspace G W} :=
  ten_dvd_card_coveringSubspaces G hc hnc

/-- **Corollary 336**, best possible: every integer dividing `F_G(8)` for all cubic multigraphs
without proper `3`-edge-colouring divides `1680` (Petersen graph and first Blanuša snark). -/
theorem corollary_336_best {n : ℤ} (h : DividesAllSnarkValues n 8) : n ∣ 1680 :=
  dvd_1680_of_dividesAll h

/-- **Lemma theta** (paper form): if `G` is a simple non-Hamiltonian cubic graph, then
`Θ_{u,v}(G)` is even for every pair of distinct vertices `u, v`. -/
theorem lemma_theta (G : LoopMultigraph V E) (hs : Planarity.IsSimple G)
    (hc : ∀ v, G.degree v = 3) (hnh : ¬ ∃ J, IsHamiltonianCycle G J) {u v : V} (huv : u ≠ v) :
    Even (thetaUV G u v) :=
  lemma_theta_simple G hs hc hnh huv

/-- **Section 5**: `Θ(G) = ∑_{{u,v}} Θ_{u,v}(G)`, in ordered form (each spanning theta
subgraph has two ordered pairs of branch vertices). -/
theorem theta_count_eq_sum (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    2 * thetaCount G = ∑ p ∈ (Finset.univ : Finset V).offDiag, thetaUV G p.1 p.2 :=
  two_mul_thetaCount G hl

/-- **Section 5**: the cycle rank `b₁(H) = |E(H)| - |V(H)| + c(H)` is the dimension of the binary
cycle space, and `b₁(H) + |V(H)| = |E(H)| + c(H)`. -/
theorem cycle_rank_eq {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    (H : LoopMultigraph W F) :
    b1 H = cycleRank H ∧ b1 H + Fintype.card W = Fintype.card F + Planarity.numComponents H :=
  ⟨b1_eq_cycleRank H, b1_add_card H⟩

open Classical in
/-- **Lemma projection** (paper form): for every loopless cubic multigraph `G`,
`F_G(8) = ∑_{M admissible} 2^{b₁(G - M)} F_{G - M}(4)`. -/
theorem lemma_projection' (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : ∀ v, G.degree v = 3) :
    (flowPoly G).eval 8 = ∑ M ∈ Finset.univ.filter (IsAdmissible G),
      (2 : ℤ) ^ cycleRank (restrictTo G Mᶜ) * (flowPoly (restrictTo G Mᶜ)).eval 4 :=
  lemma_projection G hl hc

/-- **Proof of Lemma mod16**: a loopless cubic multigraph with no proper `3`-edge-colouring (in
particular a simple snark) is non-Hamiltonian. -/
theorem snark_not_hamiltonian (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : ∀ v, G.degree v = 3) (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    ¬ ∃ J, IsHamiltonianCycle G J :=
  not_hamiltonian G hl hc hnc

/-- **Lemma mod16** (paper form): for every simple snark `G`,
`F_G(8) ≡ 8 Θ(G) ≡ 0 (mod 16)`. -/
theorem lemma_mod16 (G : LoopMultigraph V E) (hs : Planarity.IsSimple G)
    (hG : IsSnarkMultigraph G) :
    (flowPoly G).eval 8 ≡ 8 * (thetaCount G : ℤ) [ZMOD 16] ∧
      8 * (thetaCount G : ℤ) ≡ 0 [ZMOD 16] :=
  lemma_mod16_simple G hs hG

/-- **(eq:petersen)** (Jacobsen–Salas): the flow polynomial of the Petersen graph. -/
theorem petersen_flow_polynomial :
    flowPoly LoopMultigraph.petersen = (X - 1) * (X - 2) * (X - 3) * (X - 4) * (X ^ 2 - 5 * X + 10) :=
  flowPoly_petersen

/-- The Petersen graph is cubic and has no proper `3`-edge-colouring, and `F(0) = 240`,
`F(8) = 1680 · 17`. -/
theorem petersen_values :
    (∀ v : Fin 10, LoopMultigraph.petersen.degree v = 3) ∧ (¬ ∃ g : Fin 15 → Color, LoopMultigraph.petersen.ProperOff ∅ g) ∧
      (flowPoly LoopMultigraph.petersen).eval 0 = 240 ∧ (flowPoly LoopMultigraph.petersen).eval 8 = 1680 * 17 :=
  ⟨petersen_cubic, petersen_not_colourable, flowPoly_petersen_eval_zero,
    flowPoly_petersen_eval_eight⟩

/-- The first Blanuša snark is cubic, has no proper `3`-edge-colouring, and
`F(8) = 1680 · 11896`. -/
theorem blanusa_values :
    (∀ v : Fin 18, blanusa.degree v = 3) ∧ (¬ ∃ g : Fin 27 → Color, blanusa.ProperOff ∅ g) ∧
      (flowPoly blanusa).eval 8 = 1680 * 11896 :=
  ⟨blanusa_cubic, blanusa_not_colourable, flowPoly_blanusa_evals.2.2⟩

/-- **Proof of Corollary 336**: the flow polynomial of the first Blanuša snark (the graph
`blanusa`; its automorphism group has order `8` by `blanusa_identification`). -/
theorem blanusa_flow_polynomial :
    flowPoly blanusa = (X - 1) * (X - 2) * (X - 3) * (X - 4) *
      (X ^ 6 - 17 * X ^ 5 + 128 * X ^ 4 - 549 * X ^ 3 + 1423 * X ^ 2 - 2126 * X + 1440) :=
  flowPoly_blanusa

/-- The degree of a flow polynomial is at most the cycle rank. -/
theorem flowPoly_natDegree_le_b1 (G : LoopMultigraph V E) : (flowPoly G).natDegree ≤ b1 G :=
  natDegree_flowPoly_le_b1 G

/-! ### Section 6: multipoles and the functional `D` -/

/-- **Lemma bridges** (the direction used in the proofs): if `A(P)` has a bridge, so has
`B(P)`. -/
theorem lemma_bridges {D : Type*} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D → V) (h : ¬ (graphA G att).IsBridgeless) : ¬ (graphB G att).IsBridgeless :=
  not_bridgeless_graphB G att h

/-- **Lemma bridges** (paper form): for a connected multipole with at least one dangling edge,
`A(P)` and `B(P)` are connected, and `B(P)` has a bridge if and only if `A(P)` has one.  (Cubicity
is not needed.) -/
theorem lemma_bridges' {D : Type*} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D → V) (hG : G.IsConnected) (hD : Nonempty D) :
    (graphA G att).IsConnected ∧ (graphB G att).IsConnected ∧
      (¬ (graphB G att).IsBridgeless ↔ ¬ (graphA G att).IsBridgeless) :=
  lemma_bridges_full G att hG hD

/-- **Lemma d3** (eq:d3-poly): `(q - 1)(q - 2) F_{B(P)} = F_{A(P)}²` for every `3`-pole. -/
theorem lemma_d3 {D : Type*} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E) (att : D → V)
    (hD : Fintype.card D = 3) :
    (X - 1) * (X - 2) * flowPoly (graphB G att) = flowPoly (graphA G att) ^ 2 :=
  flowPoly_graphB_three G att hD

/-- **Lemma d3** (eq:d3-gap): for every cubic `3`-pole `P` (connected or not),
`D(P) = (-φ)^{|E(A(P))|} F_{A(P)}(b) - F_{A(P)}(a)²`. -/
theorem lemma_d3_gap {D : Type*} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D → V) (hD : Fintype.card D = 3) (hcub : IsCubicMP G att) :
    Dval G att = (-phi) ^ Fintype.card (E ⊕ D) * evR (flowPoly (graphA G att)) bG -
      evR (flowPoly (graphA G att)) aG ^ 2 :=
  Dval_three_cubic G att hD hcub

/-- **(eq:cut)** for `|S| = 2` (Jackson): `(q - 1) F_{B(P)} = F_{A(P)}²` for every `2`-pole.
This is the identity behind Lemma sign-and-cut and the descent step of the equality case. -/
theorem cut_formula_two {D : Type*} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D → V) (hD : Fintype.card D = 2) :
    (X - 1) * flowPoly (graphB G att) = flowPoly (graphA G att) ^ 2 :=
  flowPoly_graphB_two G att hD

/-- **Lemma recurrence (i)** (eq:split): `D(P') = phi D(P)`. -/
theorem lemma_recurrence_split {D : Type*} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D ⊕ Unit → V) : Dval (graphPp G att) (attPp att) = phi * Dval G att :=
  Dval_graphPp G att

/-- **Lemma recurrence (ii)** (eq:merge): `D(Y) = phi D(P) + phi² D(Z) + T` with
`T = (-1)^{|D(Y)|} (F_{B(Y)}(a) + phi F_{B(P)}(a) + phi² F_{B(Z)}(a))`, and `T ≥ 0` if the
internal graph of `P` is connected. -/
theorem lemma_recurrence_merge {D : Type*} [Fintype D] [DecidableEq D] (G : LoopMultigraph V E)
    (att : D ⊕ Fin 2 → V) :
    Dval (graphY G att) (attY att) =
        phi * Dval G att + phi ^ 2 * Dval (graphZ G att) (attZ att) + Tval G att ∧
      (G.IsConnected → 0 ≤ Tval G att) :=
  ⟨Dval_graphY G att, Tval_nonneg G att⟩

/-- **Proposition fragment-nonneg**: every connected cubic multipole with at least one dangling
edge satisfies `D(P) ≥ 0`. -/
theorem proposition_fragment_nonneg {D : Type*} [Fintype D] [DecidableEq D]
    (G : LoopMultigraph V E) (att : D → V) (hcub : IsCubicMP G att) (hconn : G.IsConnected)
    (hD : Nonempty D) : 0 ≤ Dval G att :=
  fragment_nonneg _ G att rfl hcub hconn hD

/-! ### Section 7: the lower golden inequality -/

/-- **Theorem golden** (eq:golden), the inequality: for every bridgeless cubic multigraph `G`
with `m` edges, `F_G(2 - phi)² ≤ (-phi)^m F_G(3 - phi)`, where `phi = (1 + √5)/2`. -/
theorem theorem_golden_inequality (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    Polynomial.aeval (2 - phi) (flowPoly G) ^ 2 ≤
      (-phi) ^ Fintype.card E * Polynomial.aeval (3 - phi) (flowPoly G) :=
  golden_inequality G hcub hb

/-! ### Section 7: the equality case -/

/-- **Wakelin's theorem** (Wak94, as used in Section 7): the flow polynomial of a bridgeless
multigraph has no zero below `1`; `(-1)^{b₁} F_G(q) > 0` for `q < 1`. -/
theorem wakelin_theorem (G : LoopMultigraph V E) (hb : G.IsBridgeless) {q : ℝ} (hq : q < 1) :
    0 < (-1 : ℝ) ^ b1 G * evR (flowPoly G) q :=
  wakelin G hb hq

/-- **Lemma sign-and-cut** (eq:two-cut).  For a two-edge cut `{e₁, e₂}` of a bridgeless cubic
multigraph `G` (`IsTwoCut G c e₁ e₂`: every other edge has ends of one colour of `c`, and
`e₁ ≠ e₂` join the two colours), the sides closed by a new edge, `T.G₁` and `T.G₂`, are
bridgeless cubic multigraphs with fewer vertices, `(q - 1) F_G = F_{G₁} F_{G₂}` and
`|E(G)| = |E(G₁)| + |E(G₂)|`. -/
theorem lemma_sign_and_cut {c : V → Bool} {e₁ e₂ : E} {G : LoopMultigraph V E}
    (T : IsTwoCut G c e₁ e₂) (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless) :
    (X - 1) * flowPoly G = flowPoly T.G₁ * flowPoly T.G₂ ∧
      Fintype.card E = Fintype.card ({e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = true} ⊕ Unit) +
        Fintype.card ({e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = false} ⊕ Unit) ∧
      (∀ v, T.G₁.degree v = 3) ∧ (∀ v, T.G₂.degree v = 3) ∧
      T.G₁.IsBridgeless ∧ T.G₂.IsBridgeless ∧
      Fintype.card ({x // c x = true} ⊕ Empty) < Fintype.card V ∧
      Fintype.card ({x // c x = false} ⊕ Empty) < Fintype.card V := by
  refine ⟨T.flowPoly_twoCut, ?_, T.cubic_G₁ hcub, T.cubic_G₂ hcub, T.bridgeless_G₁ hb,
    T.bridgeless_G₂ hb, T.card_G₁_lt, T.card_G₂_lt⟩
  simp only [Fintype.card_sum, Fintype.card_unit]
  have := T.card_edges_twoCut
  omega

/-- **Lemma sign-and-cut** (paper form).  Let `G` be a connected bridgeless cubic multigraph and
`{e₁, e₂}` a `2`-edge cut (`e₁ ≠ e₂`, `G - {e₁, e₂}` disconnected).  Then there is a
two-colouring `c` exhibiting the cut (`T : IsTwoCut G c e₁ e₂`) such that: the components of
`G - {e₁, e₂}` are the two colour classes, so there are exactly two; each of `e₁, e₂` has one end
in each component; the two ends in the same component are distinct (`T.attX 0 ≠ T.attX 1`,
`T.attY 0 ≠ T.attY 1`); and adding to each component a new edge between these ends gives
connected bridgeless cubic multigraphs `T.G₁`, `T.G₂` with `|E(G)| = |E(G₁)| + |E(G₂)|` and
`(q - 1) F_G = F_{G₁} F_{G₂}`. -/
theorem lemma_sign_and_cut' {G : LoopMultigraph V E} (hconn : G.IsConnected)
    (hb : G.IsBridgeless) (hcub : ∀ v, G.degree v = 3) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (hcut : ¬ (restrictTo G ({e₁, e₂}ᶜ)).IsConnected) :
    ∃ c, ∃ T : IsTwoCut G c e₁ e₂,
      (∀ x y, compOf (restrictTo G ({e₁, e₂}ᶜ)) x = compOf (restrictTo G ({e₁, e₂}ᶜ)) y ↔
        c x = c y) ∧
      Planarity.numComponents (restrictTo G ({e₁, e₂}ᶜ)) = 2 ∧
      (∀ e, e = e₁ ∨ e = e₂ → compOf (restrictTo G ({e₁, e₂}ᶜ)) (G.endAt e 0) ≠
        compOf (restrictTo G ({e₁, e₂}ᶜ)) (G.endAt e 1)) ∧
      T.attX 0 ≠ T.attX 1 ∧ T.attY 0 ≠ T.attY 1 ∧
      T.G₁.IsConnected ∧ T.G₂.IsConnected ∧ T.G₁.IsBridgeless ∧ T.G₂.IsBridgeless ∧
      (∀ v, T.G₁.degree v = 3) ∧ (∀ v, T.G₂.degree v = 3) ∧
      Fintype.card E = Fintype.card ({e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = true} ⊕ Unit) +
        Fintype.card ({e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = false} ⊕ Unit) ∧
      (X - 1) * flowPoly G = flowPoly T.G₁ * flowPoly T.G₂ :=
  lemma_sign_and_cut_full hconn hb hcub hne hcut

/-- A connected bridgeless multigraph that is not `3`-edge-connected has a two-edge cut. -/
theorem exists_two_cut (G : LoopMultigraph V E) (hconn : G.IsConnected) (hb : G.IsBridgeless)
    (h3 : ¬ Planarity.IsThreeEdgeConnected G) : ∃ c e₁ e₂, IsTwoCut G c e₁ e₂ :=
  exists_twoCut hconn hb h3

/-- **Multiplicativity of `Q` over a two-edge cut**: `Q(G) = Q(G₁) Q(G₂)`, so `Δ(G) = 0` forces
`Δ(G₁) = Δ(G₂) = 0`; and `G` is planar if `G₁` and `G₂` are (the `2`-sum). -/
theorem two_cut_gap_and_planar {c : V → Bool} {e₁ e₂ : E} {G : LoopMultigraph V E}
    (T : IsTwoCut G c e₁ e₂) (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless) :
    (aG - 1) ^ 2 * gapL G = gapL T.G₁ * gapL T.G₂ ∧
      (aG - 1) ^ 2 * gapR G = gapR T.G₁ * gapR T.G₂ ∧
      (gap G = 0 → gap T.G₁ = 0 ∧ gap T.G₂ = 0) ∧
      (Planarity.IsPlanar T.G₁ → Planarity.IsPlanar T.G₂ → Planarity.IsPlanar G) :=
  ⟨T.gapL_twoCut, T.gapR_twoCut, T.gap_eq_zero_of_twoCut hcub hb,
    T.isPlanar_of_twoCut_sides hb⟩

/-- **Multiplicativity of `Q` over components**: for a split of a bridgeless cubic `G` along a
union of components, `Δ(G) = 0` iff `Δ = 0` on both parts. -/
theorem gap_split (G : LoopMultigraph V E) (p : V → Prop) [DecidablePred p]
    (hp : ∀ e, p (G.endAt e 0) ↔ p (G.endAt e 1)) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    gap G = 0 ↔ gap (part G p hp) = 0 ∧
      gap (part G (fun v ↦ ¬ p v) (not_closed G p hp)) = 0 :=
  gap_eq_zero_iff_split G p hp hcub hb

/-- A loopless `3`-edge-connected cubic multigraph is simple or `Θ₃`. -/
theorem simple_or_theta3 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : Planarity.IsThreeEdgeConnected G) :
    Planarity.IsSimple G ∨ Nonempty (EndpointIso Planarity.Theta3 G) :=
  simple_or_theta hcub hl h3

/-- **The descent (eq:descent).**  Let `e₀ = uv` be an edge of a simple `3`-edge-connected cubic
multigraph `G`, with local data `N` (the other edges at `u` and `v`).  The graph `H = N.descH hs`
(`G - uv` with `u`, `v` suppressed) is a bridgeless cubic multigraph with `|V(H)| = |V(G)| - 2`,
`φ³ Δ(H) ≤ Δ(G)`, and `G - uv` is planar if `H` is. -/
theorem descent {G : LoopMultigraph V E} {e₀ : E} (N : EdgeNbhd G e₀)
    (hcub : ∀ v, G.degree v = 3) (hs : Planarity.IsSimple G)
    (h3 : Planarity.IsThreeEdgeConnected G) :
    phi ^ 3 * gap (N.descH hs) ≤ gap G ∧ (∀ v, (N.descH hs).degree v = 3) ∧
      (N.descH hs).IsBridgeless ∧
      Fintype.card ((EdgeNbhd.VP (G := G) (e₀ := e₀) ⊕ Empty) ⊕ Empty) + 2 = Fintype.card V ∧
      (Planarity.IsPlanar (N.descH hs) → Planarity.IsPlanar (Planarity.deleteEdge G e₀)) :=
  ⟨N.gap_descent hs hcub h3, N.cubic_descH hs hcub, N.bridgeless_descH hs h3, N.card_descH hs,
    N.isPlanar_deleteEdge_of_descH hs hcub⟩

/-- Every edge of a loopless cubic multigraph has local data. -/
theorem edgeNbhd_nonempty (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (e₀ : E) : Nonempty (EdgeNbhd G e₀) :=
  nonempty_edgeNbhd G hcub hl e₀

/-- **`K₃,₃`**: `F_{K₃,₃}(q) = (q - 1)(q - 2)(q² - 6q + 10)` and `Δ(K₃,₃) = 2φ`. -/
theorem k33_flow_and_gap :
    flowPoly Planarity.K33 = (X - 1) * (X - 2) * (X ^ 2 - 6 * X + 10) ∧
      gap Planarity.K33 = 2 * phi :=
  ⟨flowPoly_K33, gap_K33⟩

/-- **Theorem golden, equality only if planar** (unconditional): a bridgeless cubic multigraph
with `(-φ)^m F_G(3 - φ) = F_G(2 - φ)²` is planar. -/
theorem theorem_golden_equality_planar (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless)
    (h : (-phi) ^ Fintype.card E * evR (flowPoly G) bG = evR (flowPoly G) aG ^ 2) :
    Planarity.IsPlanar G :=
  isPlanar_of_gap_eq_zero G hcub hb ((gap_eq_zero_iff G).mpr h)

/-- **Theorem golden** (gp5_4): for every bridgeless cubic multigraph `G` with `m` edges,
`F_G(2 - φ)² ≤ (-φ)^m F_G(3 - φ)`, with equality if and only if `G` is planar.  The direction
"planar ⇒ equality" is the golden identity (AK19 (7.1)), the hypothesis `hgold`. -/
theorem theorem_golden' (hgold : GoldenIdentityStatement) (G : LoopMultigraph V E)
    (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless) :
    evR (flowPoly G) aG ^ 2 ≤ (-phi) ^ Fintype.card E * evR (flowPoly G) bG ∧
      ((-phi) ^ Fintype.card E * evR (flowPoly G) bG = evR (flowPoly G) aG ^ 2 ↔
        Planarity.IsPlanar G) :=
  theorem_golden hgold G hcub hb

/-- **The Galois conjugation** of `ℚ(√5)` (`φ ↦ -φ⁻¹`): for `P ∈ ℤ[q]`,
`(-φ)^m P(3 - φ) = P(2 - φ)²` iff `P(φ + 2) = φ^m P(φ + 1)²`. -/
theorem galois_conjugation (P : ℤ[X]) (m : ℕ) :
    (-phi) ^ m * evR P bG = evR P aG ^ 2 ↔ evR P (phi + 2) = phi ^ m * evR P (phi + 1) ^ 2 :=
  golden_conj_iff P m

/-- **Corollary conjugate-eq, only if** (unconditional), both forms. -/
theorem corollary_conjugate_eq_planar (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    (evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 →
        Planarity.IsPlanar G) ∧
      (|evR (flowPoly G) (phi + 2)| = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 →
        Planarity.IsPlanar G) :=
  ⟨isPlanar_of_conjugate_eq G hcub hb, isPlanar_of_abs_conjugate_eq G hcub hb⟩

/-- **Corollary conjugate-eq** (gp5_4): for every bridgeless cubic multigraph `G` with `m` edges,
`F_G(φ + 2) = φ^m F_G(φ + 1)²` iff `G` is planar, and the same with `|F_G(φ + 2)|`.  The
direction "planar ⇒ equality" is the golden identity, the hypothesis `hgold`. -/
theorem corollary_conjugate_eq' (hgold : GoldenIdentityStatement) (G : LoopMultigraph V E)
    (hcub : ∀ v, G.degree v = 3) (hb : G.IsBridgeless) :
    (evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 ↔
        Planarity.IsPlanar G) ∧
      (|evR (flowPoly G) (phi + 2)| = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 ↔
        Planarity.IsPlanar G) :=
  corollary_conjugate_eq hgold G hcub hb

/-! ### The Blanuša snark of the proof of Corollary 336 -/

/-- **The first Blanuša snark** (proof of Corollary 336: "the Blanuša snark of order `18` whose
automorphism group has order `8`").  The graph `blanusa`, whose flow polynomial is
`blanusa_flow_polynomial`, has `18` vertices (and `27` edges), is cubic and simple, is a snark
(connected, bridgeless, cubic, no proper `3`-edge-colouring), and its automorphism group has
exactly `8` elements.  The automorphism group `vertexAut G` consists of the vertex permutations
`σ` with `Adjacent G (σ u) (σ v) ↔ Adjacent G u v`, where `Adjacent G u v` says that some edge has
ends `u` and `v`; the edge-preserving automorphisms `EndpointIso blanusa blanusa` (vertex, edge
and end bijections compatible with `endAt`) are also exactly `8`. -/
theorem blanusa_identification :
    Fintype.card (Fin 18) = 18 ∧ (∀ v : Fin 18, blanusa.degree v = 3) ∧
      Planarity.IsSimple blanusa ∧ IsSnarkMultigraph blanusa ∧
      (¬ ∃ g : Fin 27 → Color, blanusa.ProperOff ∅ g) ∧
      Nat.card (vertexAut blanusa) = 8 ∧ Nat.card (EndpointIso blanusa blanusa) = 8 :=
  ⟨Fintype.card_fin 18, blanusa_cubic, blanusa_simple, blanusa_isSnark, blanusa_not_colourable,
    card_vertexAut_blanusa, card_endpointIso_blanusa⟩

end GraphPuzzles.FlowPolynomial.Claims
