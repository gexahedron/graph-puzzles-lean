module

public import GraphPuzzles.SignedFlowSix.Main

@[expose] public section

/-!
# Signed cubic graphs with flow number 6 and circular flow number close to 4: the results

*Graph Puzzles V.7-preview: Signed cubic graphs with flow number 6 and circular flow number
close to 4*. The definitions are in `Defs.lean`, every statement of the paper is a proposition
in `Statements.lean`, and `Main.lean` assembles the proofs. The results of the paper are
restated here, in the namespace `GraphPuzzles.SignedFlowSix.Claims`.

Only `theorem_1_5` has a hypothesis: the 6-flow theorem of Han, Li, Lu and Luo
(`BouchetBound`), which the paper cites for the upper bound `Φ - Φ_c ≤ 2`.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Claims

/-! ## The main results -/

/-- **Theorem 1.3 and Theorem 4.3.** For every `n ≥ 1` the signed graph `G_n` is a connected
bridgeless cubic graph of order `6n` with flow number `6` and circular flow number `4 + 2/n`;
moreover it has a circular `(4 + 2/n)`-flow. -/
theorem theorem_1_3 (n : ℕ) (hn : 1 ≤ n) :
    (gapGraph n).IsCubic ∧ (gapGraph n).IsConnected ∧ (gapGraph n).IsBridgeless ∧
    Fintype.card (gapGraph n).V = 6 * n ∧ (gapGraph n).IsFlowNumber 6 ∧
    (gapGraph n).IsCircularFlowNumber (4 + 2 / n) ∧ (gapGraph n).HasCircularFlow (4 + 2 / n) :=
  gapFamilyStatement n hn

/-- **Corollary 1.4 (i).** For `n ≥ 3` the graph `G_n` has `Φ - Φ_c > 1`. -/
theorem corollary_1_4_i (n : ℕ) (hn : 3 ≤ n) (k : ℕ) (r : ℝ)
    (hk : (gapGraph n).IsFlowNumber k) (hr : (gapGraph n).IsCircularFlowNumber r) :
    1 < (k : ℝ) - r :=
  conjecturesStatement.2.2.2 n hn k r hk hr

/-- **Corollary 1.4 (ii).** For `n ≥ 2` the graph `G_n` is flow-admissible, has no nowhere-zero
5-flow and is not switching equivalent to a member of `𝓜`. -/
theorem corollary_1_4_ii (n : ℕ) (hn : 2 ≤ n) :
    (gapGraph n).FlowAdmissible ∧ ¬ (gapGraph n).HasNZFlow 5 ∧
    ∀ M : SG, InM M → ¬ SwitchIso (gapGraph n) M :=
  conjecturesStatement.2.2.1 n hn

/-- **Conjecture 1.1 fails.** Not every flow-admissible signed cubic graph has
`Φ - Φ_c ≤ 1`. -/
theorem conjecture_1_1_false :
    ¬ ∀ (S : SG) (k : ℕ) (r : ℝ), S.IsCubic → S.FlowAdmissible → S.IsFlowNumber k →
      S.IsCircularFlowNumber r → (k : ℝ) - r ≤ 1 :=
  conjecturesStatement.1

/-- **Conjecture 1.2 fails.** Not every flow-admissible signed graph without a nowhere-zero
5-flow belongs to `𝓜`. -/
theorem conjecture_1_2_false : ¬ ∀ S : SG, S.FlowAdmissible → ¬ S.HasNZFlow 5 → InM S :=
  conjecturesStatement.2.1

/-- **Theorem 1.5.** Assuming the 6-flow theorem, the supremum of `Φ - Φ_c` over the
flow-admissible signed cubic graphs is `2`, and so is the supremum over the connected
bridgeless ones. -/
theorem theorem_1_5 (h6 : ∀ S : SG, S.FlowAdmissible → S.HasNZFlow 6) :
    IsLUB gapSet 2 ∧ IsLUB gapSetConn 2 :=
  supremumStatement h6

/-- **Theorem 1.5, lower bound.** Without any hypothesis: values of `Φ - Φ_c` arbitrarily
close to `2` occur among connected bridgeless signed cubic graphs. -/
theorem theorem_1_5_lower (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ gapSetConn, 2 - ε < x :=
  gapLowerStatement ε hε

/-- **Theorem 1.6.** For every `n ≥ 2` and every `g` there is a simple connected bridgeless
signed cubic graph of girth at least `g` with flow number `6` and circular flow number
`4 + 2/n`. -/
theorem theorem_1_6 (n g : ℕ) (hn : 2 ≤ n) :
    ∃ T : SG, T.IsSimple ∧ T.IsCubic ∧ T.IsConnected ∧ T.IsBridgeless ∧ T.GirthAtLeast g ∧
      T.IsFlowNumber 6 ∧ T.IsCircularFlowNumber (4 + 2 / n) :=
  girthFamilyStatement n g hn

/-- **Theorem 1.7.** For every `m ≥ 1` there is a set `W` of words of length `4m+1` with
`2(4m+1)·|W| ≥ C(4m+1, 2m)` whose rings `R_w` have pairwise non-isomorphic underlying graphs,
have order `20m+2`, and are cubic, connected, bridgeless and irreducible with flow number
`6`. -/
theorem theorem_1_7 (m : ℕ) (hm : 1 ≤ m) :
    ∃ W : Finset (Fin (4 * m + 1) → Bool),
      (4 * m + 1).choose (2 * m) ≤ 2 * (4 * m + 1) * W.card ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ GraphIso (wordRing w) (wordRing w')) ∧
      ∀ w ∈ W, Fintype.card (wordRing w).V = 20 * m + 2 ∧ (wordRing w).IsCubic ∧
        (wordRing w).IsConnected ∧ (wordRing w).IsBridgeless ∧ Irreducible (wordRing w) ∧
        (wordRing w).IsFlowNumber 6 :=
  countStatement m hm

/-- **Corollary 5.5.** If every flow-admissible signed graph without a nowhere-zero 5-flow is
switching equivalent to a graph generated from a class `B` by vertex- and edge-extensions,
then for every `m ≥ 1` the class `B` contains at least `C(4m+1, 2m) / (8m+2)` graphs of order
`20m+2` with pairwise non-isomorphic underlying graphs. In particular `B` has members of
arbitrarily large order, so no finite `B` suffices. -/
theorem corollary_5_5 (B : SG → Prop)
    (hB : ∀ S : SG, S.FlowAdmissible → ¬ S.HasNZFlow 5 → ∃ M, Generated B M ∧ SwitchIso S M) :
    (∀ m : ℕ, 1 ≤ m →
      ∃ (W : Finset (Fin (4 * m + 1) → Bool)) (F : (Fin (4 * m + 1) → Bool) → SG),
        (4 * m + 1).choose (2 * m) ≤ 2 * (4 * m + 1) * W.card ∧
        (∀ w ∈ W, B (F w) ∧ Fintype.card (F w).V = 20 * m + 2) ∧
        ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ GraphIso (F w) (F w')) ∧
    ∀ N : ℕ, ∃ S, B S ∧ N < Fintype.card S.V :=
  basisStatement B hB

/-! ## The lemmas -/

/-- **Lemma 2.1.** -/
theorem lemma_2_1 : BelowFourStatement := belowFourStatement

/-- **Lemma 2.2.** -/
theorem lemma_2_2 : RingFlowStatement := ringFlowStatement

/-- **Lemma 3.1 and Proposition 3.6 (i).** -/
theorem lemma_3_1 : RingStructureStatement := ringStructureStatement

/-- **Lemma 3.2.** -/
theorem lemma_3_2 : DigonStatement := digonStatement

/-- **Lemma 3.3.** -/
theorem lemma_3_3 : FrameStatement := frameStatement

/-- **Lemma 3.4.** -/
theorem lemma_3_4 : SymmetryStatement := symmetryStatement

/-- **Lemma 3.5 (i).** -/
theorem lemma_3_5_i : IntegerObstructionStatement := integerObstructionStatement

/-- **Lemma 3.5 (ii).** -/
theorem lemma_3_5_ii : IntegerFlowStatement := integerFlowStatement

/-- **Proposition 3.6 (ii), (iii).** -/
theorem proposition_3_6 : RingFlowNumberStatement := ringFlowNumberStatement

/-- **Lemma 4.1.** -/
theorem lemma_4_1 : SeparationStatement := separationStatement

/-- **Lemma 4.2.** -/
theorem lemma_4_2 : RowsStatement := rowsStatement

/-- **Lemma 5.1.** -/
theorem lemma_5_1 : BalancedCutStatement := balancedCutStatement

/-- **Lemma 5.2.** -/
theorem lemma_5_2 : ExtensionStatement := extensionStatement

/-- **Lemma 5.3.** -/
theorem lemma_5_3 : GeneratedStatement := generatedStatement

/-- **Theorem 5.4.** -/
theorem theorem_5_4 : IrreducibleRingsStatement := irreducibleRingsStatement

/-- The underlying graph of `R_w` determines `w` up to rotations and reflections (proof of
Theorem 1.7). -/
theorem word_recovery : WordRecoveryStatement := wordRecoveryStatement

/-- **Proposition 6.1.** -/
theorem proposition_6_1 : ReplacementStatement := replacementStatement

/-- Connected simple bipartite cubic graphs of arbitrarily large girth with a proper
3-edge-colouring exist (the paper cites Weiss; here they are built by iterated covers). -/
theorem high_girth : HighGirthStatement := highGirthStatement

end Claims
end SignedFlowSix
end GraphPuzzles
