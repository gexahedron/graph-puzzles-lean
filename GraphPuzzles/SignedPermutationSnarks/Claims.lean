module

public import GraphPuzzles.SignedPermutationSnarks.Main
public import GraphPuzzles.SignedPermutationSnarks.PetersenNumbers

@[expose] public section

/-!
# Nowhere-zero 5-flows on signed permutation snarks: the results

*Graph Puzzles V.8-preview: Nowhere-zero 5-flows on signed permutation snarks*. The definitions
are in `Defs.lean` and `DefsInduction.lean`, the statements shared by the parts of the proof are
propositions in `Statements.lean` and `StatementsInduction.lean`, and `Main.lean` assembles the
proofs. The results of the paper are restated here, in the namespace
`GraphPuzzles.SignedPermutationSnarks.Claims`.

The calculation of the two flow numbers of the exceptional Petersen signature
(Kompišová and Máčajová, Theorem 5) is proved in PetersenNumbers.lean.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Claims

open LoopMultigraph SignedFlowSix RemovableCircuits

/-! ## The main results -/

/-- **Theorem 1.2.** A flow-admissible signed permutation snark has a nowhere-zero `5`-flow,
unless it is isomorphic after switching to `P^σ`. A
permutation snark is a cubic graph without loops that has a display (two disjoint induced
circuits that cover the vertices) and no proper `3`-edge-colouring. -/
theorem theorem_1_2 (S : SG) (D : Display S.graph) (hcubic : S.IsCubic) (hloop : Loopless S)
    (hsnark : Uncolourable S) (hadm : S.FlowAdmissible) : S.HasNZFlow 5 ∨ IsPSigma S :=
  mainStatement S D hcubic hloop hsnark hadm

/-- **Corollary 1.3.** Every flow-admissible signed permutation
snark satisfies `Φ - Φ_c ≤ 1`. -/
theorem corollary_1_3 (S : SG)
    (D : Display S.graph) (hcubic : S.IsCubic) (hloop : Loopless S) (hsnark : Uncolourable S)
    (hadm : S.FlowAdmissible) (k : ℕ) (r : ℝ) (hk : S.IsFlowNumber k)
    (hr : S.IsCircularFlowNumber r) : (k : ℝ) - r ≤ 1 :=
  gapStatement petersenNumbers S D hcubic hloop hsnark hadm k r hk hr

/-- **Theorem 1.4.** The conclusion of Theorem 1.2 for flow-admissible signed cyclically
`5`-edge-connected cubic graphs with a display of odd length. -/
theorem theorem_1_4 (S : SG) (D : Display S.graph) (hcubic : S.IsCubic) (hloop : Loopless S)
    (hcyc : IsCyc5 S) (hodd : Odd D.A.edges.card) (hadm : S.FlowAdmissible) :
    S.HasNZFlow 5 ∨ IsPSigma S :=
  c5Statement S D hcubic hloop hcyc hodd hadm

/-! ## The three cases of the rim signs -/

/-- **Proposition 2.4** (both rims negative). The model display of odd length `n ≥ 3` with both
rims negative has a nowhere-zero integer `4`-flow. -/
theorem proposition_2_4 (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool)
    (hodd : Odd n) (hn : 3 ≤ n) (hA : RimNeg neg false) (hB : RimNeg neg true) :
    HasIntFlow (model π neg) 4 :=
  nnStatement n π neg hodd hn hA hB

/-- **Proposition 2.5** (both rims positive). A strip of odd length `n ≥ 5` whose odd ratio
class has at least three labels, and which is not colourable or has no nontrivial common
interval, has a closed current system for the closing signs `ε_A = ε_B = 1`. -/
theorem proposition_2_5 (ι : Type) [DecidableEq ι] (T : Strip ι) (hodd : Odd T.len)
    (hn : 5 ≤ T.len) (hclass : ∀ τ : ℤˣ, Odd (T.ratioClass τ).card → 3 ≤ (T.ratioClass τ).card)
    (h : ¬ T.Colourable ∨ ¬ ∃ J, T.IsNontrivialCI J) : T.Closed 1 1 :=
  ppStatement ι T hodd hn hclass h

/-- **Proposition 2.6** (`C_A` positive, `C_B` negative). A strip of odd length `n ≥ 3` with at
least three breaks has a closed current system for the closing signs `ε_A = 1`, `ε_B = -1`,
unless `n = 5`, there are five breaks and no two labels are adjacent in both rows. -/
theorem proposition_2_6 (ι : Type) [DecidableEq ι] (T : Strip ι) (hodd : Odd T.len)
    (hn : 3 ≤ T.len) (hD : 3 ≤ T.breaks) :
    T.Closed 1 (-1) ∨ (T.len = 5 ∧ T.breaks = 5 ∧ T.NoCommonAdj) :=
  pnStatement ι T hodd hn hD

/-- **Lemma 2.7.** In the model display of length `n ≥ 4`, a nowhere-zero `𝔽₅`-flow lifts to an
integer flow with values of absolute value between `1` and `4`. -/
theorem lemma_2_7 (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool)
    (hn : 4 ≤ n) (φ : (model π neg).E → Fin 2 → ZMod 5) (hφ : IsFlowIn (model π neg) φ)
    (hnz : ∀ e, φ e 0 ≠ 0) :
    ∃ ψ : (model π neg).E → Fin 2 → ℤ, IsFlowIn (model π neg) ψ ∧
      ∀ e i, ((ψ e i : ℤ) : ZMod 5) = φ e i ∧ 1 ≤ |ψ e i| ∧ |ψ e i| ≤ 4 :=
  liftStatement n π neg hn φ hφ hnz

/-! ## The induction for opposite rim signs (Sections 7–11) -/

/-- **Lemma 7.2.** The base of the induction: length `3` and three breaks. -/
theorem lemma_7_2 (ι : Type) [DecidableEq ι] (T : Strip ι) (hn : T.len = 3)
    (hD : T.breaks = 3) : T.Closed 1 (-1) :=
  baseStatement ι T hn hD

/-- **Lemma 7.6.** If some standard replacement has more than one break, the display has a
flow. -/
theorem lemma_7_6 (ι : Type) [DecidableEq ι] (T : Strip ι) (h1 : T.H1) (h2 : T.H2)
    (h3 : ¬ T.H3) : T.Closed 1 (-1) :=
  reduceStatement ι T h1 h2 h3

/-- **Proposition 8.1.** If there is a doubly odd interval, the display has a flow. -/
theorem proposition_8_1 (ι : Type) [DecidableEq ι] (T : Strip ι) (h1 : T.H1) (h2 : T.H2)
    (h3 : T.H3) (h4 : ¬ T.H4) : T.Closed 1 (-1) :=
  blocksStatement ι T h1 h2 h3 h4

/-- **Proposition 10.3.** Under (H1)–(H4), a display with exactly three breaks has a flow. -/
theorem proposition_10_3 (ι : Type) [DecidableEq ι] (T : Strip ι) (h1 : T.H1) (h2 : T.H2)
    (h3 : T.H3) (h4 : T.H4) (hD : T.breaks = 3) : T.Closed 1 (-1) :=
  threeStatement ι T h1 h2 h3 h4 hD

/-- **Proposition 11.1.** Under (H1)–(H4), a display with at least five breaks has a flow or is
the exceptional display of length `5`. -/
theorem proposition_11_1 (ι : Type) [DecidableEq ι] (T : Strip ι) (h1 : T.H1) (h2 : T.H2)
    (h3 : T.H3) (h4 : T.H4) (hD : 5 ≤ T.breaks) : T.PNAt :=
  fiveStatement ι T h1 h2 h3 h4 hD

/-! ## Tools (the statements are spelled out in `Statements.lean`) -/

/-- **Lemma 2.3 (a)**, for the model display. -/
theorem lemma_2_3_a : ModelCutStatement := Cut.modelCutStatement

/-- **Lemma 2.8** (symmetries of the extension relation). -/
theorem lemma_2_8 : SymmetryStatement := Sym.symmetryStatement

/-- **Lemma 2.9** (gluing along a common interval). -/
theorem lemma_2_9 : GlueStatement := Glue.glueStatement

/-- **Lemma 3.1** (perfect matchings from weights). -/
theorem lemma_3_1 : WeightedStatement := Wt.weightedStatement

/-- **Lemma 4.1** (currents from a perfect matching). -/
theorem lemma_4_1 : EncodeStatement := Enc.encodeStatement

/-- **Lemma 4.2** (strips on four labels), parts (a), (b), (c). -/
theorem lemma_4_2 : FourAStatement ∧ FourBStatement ∧ FourCStatement :=
  ⟨Four.fourAStatement, Four.fourBStatement, Four.fourCStatement⟩

/-- **Lemma 7.1.** The number of breaks does not depend on the cut form, and it is odd. -/
theorem lemma_7_1 : BreaksSymStatement := Sym.breaksSymStatement

end Claims
end SignedPermutationSnarks
end GraphPuzzles
