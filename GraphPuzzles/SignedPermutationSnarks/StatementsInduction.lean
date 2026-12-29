module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.SignedPermutationSnarks.DefsInduction

@[expose] public section

/-!
# Signed permutation snarks: statements of Sections 7–11 and of the transfer to graphs
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

open LoopMultigraph SignedFlowSix RemovableCircuits

/-! ## Sections 7–11: the induction for opposite rim signs -/

/-- **Lemma 7.2.** -/
def BaseStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.len = 3 → T.breaks = 3 → T.Closed 1 (-1)

/-- **Lemma 7.6.** -/
def ReduceStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → ¬ T.H3 → T.Closed 1 (-1)

/-- **Proposition 8.1.** -/
def BlocksStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → ¬ T.H4 → T.Closed 1 (-1)

/-- **Proposition 10.3.** -/
def ThreeStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → T.H4 → T.breaks = 3 →
    T.Closed 1 (-1)

/-- **Proposition 11.1.** -/
def FiveStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → T.H4 → 5 ≤ T.breaks →
    T.PNAt

/-! ## The transfer between graphs and strips -/

/-- Flows of switching-isomorphic signed graphs. -/
def IsoFlowStatement : Prop :=
  ∀ S T : SG, SwitchIso S T →
    (HasF5Flow S ↔ HasF5Flow T) ∧ (∀ k, S.HasNZFlow k ↔ T.HasNZFlow k) ∧
    (∀ r, S.HasCircularFlow r ↔ T.HasCircularFlow r)

/-- An integer flow is a nowhere-zero flow in the sense of `SG.HasNZFlow`. -/
def IntFlowStatement : Prop :=
  ∀ (S : SG) (k : ℕ), 2 ≤ k → HasIntFlow S k → S.HasNZFlow k

/-- **Lemma 2.2.** A signed graph with exactly one negative edge is not flow-admissible. -/
def OneNegativeStatement : Prop :=
  ∀ S : SG, (∃ e₀, ∀ e, S.neg e = true ↔ e = e₀) → ¬ S.FlowAdmissible

/-- Isomorphic signed graphs: colourings and cyclic connectivity. -/
def IsoInvStatement : Prop :=
  ∀ S T : SG, SignIso S T → (Uncolourable S ↔ Uncolourable T) ∧ (IsCyc5 S → IsCyc5 T)

/-- Every display of a loopless cubic graph is the model display, with `C_A` on the side
`false` and `C_B` on the side `true`. -/
def RimsStatement : Prop :=
  ∀ (S : SG) (D : Display S.graph), S.IsCubic → Loopless S →
    ∃ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : EndpointIso S.graph (permGraph π)), 2 ≤ n ∧
      (∀ e, e ∈ D.A.edges ↔ ∃ i, f.edgeEquiv e = Sum.inl (false, i)) ∧
      (∀ e, e ∈ D.B.edges ↔ ∃ i, f.edgeEquiv e = Sum.inl (true, i))

/-- **Lemma 2.1** for the model: some switching gives the cut form, and then the closing
edges carry the signs of the rims. -/
def CutFormStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool), 1 ≤ n →
    ∃ X : Bool × Fin n → Bool, InCutForm ((model π neg).switch X).neg ∧
      ∀ b, closingSign ((model π neg).switch X).neg b = -1 ↔ RimNeg neg b

/-- **Lemma 2.10.** -/
def CurrentsStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool), 3 ≤ n →
    InCutForm neg →
    (HasF5Flow (model π neg) ↔
      (modelStrip π neg).Closed (closingSign neg false) (closingSign neg true))

/-- Proper `3`-edge-colourings of the model and of its strip. -/
def ModelColourStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool), 2 ≤ n →
    ((∃ col, (model π neg).IsProperEdgeColouring col) ↔ (modelStrip π neg).Colourable)

/-- **Lemma 2.3 (b).** -/
def StructBStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), 2 ≤ T.len → ¬ T.Colourable →
    Odd T.len ∧ 5 ≤ T.len ∧ T.NoCommonAdj

/-- **Lemma 2.3 (c).** -/
def ModelCyc5Statement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool), 3 ≤ n →
    IsCyc5 (model π neg) → 5 ≤ n ∧ ¬ ∃ J, (modelStrip π neg).IsNontrivialCI J

/-- The exceptional display is `P^σ` up to switching (the remark after Proposition 2.6), with
either rim as the negative one. -/
def ModelPetersenStatement : Prop :=
  ∀ (π : Equiv.Perm (Fin 5)) (neg : (Bool × Fin 5) ⊕ Fin 5 → Bool), InCutForm neg →
    (modelStrip π neg).NoCommonAdj →
    ((closingSign neg false = 1 ∧ closingSign neg true = -1 ∧ (modelStrip π neg).breaks = 5) ∨
     (closingSign neg false = -1 ∧ closingSign neg true = 1 ∧
        (modelStrip π neg).swap.breaks = 5)) →
    IsPSigma (model π neg)

/-- Flow-admissible signatures of the model in cut form (Section 2.3): with two positive rims
no ratio class is a single label, and with rims of opposite signs there is more than one
break. -/
def ModelAdmissibleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool), 3 ≤ n →
    InCutForm neg → (model π neg).FlowAdmissible →
    (closingSign neg false = 1 → closingSign neg true = 1 →
      ∀ τ : ℤˣ, ((modelStrip π neg).ratioClass τ).card ≠ 1) ∧
    (closingSign neg false = 1 → closingSign neg true = -1 → (modelStrip π neg).breaks ≠ 1) ∧
    (closingSign neg false = -1 → closingSign neg true = 1 →
      (modelStrip π neg).swap.breaks ≠ 1)

end SignedPermutationSnarks
end GraphPuzzles
