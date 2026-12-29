module

public import GraphPuzzles.SignedPermutationSnarks.S11Defs
public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction

@[expose] public section

/-!
# Signed permutation snarks: moving three negative edges (Section 11), statements

One `def …Statement : Prop` for every lemma and every step of Section 11. Statements whose proof
does not use shores have the hypothesis `T.S11Geo`, the others `T.S11Base`; both follow from
(H1)–(H4), `D ≥ 5` and the failure of all tests (`S11BaseStatement`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Needed from Section 10 -/

/-- **Lemma 10.5 (a)** = (S1). -/
def S11NeedBoundaryStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → T.H4 → 5 ≤ T.breaks →
    ∀ X ⊆ T.labels, (X.Nonempty → X ≠ T.labels → 4 ≤ (T.S11bd X).card) ∧
      (2 ≤ X.card → X.card + 2 ≤ T.len → 6 ≤ (T.S11bd X).card)

/-- **Lemma 10.5 (b)** = (S2). -/
def S11NeedTightStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → T.H4 → 5 ≤ T.breaks →
    ∀ X, T.S11Tight X →
      ((T.S11numRuns false X = 1 ∧ T.S11numRuns true X = 2) ∨
        (T.S11numRuns false X = 2 ∧ T.S11numRuns true X = 1)) ∧
      T.S11Conn X ∧ (3 ≤ X.card → ∀ v ∈ X, 2 ≤ (T.S11nbrs X v).card)

/-- **Lemma 10.5 (c)** = (S3). -/
def S11NeedBitsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → T.H4 → 5 ≤ T.breaks →
    ∀ X ⊆ T.labels, T.S11Conn X → ∀ κ κ', T.S11BitsFor X κ → T.S11BitsFor X κ' →
      (∀ i ∈ X, κ i = κ' i) ∨ ∀ i ∈ X, κ i ≠ κ' i

/-- **Lemma 10.6** for the test at `r` in the direction `d`. -/
def S11NeedShoreRStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → T.H4 → 5 ≤ T.breaks →
    ∀ (d : Bool), ∀ r ∈ T.α, T.bitR r = true → ¬ (T.testR d r).Succeeds → ∃ X, T.S11ShoreR d r X

/-- **Lemma 10.6** for the test at an edge of `C_A`. -/
def S11NeedShoreEStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → T.H4 → 5 ≤ T.breaks →
    ∀ x ∈ T.α, ¬ (T.testE x).Succeeds → ∃ X, T.S11ShoreE x X

/-! ## The graph `H` -/

/-- The standing facts of the section. -/
def S11BaseStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.H1 → T.H2 → T.H3 → T.H4 → 5 ≤ T.breaks →
    T.S11AllFail → T.S11Base

/-- The four neighbours of a label, and the four edges at a label. -/
def S11NeighbourStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), 5 ≤ T.len → T.NoCommonAdj → ∀ i ∈ T.α,
    (∀ b, T.S11nxt b i ∈ T.α ∧ T.S11prv b i ∈ T.α ∧ T.S11nxt b (T.S11prv b i) = i ∧
      T.S11prv b (T.S11nxt b i) = i ∧ T.S11nxt b i ≠ i ∧ T.S11prv b i ≠ i ∧
      T.S11nxt b i ≠ T.S11prv b i ∧
      ∀ j, Strip.CycAdj (T.S11row b) i j ↔ j = T.S11nxt b i ∨ j = T.S11prv b i) ∧
    (∀ j, T.AAdj i j → ¬ T.BAdj i j) ∧
    T.S11bd {i} = {(false, i), (false, T.S11prv false i), (true, i), (true, T.S11prv true i)} ∧
    (T.S11bd {i}).card = 4

/-- The effect of switching at the labels of `Y`, and the negative edges of `η`: they are the
breaks. -/
def S11SwitchStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len →
    (∀ (γ : ι → Bool) (Y : Finset ι), ∀ e ∈ T.S11edges,
      T.S11neg (fun i ↦ γ i != decide (i ∈ Y)) e = (T.S11neg γ e != decide (e ∈ T.S11bd Y))) ∧
    (∀ i ∈ T.α, T.S11neg (fun _ ↦ false) (true, i) = true ↔ T.IsBreakAt (T.rkB i)) ∧
    (T.S11marks fun _ ↦ false).card = T.breaks

/-- Runs of a non-empty proper subset `X`: their number and the boundary; a set with one run is
this run, a set with two runs is their disjoint union; a function that does not change along the
edges inside a run is constant on it. -/
def S11RunsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), 3 ≤ T.len → ∀ X ⊆ T.labels, X.Nonempty →
    X ≠ T.labels →
    (T.S11bd X).card = 2 * T.S11numRuns false X + 2 * T.S11numRuns true X ∧
    ∀ b, 1 ≤ T.S11numRuns b X ∧
      (T.S11numRuns b X = 1 → ∃ s ℓ, T.S11RunAt b X s ℓ ∧ T.S11arc b s ℓ = X) ∧
      (T.S11numRuns b X = 2 → ∃ s ℓ s' ℓ', T.S11RunAt b X s ℓ ∧ T.S11RunAt b X s' ℓ' ∧
        Disjoint (T.S11arc b s ℓ) (T.S11arc b s' ℓ') ∧
        T.S11arc b s ℓ ∪ T.S11arc b s' ℓ' = X) ∧
      ∀ s ℓ, T.S11RunAt b X s ℓ →
        (∀ i ∈ T.S11arc b s ℓ, ∀ j ∈ X, Strip.CycAdj (T.S11row b) i j → j ∈ T.S11arc b s ℓ) ∧
        ∀ f : ι → Bool, (∀ i ∈ T.S11arc b s ℓ, T.S11nxt b i ∈ X → f i = f (T.S11nxt b i)) →
          ∀ i ∈ T.S11arc b s ℓ, ∀ j ∈ T.S11arc b s ℓ, f i = f j

/-- **Lemma 11.2.** -/
def S11TwiceStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (r : ι) (X₁ X₂ : Finset ι), 5 ≤ T.len →
    T.NoCommonAdj → T.S11ShoreR true r X₁ → T.S11ShoreR false r X₂ →
    ¬ ∃ v p, T.BAdj r v ∧ T.bitR v = false ∧ T.AAdj v p ∧
      T.S11nbrs X₁ v = {p, r} ∧ T.S11nbrs X₂ v = {p, r}

/-! ## States -/

/-- **Lemma 11.3.** -/
def S11FewStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 3 ≤ T.len → ∀ γ : ι → Bool,
    (T.S11marks γ).card = T.S11numNeg false γ + T.S11numNeg true γ ∧
    Even (T.S11numNeg false γ) ∧ Odd (T.S11numNeg true γ) ∧
    (5 ≤ T.breaks → (T.S11marks γ).card < 5 →
      T.S11numNeg false γ = 2 ∧ T.S11numNeg true γ = 1 ∧ T.S11IsState γ)

/-- Every balanced tight set is contained in a maximal set. -/
def S11MaxStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (X : Finset ι), T.S11Tight X → T.S11Balanced X →
    ∃ M, T.S11Max M ∧ X ⊆ M

/-- **Lemma 11.4, Case 1.** Maximality is not used. -/
def S11CaseOneStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (M N : Finset ι), T.S11Geo → T.S11Tight M →
    T.S11Balanced M → T.S11Tight N → T.S11Balanced N → (T.labels \ (M ∪ N)).card ≤ 1 →
    ∃ γ, T.S11IsState γ

/-- **(uncross)**, the identity of Step 1. -/
def S11UncrossStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (M N : Finset ι),
    (T.S11bd M).card + (T.S11bd N).card =
      (T.S11bd (M ∩ N)).card + (T.S11bd (M ∪ N)).card + 2 * T.S11between (M \ N) (N \ M)

/-- **Lemma 11.4, Step 1.** -/
def S11StepOneStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (M N : Finset ι), T.S11Geo → T.S11Case2 →
    T.S11Max M → T.S11Max N → M ≠ N → (M ∩ N).card ≤ 1

/-- **Lemma 11.4, Step 2.** -/
def S11StepTwoStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (x : ι), T.S11Base → T.S11Case2 → x ∈ T.α →
    ∃ M, T.S11Max M ∧ x ∈ M ∧ T.S11nxt false x ∈ M ∧ 3 ≤ M.card ∧
      ∀ N, T.S11Max N → x ∈ N → T.S11nxt false x ∈ N → N = M

/-- **Lemma 11.4, Step 3.** -/
def S11StepThreeStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (r : ι) (M : Finset ι), T.S11Base → T.S11Case2 →
    T.S11Max M → r ∈ M → T.bitR r = true →
    (∀ d X, T.S11ShoreR d r X → X ⊆ M) ∧ ∀ j, T.S11HAdj r j → j ∈ M

/-- **Lemma 11.4, Step 4.** The label `v` is an end of an `A`-run of `M` with at least two labels:
its neighbour `p` along `C_A` is in `M`, and the other one, `w`, is not. -/
def S11StepFourStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (v p w : ι) (M : Finset ι), T.S11Base →
    T.S11Case2 → T.S11Max M → v ∈ M → T.AAdj v p → p ∈ M → T.AAdj v w → w ∉ M →
    ∃ r, T.BAdj v r ∧ T.S11nbrs M v = {p, r}

/-- **Lemma 11.4, Step 5.** -/
def S11StepFiveStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (v p w r : ι) (M : Finset ι), T.S11Base →
    T.S11Case2 → T.S11Max M → v ∈ M → T.AAdj v p → p ∈ M → T.AAdj v w → w ∉ M →
    T.BAdj v r → T.S11nbrs M v = {p, r} → T.bitR v = false ∧ T.bitR r = false

/-- **Lemma 11.4, Step 6**, with the conclusions of Steps 4 and 5 for the set `M` as hypothesis. -/
def S11StepSixStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (x : ι) (M : Finset ι), T.S11Geo → T.S11Tight M →
    T.S11Balanced M → 3 ≤ M.card → x ∈ M → T.S11nxt false x ∈ M →
    (∀ v ∈ M, ∀ p ∈ M, ∀ w ∉ M, T.AAdj v p → T.AAdj v w →
      ∃ r, T.BAdj v r ∧ T.S11nbrs M v = {p, r} ∧ T.bitR v = false ∧ T.bitR r = false) →
    ∃ v₁ v₂ h, M = {v₁, v₂, h} ∧ T.AAdj v₁ v₂ ∧ T.BAdj v₁ h ∧ T.BAdj v₂ h

/-- **Lemma 11.4, Step 7**: Case 2 is impossible. -/
def S11StepSevenStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S11Base → ¬ T.S11Case2

/-- **Lemma 11.4.** -/
def S11StateStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S11Base → ∃ γ, T.S11IsState γ

/-! ## The position of the marks -/

/-- **Lemma 11.5 (a).** -/
def S11MoveAStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool), T.S11Geo → T.S11IsState γ →
    ∀ i ∈ T.α, ¬ (T.S11neg γ (false, i) = true ∧ T.S11neg γ (false, T.S11nxt false i) = true)

/-- **Lemma 11.5 (b), (parts) and conclusion (1)**, for a balanced tight set. -/
def S11PartsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool) (X : Finset ι), T.S11Geo →
    T.S11IsState γ → T.S11Tight X → T.S11Balanced X → 3 ≤ X.card → 1 ≤ T.S11tIn γ X →
    (T.S11tIn γ X = 2 ∨ T.S11tIn γ X = 3) ∧
    (T.S11tIn γ X = 2 → ∃ c ∈ X, (T.S11nbrs X c).card = 2 ∧ ∀ e ∈ T.S11edges, T.S11In X e →
      (T.S11neg γ e = true ↔ e.2 = c ∨ T.S11nxt e.1 e.2 = c))

/-- **Lemma 11.5 (b), conclusion (2)**: a shore with three marked edges inside. -/
def S11PartsThreeStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool) (X : Finset ι), T.S11IsState γ →
    T.S11tIn γ X = 3 →
    (∀ d r, ¬ T.S11ShoreR d r X) ∧
    ∀ x, T.S11ShoreE x X → T.S11numRuns true X = 1 ∧ T.S11numRuns false X = 2 ∧
      T.S11prv false x ∉ X ∧ T.S11nxt false (T.S11nxt false x) ∉ X

/-- **Lemma 11.5 (b), the structure of a shore with three marks**; conclusions (3) and (4). -/
def S11SideStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool) (a a' v d : ι) (X : Finset ι),
    T.S11Geo → T.S11Bad γ a a' v d → T.S11ShoreE a X → T.S11tIn γ X = 3 →
    ∃ S, T.S11Side γ a a' v d S

/-- **Lemma 11.5 (b)**: not both shores contain three marked edges. -/
def S11NotBothStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool) (a a' v d : ι) (S S' : Finset ι),
    5 ≤ T.len → T.S11Bad γ a a' v d → T.S11Side γ a a' v d S → ¬ T.S11Side γ a' a v d S'

/-- **Lemma 11.5 (b)**: if the shore of the test at `g` contains two marked edges, then `g = vp`,
the edge `g'` contains neither `v` nor `d`, and the shore of the test at `g'` contains three. -/
def S11OneTwoStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool) (a a' v d : ι) (X X' : Finset ι),
    T.S11Geo → T.S11Bad γ a a' v d → T.S11ShoreE a X → T.S11ShoreE a' X' → T.S11tIn γ X = 2 →
    (∃ p, T.S11Ends a v p) ∧ ¬ T.S11EndOf a' v ∧ ¬ T.S11EndOf a' d ∧ T.S11tIn γ X' = 3

/-- **Lemma 11.5 (b), the bits at `v` and `d`.** Here `S` is the set `S_{g'}`. -/
def S11BitsVDStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool) (a a' v d p : ι) (S : Finset ι),
    T.S11Bad γ a a' v d → T.S11Ends a v p → T.S11Side γ a' a v d S →
    γ v ≠ γ d ∧ T.bitR v ≠ T.bitR d

/-- **Lemma 11.5 (b), the contradiction.** -/
def S11ContraStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool) (a a' v d p : ι), T.S11Base →
    T.S11Bad γ a a' v d → T.S11Ends a v p → ¬ T.S11EndOf a' v → ¬ T.S11EndOf a' d →
    T.bitR v = T.bitR d

/-- **Lemma 11.5.** -/
def S11MoveStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S11Base → T.S11Linked

/-! ## The forced display -/

/-- **Lemma 11.6**, the claim: moving the mark on `C_B` by one place. -/
def S11ShiftStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ι → Bool) (i j : ι), T.S11Geo →
    T.S11Linked → T.S11IsState γ → i ∈ T.α → T.S11neg γ (true, i) = true →
    j = T.S11nxt true i →
    T.S11IsState (Function.update γ j (!γ j)) ∧
      T.S11neg (Function.update γ j (!γ j)) (true, j) = true

/-- **Lemma 11.6**, the sequence of states. -/
def S11CycleStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S11Geo → T.S11Linked →
    (∃ γ, T.S11IsState γ) → ∃ γ, T.S11Cycle γ

/-- **Lemma 11.6**, the `A`-edges; the last assertion: `{i, i + 2}` is marked in the state whose
marked `B`-edge is `{i, i + 1}`. -/
def S11TwoStepStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (γ : ℕ → ι → Bool), T.S11Geo → T.S11Cycle γ →
    T.S11TwoStep ∧ ∀ j i, T.β[j % T.len]? = some i → γ j i ≠ γ j (T.S11two i)

/-- **Lemma 11.6.** -/
def S11ForcedStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), T.S11Geo → T.S11Linked →
    (∃ γ, T.S11IsState γ) → T.S11Forced

/-! ## The flow -/

/-- **(distinct)**, the choice of `x`. -/
def S11SeqStatement : Prop :=
  ∀ n j : ℕ, 7 ≤ n → j < n →
    S11seq n j ≠ 0 ∧ S11seq n j ≠ S11seq n ((j + n - 1) % n) ∧
      S11seq n j ≠ S11seq n ((j + n - 2) % n)

/-- In one of the two directions of `C_A` the next label is the label two places further along
`C_B`. -/
def S11DirStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), 5 ≤ T.len → T.S11TwoStep →
    ∃ d, ∀ i ∈ T.α, cycPrev (dirRow d T.α) i = T.S11prv true (T.S11prv true i)

/-- **(balance)**: the explicit solution of the balance system. -/
def S11BalanceStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (d : Bool), 7 ≤ T.len →
    (∀ i ∈ T.α, ∀ j ∈ T.α, T.bitR i = T.bitR j) →
    (∀ i ∈ T.α, cycPrev (dirRow d T.α) i = T.S11prv true (T.S11prv true i)) →
    IsBalance (dirRow d T.α) (dirRow true T.β) T.bitR T.S11phi T.S11psi

/-- The flow of the forced display. -/
def S11FlowStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι), Odd T.len → 7 ≤ T.len → T.S11Forced →
    T.Closed 1 (-1)

end SignedPermutationSnarks
end GraphPuzzles
