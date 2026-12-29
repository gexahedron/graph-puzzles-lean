module

public import GraphPuzzles.SignedPermutationSnarks.S8Defs

@[expose] public section

/-!
# Signed permutation snarks: statements of Section 8

In every statement `T` is a cut strip, that is, a cut form of the display under consideration.
The hypotheses (H1)–(H3) and "`E` is a doubly odd interval of largest size" do not depend on the
cut form (`S7HypStatement`, `S8MaxStatement`), so they are assumed for `T` itself. The strip
`T|P` for `P = V \ R` is `T.erase R`. Ranks and positions are counted from `0`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Tools: partitions, positions, obstructions of compressed strips -/

/-- Positions of the parts of a partition, and least ranks as sums of sizes. -/
def S8PosStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (𝓛 : Finset (Finset ι)), S.IsPartition 𝓛 →
    (𝓛.image (S.posA 𝓛) = Finset.range 𝓛.card ∧ 𝓛.image (S.posB 𝓛) = Finset.range 𝓛.card) ∧
    (∀ L ∈ 𝓛, ∀ L' ∈ 𝓛,
      (S.posA 𝓛 L < S.posA 𝓛 L' ↔ ∀ a ∈ L, ∀ b ∈ L', S.rkA a < S.rkA b) ∧
      (S.posB 𝓛 L < S.posB 𝓛 L' ↔ ∀ a ∈ L, ∀ b ∈ L', S.rkB a < S.rkB b) ∧
      (S.posA 𝓛 L = S.posA 𝓛 L' → L = L') ∧ (S.posB 𝓛 L = S.posB 𝓛 L' → L = L')) ∧
    (∀ L ∈ 𝓛, ∀ p q, S.IsBlockAt L p q →
      p = ∑ L' ∈ 𝓛.filter (fun L' ↦ S.posA 𝓛 L' < S.posA 𝓛 L), L'.card ∧
      q = ∑ L' ∈ 𝓛.filter (fun L' ↦ S.posB 𝓛 L' < S.posB 𝓛 L), L'.card) ∧
    S.len = ∑ L ∈ 𝓛, L.card

/-- The partition into single labels. -/
def S8SinglesStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι),
    S.IsPartition (S.labels.image fun i ↦ ({i} : Finset ι)) ∧ (S.labels.image fun i ↦ ({i} : Finset ι)).card = S.len ∧
    ∀ i ∈ S.α, S.posA (S.labels.image fun i ↦ ({i} : Finset ι)) {i} = S.rkA i ∧
      S.posB (S.labels.image fun i ↦ ({i} : Finset ι)) {i} = S.rkB i

/-- Unions of parts: if the union of a set `𝒲` of parts is a block, the parts in `𝒲` have
consecutive positions in both rows, and `t` adds up. -/
def S8JoinStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (𝓔 𝒲 : Finset (Finset ι)) (t : ι → Bool),
    S.IsPartition 𝓔 → 𝒲 ⊆ 𝓔 →
    (∀ e ∈ 𝓔, (e ⊆ s8Union 𝒲 ↔ e ∈ 𝒲)) ∧ (s8Union 𝒲).card = ∑ e ∈ 𝒲, e.card ∧
    (Strip.tOdd t (s8Union 𝒲) ↔ Odd (𝒲.filter fun e ↦ Strip.tOdd t e).card) ∧
    (S.IsBlock (s8Union 𝒲) → ∃ j₀ k₀,
      𝒲.image (S.posA 𝓔) = Finset.Ico j₀ (j₀ + 𝒲.card) ∧
      𝒲.image (S.posB 𝓔) = Finset.Ico k₀ (k₀ + 𝒲.card))

/-- Equation (41) (`eq:blk:W`) and its analogue in Case 2 of the proof of Proposition 8.1: the bits of a
union of parts, when the bits of the parts are `1 + j + k + δ`. -/
def S8SumStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (𝓔 𝒲 : Finset (Finset ι)) (t : ι → Bool)
    (δ : Finset ι → Bool) (j₀ k₀ : ℕ),
    S.IsPartition 𝓔 → 𝒲 ⊆ 𝓔 →
    (∀ e ∈ 𝓔, (Strip.tOdd t e ↔ Odd (1 + S.posA 𝓔 e + S.posB 𝓔 e + (δ e).toNat))) →
    𝒲.image (S.posA 𝓔) = Finset.Ico j₀ (j₀ + 𝒲.card) →
    𝒲.image (S.posB 𝓔) = Finset.Ico k₀ (k₀ + 𝒲.card) →
    (Strip.tOdd t (s8Union 𝒲) ↔
      Odd (𝒲.card * (1 + j₀ + k₀) + (𝒲.filter fun e ↦ δ e = true).card))

/-- Positions in a partition `𝓔` and in a coarser partition `𝓛`. A part `L` of `𝓛` consists of
`s8Mult 𝓔 L` members of `𝓔`. -/
def S8CoarsePosStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (𝓔 𝓛 : Finset (Finset ι)),
    S.IsPartition 𝓔 → S.IsPartition 𝓛 → (∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L) →
    (∀ L ∈ 𝓛, (L ∈ 𝓔 → s8Mult 𝓔 L = 1) ∧ (S8Compound 𝓔 L → 2 ≤ s8Mult 𝓔 L ∧ L ∉ 𝓔)) ∧
    (∀ e ∈ 𝓔, ∃ L ∈ 𝓛, e ⊆ L) ∧
    (∀ L ∈ 𝓛, ∀ e ∈ 𝓔, e ⊆ L →
      S.posA 𝓔 e = ∑ L' ∈ 𝓛.filter (fun L' ↦ S.posA 𝓛 L' < S.posA 𝓛 L), s8Mult 𝓔 L' +
        (𝓔.filter fun e' ↦ e' ⊆ L ∧ S.posA 𝓔 e' < S.posA 𝓔 e).card ∧
      S.posB 𝓔 e = ∑ L' ∈ 𝓛.filter (fun L' ↦ S.posB 𝓛 L' < S.posB 𝓛 L), s8Mult 𝓔 L' +
        (𝓔.filter fun e' ↦ e' ⊆ L ∧ S.posB 𝓔 e' < S.posB 𝓔 e).card) ∧
    𝓔.card = ∑ L ∈ 𝓛, s8Mult 𝓔 L

/-- The remark after Lemma 5.2: a constant block of odd size has property (C1) or (C2). -/
def S8ConstCStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (lam : ℤˣ) (J : Finset ι), S.IsBlock J →
    S.ConstOn J → (Odd J.card → S.CProp (S.multBits lam) J) ∧
      (Even J.card → ¬ Strip.tOdd (S.multBits lam) J)

/-- Lemma 4.2 (b) for the compressed strip `S / 𝓔`, together with Lemma 5.2. -/
def S8QuotBStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (t : ι → Bool) (𝓔 : Finset (Finset ι))
    (c c' e e' : Bool), S.IsPartition 𝓔 → 2 ≤ 𝓔.card →
    (∀ L ∈ 𝓔, 2 ≤ L.card → S.CProp t L) → bcount c c' e e' = 2 → ¬ Strip.tOdd t S.labels →
    ¬ S.HasPM t (S.endSet c c' e e') → ∃ 𝓛, S.IsCoarse t c c' e e' 𝓔 𝓛

/-- Lemma 4.2 (c) for the compressed strip `S / 𝓔`, together with Lemma 5.2, for the sets of
ends `{u_1, v_1, v_m}` and `{u_m, v_1, v_m}`. -/
def S8QuotCStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (t : ι → Bool) (𝓔 : Finset (Finset ι)),
    S.IsPartition 𝓔 → 2 ≤ 𝓔.card → (∀ L ∈ 𝓔, 2 ≤ L.card → S.CProp t L) →
    Strip.tOdd t S.labels → ¬ S.HasPM t (S.endSet true false true true) →
    ¬ S.HasPM t (S.endSet false true true true) →
    ∃ 𝓛, S.IsCoarse t true true true true 𝓔 𝓛

/-- Two current systems on an initial block and on the rest of a strip are combined. -/
def S8ConcatStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (J : Finset ι) (a a' a'' b b' b'' : ZMod 5),
    T.IsBlockAt J 0 0 → J.card < T.len → (T.restrict J).Extends a a' b b' →
    (T.erase J).Extends a' a'' b' b'' → T.Extends a a'' b b''

/-! ## Adapted strips (Section 8.1) -/

/-- Equation (30) (`eq:blk:max`), and the independence of the choice of `E` from the cut form. -/
def S8MaxStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E : Finset ι), T.MaxDoublyOdd E →
    (∀ U, T.SameDisplay U → U.MaxDoublyOdd E) ∧
    ∀ X, T.IsBlock X → Even X.card → X.card + 2 ≤ T.len → E ⊂ X →
      Even (X.filter fun i ↦ T.ρ i = 1).card ∧ Even (X.filter fun i ↦ T.ρ i = -1).card

/-- Adapted strips: existence, the strip `T|P`, and equation (37) (`eq:blk:oddsum`). -/
def S8AdaptedStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (R : Finset ι), Odd T.len → T.DoublyOdd R →
    (∃ U, T.SameDisplay U ∧ U.AdaptedTo R) ∧
    (T.AdaptedTo R →
      Even R.card ∧ 2 ≤ R.card ∧ R ⊆ T.labels ∧ (T.erase R).len + R.card = T.len ∧
      Odd (T.erase R).len ∧ 3 ≤ (T.erase R).len ∧ (T.erase R).labels = T.labels \ R ∧
      Odd (R.filter fun i ↦ T.ρ i = 1).card ∧ Odd (R.filter fun i ↦ T.ρ i = -1).card ∧
      (∀ i ∈ (T.erase R).α, T.rkA i = R.card + (T.erase R).rkA i ∧
        T.rkB i = R.card + (T.erase R).rkB i) ∧
      (∀ J p q, (T.erase R).IsBlockAt J p q → T.IsBlockAt J (R.card + p) (R.card + q)) ∧
      Strip.tOdd ((T.erase R).multBits 1) (T.erase R).labels)

/-- **Lemma 8.2** (`lem:blk:reverse`). -/
def S8ReverseStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (R : Finset ι), Odd T.len → T.DoublyOdd R →
    T.AdaptedTo R →
    (T.SameDisplay (T.flipA R.card) ∧ (T.flipA R.card).AdaptedTo R ∧
      ((T.flipA R.card).erase R).α = (T.erase R).α.reverse ∧
      ((T.flipA R.card).erase R).β = (T.erase R).β ∧
      (∀ i, ((T.flipA R.card).erase R).ρ i = (T.erase R).ρ i) ∧
      (∀ i ∈ (T.erase R).α,
        ((T.flipA R.card).erase R).multBits 1 i = (T.erase R).multBits 1 i) ∧
      (∀ J p q, (T.erase R).IsBlockAt J p q →
        ((T.flipA R.card).erase R).IsBlockAt J ((T.erase R).len - p - J.card) q) ∧
      ∀ 𝓛, (T.erase R).IsRegular ((T.erase R).multBits 1) 𝓛 →
        ((T.flipA R.card).erase R).IsRegular (((T.flipA R.card).erase R).multBits 1) 𝓛 ∧
        ∀ L ∈ 𝓛, ((T.flipA R.card).erase R).posA 𝓛 L + (T.erase R).posA 𝓛 L + 1 = 𝓛.card ∧
          ((T.flipA R.card).erase R).posB 𝓛 L = (T.erase R).posB 𝓛 L) ∧
    (T.SameDisplay (T.flipB R.card) ∧ (T.flipB R.card).AdaptedTo R ∧
      ((T.flipB R.card).erase R).α = (T.erase R).α ∧
      ((T.flipB R.card).erase R).β = (T.erase R).β.reverse ∧
      (∀ i ∈ (T.erase R).α, ((T.flipB R.card).erase R).ρ i = (T.erase R).ρ i) ∧
      (∀ i ∈ (T.erase R).α,
        ((T.flipB R.card).erase R).multBits 1 i = (T.erase R).multBits 1 i) ∧
      (∀ J p q, (T.erase R).IsBlockAt J p q →
        ((T.flipB R.card).erase R).IsBlockAt J p ((T.erase R).len - q - J.card)) ∧
      ∀ 𝓛, (T.erase R).IsRegular ((T.erase R).multBits 1) 𝓛 →
        ((T.flipB R.card).erase R).IsRegular (((T.flipB R.card).erase R).multBits 1) 𝓛 ∧
        ∀ L ∈ 𝓛, ((T.flipB R.card).erase R).posA 𝓛 L = (T.erase R).posA 𝓛 L ∧
          ((T.flipB R.card).erase R).posB 𝓛 L + (T.erase R).posB 𝓛 L + 1 = 𝓛.card)

/-- **Lemma 8.3 (a), (b)** (`lem:blk:cut`): the strip `T^J` and equations (34), (35)
(`eq:blk:count`, `eq:blk:toggle`). Here
`U_α` is the set of labels of `T|P` of `α`-rank less than `p`, and `r_α(J) + r_β(J)` has the
parity of `p + q`. -/
def S8CutStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (R J : Finset ι) (p q : ℕ), Odd T.len →
    T.DoublyOdd R → T.AdaptedTo R → (T.erase R).IsBlockAt J p q → J.card < (T.erase R).len →
    T.SameDisplay (T.cutOff R p q) ∧ (T.cutOff R p q).IsBlockAt J 0 0 ∧
    (T.restrict J).Agree ((T.cutOff R p q).restrict J) ∧
    (∀ i ∈ (T.erase R).α, (T.cutOff R p q).ρ i =
      if (T.erase R).rkB i < q then -T.ρ i else T.ρ i) ∧
    (∀ i ∈ R, (T.cutOff R p q).ρ i = -T.ρ i) ∧
    (Odd (((T.cutOff R p q).erase J).ratioClass 1).card ↔
      Odd ((J.filter fun i ↦ T.ρ i = 1).card + (q + 1))) ∧
    (∀ (lam : ℤˣ), ∀ i ∈ (T.erase R).α, i ∉ J →
      (((T.cutOff R p q).erase J).multBits lam i = true ↔
        Odd (((T.erase R).multBits 1 i).toNat + (if (T.erase R).rkA i < p then 1 else 0) +
          p + q + if lam = -1 then 1 else 0)))

/-- **Lemma 8.3 (c)** (`lem:blk:cut`), with the order of the entries in the first row: first the
parts in `V_α`, then `R`, then the parts in `U_α`. -/
def S8CutPartStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (R J : Finset ι) (p q : ℕ)
    (𝓛 : Finset (Finset ι)), Odd T.len → T.DoublyOdd R → T.AdaptedTo R →
    (T.erase R).IsBlockAt J p q → (T.erase R).IsPartition 𝓛 → Odd 𝓛.card → J ∈ 𝓛 →
    Odd ((T.erase R).posA 𝓛 J) → Odd ((T.erase R).posB 𝓛 J) →
    ((T.cutOff R p q).erase J).IsPartition (insert R (𝓛.erase J)) ∧ R ∉ 𝓛 ∧
    (insert R (𝓛.erase J)).card = 𝓛.card ∧
    Odd (((T.cutOff R p q).erase J).posA (insert R (𝓛.erase J)) R) ∧
    Odd (((T.cutOff R p q).erase J).posB (insert R (𝓛.erase J)) R) ∧
    (∀ L ∈ 𝓛, L ≠ J →
      (Odd (((T.cutOff R p q).erase J).posA (insert R (𝓛.erase J)) L) ↔
        Odd ((T.erase R).posA 𝓛 L)) ∧
      (Odd (((T.cutOff R p q).erase J).posB (insert R (𝓛.erase J)) L) ↔
        Odd ((T.erase R).posB 𝓛 L)) ∧
      (((T.cutOff R p q).erase J).posA (insert R (𝓛.erase J)) R <
          ((T.cutOff R p q).erase J).posA (insert R (𝓛.erase J)) L ↔
        (T.erase R).posA 𝓛 L < (T.erase R).posA 𝓛 J) ∧
      (((T.cutOff R p q).erase J).posB (insert R (𝓛.erase J)) R <
          ((T.cutOff R p q).erase J).posB (insert R (𝓛.erase J)) L ↔
        (T.erase R).posB 𝓛 L < (T.erase R).posB 𝓛 J) ∧
      ((T.erase R).posA 𝓛 J < (T.erase R).posA 𝓛 L →
        ((T.cutOff R p q).erase J).posA (insert R (𝓛.erase J)) L + (T.erase R).posA 𝓛 J + 1 =
          (T.erase R).posA 𝓛 L))

/-! ## The test at a doubly odd interval (Section 8.2) -/

/-- The first half of the proof of Lemma 8.4: a perfect matching gives a flow. -/
def S8TestFlowStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (R : Finset ι), Odd T.len → T.DoublyOdd R →
    T.AdaptedTo R →
    ((T.erase R).HasPM ((T.erase R).multBits 1) ((T.erase R).endSet true false true true) ∨
     (T.erase R).HasPM ((T.erase R).multBits 1) ((T.erase R).endSet false true true true)) →
    T.Closed 1 (-1)

/-- **Lemma 8.4** (`lem:blk:test`). -/
def S8TestStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (R : Finset ι) (𝓔 : Finset (Finset ι)), Odd T.len →
    T.DoublyOdd R → T.AdaptedTo R → (T.erase R).IsPartition 𝓔 → 2 ≤ 𝓔.card →
    (∀ L ∈ 𝓔, 2 ≤ L.card → (T.erase R).CProp ((T.erase R).multBits 1) L) →
    ¬ T.Closed 1 (-1) →
    ∃ 𝓛, (T.erase R).IsRegular ((T.erase R).multBits 1) 𝓛 ∧
      ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ (S8Compound 𝓔 L ∧ Strip.tOdd ((T.erase R).multBits 1) L ∧
        Odd ((T.erase R).posA 𝓛 L) ∧ Odd ((T.erase R).posB 𝓛 L))

/-- The existence of a first partition (the remark before Lemma 8.5). -/
def S8FirstExistsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (R : Finset ι), Odd T.len → T.DoublyOdd R →
    T.AdaptedTo R → ¬ T.Closed 1 (-1) →
    ∃ 𝓛, (T.erase R).IsFirst ((T.erase R).multBits 1) 𝓛

/-- **Lemma 8.5** (`lem:blk:first`). In (b) the least `α`-rank `p`, counted from `0`, is odd. -/
def S8FirstStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E : Finset ι) (𝓛 : Finset (Finset ι)),
    Odd T.len → T.MaxDoublyOdd E → T.AdaptedTo E →
    (T.erase E).IsFirst ((T.erase E).multBits 1) 𝓛 →
    (∀ L ∈ 𝓛, Even L.card → T.DoublyOdd L ∧ Odd (L.filter fun i ↦ T.ρ i = 1).card ∧
      Odd (L.filter fun i ↦ T.ρ i = -1).card) ∧
    Even (𝓛.filter fun L ↦ Even L.card).card ∧
    ∀ L ∈ 𝓛, Odd L.card → 2 ≤ L.card → (∀ p q, (T.erase E).IsBlockAt L p q → Odd p) ∧
      Even (𝓛.filter fun M ↦ Even M.card ∧ (T.erase E).posA 𝓛 M < (T.erase E).posA 𝓛 L).card

/-! ## A sufficient configuration (Section 8.3) -/

/-- **Lemma 8.7** (`lem:blk:bits`): the strip `S = T^K | (V \ K)` of a configuration carries the
data `Strip.IsRotated`. Parts (a), (c), (d) are fields of this structure; part (b) is stated
first. -/
def S8BitsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι)) (p q : ℕ),
    Odd T.len → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K → (T.erase R).IsBlockAt K p q →
    Odd p ∧ 3 ≤ K.card ∧ K.card < (T.erase R).len ∧
    (Odd (K.filter fun i ↦ T.ρ i = 1).card ↔ Odd (q + 1)) ∧
    ((T.cutOff R p q).erase K).IsRotated (s8Lam q) (insert R (𝓛.erase K)) R

/-- Equation (42) (`eq:blk:cross`): a union of an even number of entries with `t' = 1` contains `R` and an
entry of `U_α`; two such blocks are not disjoint. -/
def S8CrossStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (lam : ℤˣ) (𝓔 𝒲 : Finset (Finset ι)) (R : Finset ι),
    S.IsRotated lam 𝓔 R → 𝒲 ⊆ 𝓔 → S.IsBlock (s8Union 𝒲) → Even 𝒲.card →
    Strip.tOdd (S.multBits lam) (s8Union 𝒲) →
    R ∈ 𝒲 ∧ ∃ e ∈ 𝒲, S.posA 𝓔 e = S.posA 𝓔 R + 1

/-- **Lemma 8.8** (`lem:blk:through`). -/
def S8ThroughStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (lam : ℤˣ) (𝓔 : Finset (Finset ι)) (R : Finset ι),
    S.IsRotated lam 𝓔 R → ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → S.Extends x x y y

/-- **Lemma 8.9** (`lem:blk:jumps`). -/
def S8JumpsStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (lam : ℤˣ) (𝓔 : Finset (Finset ι)) (R : Finset ι),
    S.IsRotated lam 𝓔 R →
    S.Extends 1 2 (sg lam) (2 * sg lam) ∧ S.Extends 1 2 (2 * sg lam) (sg lam)

/-- **Lemma 8.10** (`lem:blk:close`). -/
def S8CloseStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι)) (p q : ℕ),
    Odd T.len → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K → (T.erase R).IsBlockAt K p q →
    ((∃ x y : ZMod 5, x ≠ 0 ∧ y ≠ 0 ∧ (T.restrict K).Extends x x (-y) y) ∨
      (T.restrict K).Extends 2 1 (3 * sg (s8Lam q)) (sg (s8Lam q)) ∨
      (T.restrict K).Extends 2 1 (4 * sg (s8Lam q)) (2 * sg (s8Lam q))) →
    T.Closed 1 (-1)

/-- **Lemma 8.11** (`lem:blk:back`). The least `β`-rank of `K`, and hence `λ`, is the same for the
new strip, because `T.flipA` keeps the second row (`S8ReverseStatement`). -/
def S8BackStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K I : Finset ι) (𝓛 : Finset (Finset ι)),
    T.H1 → T.H3 → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K → T.IsBlock I → I ⊂ K →
    T.IsErasable I →
    R = E ∧ (∃ τ : ℤˣ, ∀ i ∈ T.α, i ∉ E → i ∉ I → T.ρ i = τ) ∧
      (T.flipA R.card).IsConfig E R 𝓛 K

/-- Reversing `β` leads from a configuration to a configuration (Case 3 of the proof of
Lemma 8.6). -/
def S8FlipBStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι)),
    Odd T.len → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K →
    (T.flipB R.card).IsConfig E R 𝓛 K ∧
      ∀ p q, (T.erase R).IsBlockAt K p q → ∃ q', s8Lam q' = s8Lam q ∧
        ((T.flipB R.card).erase R).IsBlockAt K p q'

/-- Case 1 of the proof of Lemma 8.6. -/
def S8CaseOneStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι)),
    T.H1 → T.H2 → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K → 3 ≤ (T.restrict K).breaks →
    ¬ (T.restrict K).IsExceptional → T.Closed 1 (-1)

/-- Equation (45) (`eq:blk:alternative`), in Case 2 (`g = 1`, that is, the display of `T|K` has exactly one break) of
the proof of Lemma 8.6: the labels of `K` of ratio `λ` form an erasable block whose least rank
in the first row of `T|K`, counted from `0`, is odd. -/
def S8AlternativeStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι)) (p q : ℕ),
    T.H1 → T.H3 → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K → (T.erase R).IsBlockAt K p q →
    (T.restrict K).breaks = 1 → ¬ T.Closed 1 (-1) →
    ∃ r s, Odd r ∧ (T.restrict K).IsBlockAt (K.filter fun i ↦ T.ρ i = s8Lam q) r s ∧
      Even (K.filter fun i ↦ T.ρ i = s8Lam q).card ∧ (K.filter fun i ↦ T.ρ i = s8Lam q) ⊂ K ∧
      T.IsErasable (K.filter fun i ↦ T.ρ i = s8Lam q)

/-- Case 2 of the proof of Lemma 8.6. -/
def S8CaseTwoStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι)),
    T.H1 → T.H3 → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K → (T.restrict K).breaks = 1 →
    T.Closed 1 (-1)

/-- Case 3 of the proof of Lemma 8.6 for the rows (46) (`eq:blk:pent`) with `j ≠ 0`. -/
def S8CaseThreeRotStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι))
    (c : Fin 5 → ι) (j : Fin 5) (s : ℤˣ),
    Odd T.len → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K →
    (T.restrict K).α = [c 0, c 1, c 2, c 3, c 4] →
    (T.restrict K).β = [c (j + 2), c (j + 4), c (j + 1), c (j + 3), c j] → j ≠ 0 →
    T.ρ (c j) = s → T.ρ (c (j + 1)) = s → T.ρ (c (j + 2)) = s → T.ρ (c (j + 3)) = -s →
    T.ρ (c (j + 4)) = -s → T.Closed 1 (-1)

/-- Case 3 of the proof of Lemma 8.6. -/
def S8CaseThreeStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι)),
    T.H1 → T.H3 → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K → (T.restrict K).IsExceptional →
    T.Closed 1 (-1)

/-- **Lemma 8.6** (`lem:config`). -/
def S8ConfigStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E R K : Finset ι) (𝓛 : Finset (Finset ι)),
    T.H1 → T.H2 → T.H3 → T.MaxDoublyOdd E → T.IsConfig E R 𝓛 K → T.Closed 1 (-1)

/-! ## Finding a configuration (Section 8.4) -/

/-- Case 1 of the proof of Proposition 8.1. -/
def S8FindOneStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E L : Finset ι) (𝓛 : Finset (Finset ι)),
    Odd T.len → T.MaxDoublyOdd E → T.AdaptedTo E →
    (T.erase E).IsFirst ((T.erase E).multBits 1) 𝓛 → L ∈ 𝓛 → Odd L.card → ¬ T.ConstOn L →
    ((∀ M ∈ 𝓛, Even M.card → ¬ (T.erase E).posA 𝓛 M < (T.erase E).posA 𝓛 L) ∨
     (∀ M ∈ 𝓛, Even M.card → ¬ (T.erase E).posA 𝓛 L < (T.erase E).posA 𝓛 M)) →
    ∃ U K, T.SameDisplay U ∧ U.IsConfig E E 𝓛 K

/-- Case 2 of the proof of Proposition 8.1: the parts `F` and `Z`, and equations (48),
(49) (`eq:blk:Feven`, `eq:blk:afterF`). -/
def S8LastTwoStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E : Finset ι) (𝓛 : Finset (Finset ι)),
    T.H1 → T.H3 → T.MaxDoublyOdd E → T.AdaptedTo E →
    (T.erase E).IsFirst ((T.erase E).multBits 1) 𝓛 →
    (∀ L ∈ 𝓛, Odd L.card → ¬ T.ConstOn L →
      (∃ M ∈ 𝓛, Even M.card ∧ (T.erase E).posA 𝓛 M < (T.erase E).posA 𝓛 L) ∧
      (∃ M ∈ 𝓛, Even M.card ∧ (T.erase E).posA 𝓛 L < (T.erase E).posA 𝓛 M)) →
    ∃ F ∈ 𝓛, ∃ Z ∈ 𝓛, Even F.card ∧ Even Z.card ∧
      (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 Z ∧
      (∀ p q, (T.erase E).IsBlockAt F p q → Odd p) ∧
      ∀ L ∈ 𝓛, (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 L → L ≠ Z → T.ConstOn L ∧ Odd L.card

/-- The strip `T̂` at `F` is a cut strip adapted to `F`. Here `μ = -(-1)^{r_β(F)} = (-1)^q`. -/
def S8HatAdaptedStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E F : Finset ι) (p q : ℕ), Odd T.len →
    T.DoublyOdd E → T.AdaptedTo E → (T.erase E).IsBlockAt F p q → Even F.card →
    Odd (F.filter fun i ↦ T.ρ i = 1).card →
    T.SameDisplay ((T.cutOff E p q).scaleRho ((-1) ^ q)) ∧
      ((T.cutOff E p q).scaleRho ((-1) ^ q)).AdaptedTo F ∧
      ∀ i, (((T.cutOff E p q).scaleRho ((-1) ^ q)).erase F).multBits 1 i =
        ((T.cutOff E p q).erase F).multBits ((-1) ^ q) i

/-- Equation (52) (`eq:blk:sign`): the ratios of a constant part of odd size, in terms of the numbers of even
parts before it. -/
def S8SignStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Strip ι) (𝓛 : Finset (Finset ι)) (L : Finset ι),
    S.IsRegular (S.multBits 1) 𝓛 → L ∈ 𝓛 → Odd L.card → S.ConstOn L →
    ∀ i ∈ L, S.ρ i = -(-1) ^
      ((𝓛.filter fun M ↦ Even M.card ∧ S.posA 𝓛 M < S.posA 𝓛 L).card +
       (𝓛.filter fun M ↦ Even M.card ∧ S.posB 𝓛 M < S.posB 𝓛 L).card)

/-- The strip at `F`: equation (51) (`eq:blk:second`) and the properties of the entries. -/
def S8SecondStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (T : Strip ι) (E F Z : Finset ι) (𝓛 : Finset (Finset ι)) (p q : ℕ),
    Odd T.len → T.MaxDoublyOdd E → T.AdaptedTo E →
    (T.erase E).IsFirst ((T.erase E).multBits 1) 𝓛 → F ∈ 𝓛 → Z ∈ 𝓛 → Even F.card →
    Even Z.card → (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 Z →
    (T.erase E).IsBlockAt F p q → Odd p →
    (∀ L ∈ 𝓛, (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 L → L ≠ Z → T.ConstOn L ∧ Odd L.card) →
    ((T.cutOff E p q).scaleRho ((-1) ^ q)).IsSecond E F Z (insert E (𝓛.erase F))

/-- The test at `F` and the configuration at `F`. -/
def S8SecondTestStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (U : Strip ι) (E F Z : Finset ι) (𝓔 : Finset (Finset ι)),
    Odd U.len → U.MaxDoublyOdd E → U.DoublyOdd F → Disjoint F E → U.IsSecond E F Z 𝓔 →
    ¬ U.Closed 1 (-1) → ∃ 𝓛 K, U.IsConfig E F 𝓛 K

end SignedPermutationSnarks
end GraphPuzzles
