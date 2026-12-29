module

public import GraphPuzzles.SignedPermutationSnarks.S7Statements

@[expose] public section

/-!
# Signed permutation snarks: definitions for Section 8

Throughout, `T` is a cut strip (a cut form of the display under consideration), `R` is a doubly
odd interval that occupies the first places of both rows of `T`, and the strip `T|P` of the
paper, `P = V \ R`, is `T.erase R`. Ranks and positions are counted from `0`:

* the paper's `r_α(J)`, `r_β(J)` for a block `J` of `T|P` are `p + 1`, `q + 1` when
  `(T.erase R).IsBlockAt J p q`;
* the paper's positions `c_α(L)`, `c_β(L)` are `posA 𝓛 L + 1`, `posB 𝓛 L + 1`. So "the position is
  even" reads `Odd (posA 𝓛 L)`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-- The union of the members of a set of label sets. -/
def s8Union {ι : Type} [DecidableEq ι] (𝒲 : Finset (Finset ι)) : Finset ι := 𝒲.biUnion id

/-- `L` is the union of at least two members of `𝓔`. -/
def S8Compound {ι : Type} [DecidableEq ι] (𝓔 : Finset (Finset ι)) (L : Finset ι) : Prop :=
  ∃ 𝒲 ⊆ 𝓔, 2 ≤ 𝒲.card ∧ L = s8Union 𝒲

/-- `t(J) = 1` is decidable. -/
instance s8DecTOdd {ι : Type} [DecidableEq ι] (t : ι → Bool) : DecidablePred (Strip.tOdd t) :=
  fun _ ↦ inferInstanceAs (Decidable (Odd _))

/-- The number of members of `𝓔` contained in `L`. -/
def s8Mult {ι : Type} [DecidableEq ι] (𝓔 : Finset (Finset ι)) (L : Finset ι) : ℕ :=
  (𝓔.filter fun e ↦ e ⊆ L).card

/-- The multiplier `λ = (-1)^{r_β(K)}` for a block of least `β`-rank `q` counted from `0`. -/
def s8Lam (q : ℕ) : ℤˣ := (-1) ^ (q + 1)

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-! ## Changes of a cut strip -/

/-- All ratios are multiplied by `μ`. -/
def scaleRho (μ : ℤˣ) : Strip ι := { T with ρ := fun i ↦ μ * T.ρ i }

/-- The first `m` labels and the remaining labels of the first row are reversed separately. For
`m = |R|` this is "the strip obtained by reversing `α`" of Lemma 8.2. -/
def flipA (m : ℕ) : Strip ι where
  α := (T.α.take m).reverse ++ (T.α.drop m).reverse
  β := T.β
  ρ := T.ρ
  nodup := by
    refine List.Perm.nodup_iff ?_ |>.mpr T.nodup
    exact ((List.reverse_perm _).append (List.reverse_perm _)).trans
      (List.Perm.of_eq (List.take_append_drop m T.α))
  perm := (((List.reverse_perm _).append (List.reverse_perm _)).trans
      (List.Perm.of_eq (List.take_append_drop m T.α))).trans T.perm

/-- The same for the second row; the ratios of its first `m` labels change their sign. For
`m = |R|` this is "the strip obtained by reversing `β`" of Lemma 8.2, with the ratios `ρ*`. -/
def flipB (m : ℕ) : Strip ι where
  α := T.α
  β := (T.β.take m).reverse ++ (T.β.drop m).reverse
  ρ := fun i ↦ if T.rkB i < m then -T.ρ i else T.ρ i
  nodup := T.nodup
  perm := T.perm.trans (((List.reverse_perm _).append (List.reverse_perm _)).trans
      (List.Perm.of_eq (List.take_append_drop m T.β))).symm

/-! ## Adapted strips and partitions -/

/-- `T` is adapted to `R`: the labels of `R` occupy the first places of both rows, and an even
number of the other labels have ratio `1`. (That `R` is doubly odd is a separate hypothesis.) -/
def AdaptedTo (R : Finset ι) : Prop :=
  T.IsBlockAt R 0 0 ∧ Even ((T.erase R).ratioClass 1).card

/-- The function with multiplier `lam` on `T`. -/
def multBits (lam : ℤˣ) : ι → Bool :=
  fun i ↦ decide (Odd (T.rkA i + T.rkB i + if T.ρ i ≠ lam then 1 else 0))

/-- `𝓛` is a set of pairwise disjoint blocks of `T` whose union is the set of all labels. -/
structure IsPartition (𝓛 : Finset (Finset ι)) : Prop where
  block : ∀ L ∈ 𝓛, T.IsBlock L
  disj : ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, L ≠ L' → Disjoint L L'
  cover : s8Union 𝓛 = T.labels

/-- The number of parts that precede `L` in the first row. -/
def posA (𝓛 : Finset (Finset ι)) (L : Finset ι) : ℕ :=
  (𝓛.filter fun L' ↦ ∀ a ∈ L', ∀ b ∈ L, T.rkA a < T.rkA b).card

/-- The number of parts that precede `L` in the second row. -/
def posB (𝓛 : Finset (Finset ι)) (L : Finset ι) : ℕ :=
  (𝓛.filter fun L' ↦ ∀ a ∈ L', ∀ b ∈ L, T.rkB a < T.rkB b).card

/-- A regular partition, equation (33) (`eq:blk:part`). The parity of the sum of the two positions is the same for
positions counted from `0` and from `1`. -/
structure IsRegular (t : ι → Bool) (𝓛 : Finset (Finset ι)) : Prop where
  part : T.IsPartition 𝓛
  odd : Odd 𝓛.card
  bits : ∀ L ∈ 𝓛, (tOdd t L ↔ Odd (1 + T.posA 𝓛 L + T.posB 𝓛 L))

/-- A first partition: a regular partition in which every part with at least two labels has
`t(L) = 1` and two even positions. -/
def IsFirst (t : ι → Bool) (𝓛 : Finset (Finset ι)) : Prop :=
  T.IsRegular t 𝓛 ∧ ∀ L ∈ 𝓛, 2 ≤ L.card → tOdd t L ∧ Odd (T.posA 𝓛 L) ∧ Odd (T.posB 𝓛 L)

/-- `J` has property (C1) or (C2) of Lemma 5.2 with respect to `T` and `t`, in the form of
`CompressStatement`. -/
def CProp (t : ι → Bool) (J : Finset ι) : Prop :=
  tOdd t J ∨ (Odd J.card ∧ ∀ J', J' ⊆ J → T.IsBlock J' → Even J'.card → ¬ tOdd t J')

/-- The members of a set are constant. -/
def ConstOn (J : Finset ι) : Prop := ∃ τ : ℤˣ, ∀ i ∈ J, T.ρ i = τ

/-- What Lemmas 5.2 and 4.2 give for a partition `𝓔` of `T` when `H(T, t) - Q` has no perfect
matching: `𝓛` consists of the blocks of an obstruction of the compressed strip `T / 𝓔`, written
as unions of members of `𝓔`, and of the remaining members of `𝓔`. The bits `c, c', e, e'` select
the ends in `Q`. The fields express (O1)–(O4) through (4.7): `s_α(L) ≡ c + posA 𝓛 L`,
`s_β(L) ≡ e + posB 𝓛 L`. -/
structure IsCoarse (t : ι → Bool) (c c' e e' : Bool) (𝓔 𝓛 : Finset (Finset ι)) : Prop where
  part : T.IsPartition 𝓛
  parts : ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L
  compound : ∀ L ∈ 𝓛, S8Compound 𝓔 L →
    tOdd t L ∧ Even (c.toNat + T.posA 𝓛 L) ∧ Even (e.toNat + T.posB 𝓛 L)
  single : ∀ L ∈ 𝓛, L ∈ 𝓔 →
    (tOdd t L ↔ Odd (1 + (c.toNat + T.posA 𝓛 L) + (e.toNat + T.posB 𝓛 L)))
  endA : Odd 𝓛.card ↔ c = c'
  endB : Odd 𝓛.card ↔ e = e'

/-! ## The interval `E` -/

/-- `E` is a doubly odd interval of largest size. -/
def MaxDoublyOdd (E : Finset ι) : Prop :=
  T.DoublyOdd E ∧ ∀ J, T.DoublyOdd J → J.card ≤ E.card

/-! ## Configurations -/

/-- A configuration `(R, T, 𝓛, K)`, Section 8.3. The set `V_α` of the labels that follow `K` in
the first row is described by ranks in `T`. -/
structure IsConfig (E R : Finset ι) (𝓛 : Finset (Finset ι)) (K : Finset ι) : Prop where
  dodd : T.DoublyOdd R
  adapted : T.AdaptedTo R
  regular : (T.erase R).IsRegular ((T.erase R).multBits 1) 𝓛
  mem : K ∈ 𝓛
  K1 : R = E ∨ Disjoint R E
  K2 : ∀ L ∈ 𝓛, (T.ConstOn L ∧ Odd L.card) ∨ tOdd ((T.erase R).multBits 1) L
  K3 : Odd K.card ∧ ¬ T.ConstOn K ∧ Odd ((T.erase R).posA 𝓛 K) ∧ Odd ((T.erase R).posB 𝓛 K)
  K4 : ∀ L ∈ 𝓛, (T.erase R).posA 𝓛 L < (T.erase R).posA 𝓛 K → T.ConstOn L ∧ Odd L.card
  K5 : E ⊂ R ∪ T.labels.filter fun i ↦ ∀ a ∈ K, T.rkA a < T.rkA i

/-- The strip `T^J` for a block `J` with `(T.erase R).IsBlockAt J p q`, where `T` is adapted to
`R`: both rims are cut in front of `J`. -/
def cutOff (R : Finset ι) (p q : ℕ) : Strip ι := T.cutAt (R.card + p) (R.card + q)

/-- The data on the strip `S = T^K | (V \ K)` used in Lemmas 8.8 and 8.9 (`lem:blk:through`,
`lem:blk:jumps`): `𝓔` is the set of entries, `R` is an entry, the entries before `R` in the first
row are those of `V_α` and the entries after `R` are those of `U_α`. So `δ(e) = 1` if and only
if `posA 𝓔 R < posA 𝓔 e`. -/
structure IsRotated (lam : ℤˣ) (𝓔 : Finset (Finset ι)) (R : Finset ι) : Prop where
  part : T.IsPartition 𝓔
  oddN : Odd 𝓔.card
  mem : R ∈ 𝓔
  posR : Odd (T.posA 𝓔 R)
  evenR : Even R.card
  oddV : Odd (T.labels.filter fun i ↦ ∀ a ∈ R, T.rkA i < T.rkA a).card
  oddU : ∀ e ∈ 𝓔, T.posA 𝓔 R < T.posA 𝓔 e → Odd e.card
  even1 : Even (T.ratioClass 1).card
  even2 : Even (T.ratioClass (-1)).card
  bits : ∀ e ∈ 𝓔, (tOdd (T.multBits lam) e ↔
    Odd (1 + T.posA 𝓔 e + T.posB 𝓔 e + if T.posA 𝓔 R < T.posA 𝓔 e then 1 else 0))
  cprop : ∀ e ∈ 𝓔, 2 ≤ e.card → T.CProp (T.multBits lam) e
  max : ∀ X, T.IsBlock X → Even X.card → (∀ e ∈ 𝓔, T.posA 𝓔 e ≤ T.posA 𝓔 R → e ⊆ X) →
    Even (X.filter fun i ↦ T.ρ i ≠ lam).card

/-- The data on the strip `T̂` at `F` (Section 8.4, Case 2): `𝓔` is the set of entries, `Z` and
`E` are entries, the entries before `E` in the first row of `T̂ | (V \ F)` are those of `V_α`.
So `δ(e) = 1` if and only if `posA 𝓔 e < posA 𝓔 E` and `e ≠ Z`. -/
structure IsSecond (E F Z : Finset ι) (𝓔 : Finset (Finset ι)) : Prop where
  adapted : T.AdaptedTo F
  part : (T.erase F).IsPartition 𝓔
  oddN : Odd 𝓔.card
  memZ : Z ∈ 𝓔
  memE : E ∈ 𝓔
  posZ : Odd ((T.erase F).posA 𝓔 Z)
  posE : Odd ((T.erase F).posA 𝓔 E)
  lt : (T.erase F).posA 𝓔 Z < (T.erase F).posA 𝓔 E
  evenZ : Even Z.card
  Z1 : Odd (Z.filter fun i ↦ T.ρ i = 1).card
  bits : ∀ e ∈ 𝓔, (tOdd ((T.erase F).multBits 1) e ↔
    Odd (1 + (T.erase F).posA 𝓔 e + (T.erase F).posB 𝓔 e +
      if (T.erase F).posA 𝓔 e < (T.erase F).posA 𝓔 E ∧ e ≠ Z then 1 else 0))
  good : ∀ e ∈ 𝓔, (T.ConstOn e ∧ Odd e.card) ∨ tOdd ((T.erase F).multBits 1) e
  before : ∀ e ∈ 𝓔, (T.erase F).posA 𝓔 e < (T.erase F).posA 𝓔 E → e ≠ Z →
    T.ConstOn e ∧ Odd e.card
  runs : ∀ 𝒲 ⊆ 𝓔, (∀ e ∈ 𝒲, (T.erase F).posA 𝓔 e < (T.erase F).posA 𝓔 E ∧ e ≠ Z) →
    (T.erase F).IsBlock (s8Union 𝒲) → T.ConstOn (s8Union 𝒲)

end Strip

end SignedPermutationSnarks
end GraphPuzzles
