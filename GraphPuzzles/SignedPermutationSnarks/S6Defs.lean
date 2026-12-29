module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction

@[expose] public section

/-!
# Two positive rims: definitions

Definitions for Section 6 of *Graph Puzzles V.8*. A strip `T` of odd length stands for a signed
display with two positive rims in cut form, and a nowhere-zero `𝔽₅`-flow is `T.Closed 1 1`.
After switching, the odd class `𝒪` is `T.ratioClass 1` and the even class `ℰ` is
`T.ratioClass (-1)`.

**Ranks and gaps.** Ranks are counted from `0`. The gap `g` of a row, `0 ≤ g ≤ m`, lies between
the labels of ranks `g - 1` and `g`, so gaps have the same numbers as in the paper. In a test, the
row vertex of an ordinary label is named by the rank of this label among *all* labels of the row;
the paper's number of this vertex is `idx j + 1`. Bits, colours and preferred values are `Bool`,
with `true` for `1`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Displays with two positive rims -/

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- Another cut form of the same display with positive rims: the closing edges of `C_A` and `C_B`
are moved by `a` and `b` places. No ratio changes. -/
def S6rot (a b : ℕ) : Strip ι where
  α := T.α.rotate a
  β := T.β.rotate b
  ρ := T.ρ
  nodup := List.nodup_rotate.mpr T.nodup
  perm := ((List.rotate_perm T.α a).trans T.perm).trans (List.rotate_perm T.β b).symm

/-- A positive display of odd length `n ≥ 5` with `|𝒪| ≥ 3` whose graph has no proper
`3`-edge-colouring and which has no closed current system. -/
structure S6Bad : Prop where
  odd : Odd T.len
  five : 5 ≤ T.len
  oddO : Odd (T.ratioClass 1).card
  three : 3 ≤ (T.ratioClass 1).card
  uncol : ¬ T.Colourable
  notClosed : ¬ T.Closed 1 1

/-- A minimal counterexample. -/
def S6MinCex : Prop := T.S6Bad ∧ ∀ U : Strip ι, U.len < T.len → ¬ U.S6Bad

/-- A thin interval: a common interval with at least two labels and exactly one label of `𝒪`. -/
def S6Thin (I : Finset ι) : Prop :=
  T.IsCommonInterval I ∧ 2 ≤ I.card ∧ (I ∩ T.ratioClass 1).card = 1

/-- `𝒥` is the set of the thin intervals that are maximal under inclusion. -/
def S6MaxThin (𝒥 : Finset (Finset ι)) : Prop :=
  ∀ I, I ∈ 𝒥 ↔ T.S6Thin I ∧ ∀ J, T.S6Thin J → I ⊆ J → J = I

/-- The labels of the display in which every `I ∈ 𝒥` is replaced by one label of ratio `1`. Here
`𝒥` consists of disjoint thin intervals and the new label of `I` is the label of `𝒪` in `I`; the
smaller display is `T.restrict (T.S6core 𝒥)`. -/
def S6core (𝒥 : Finset (Finset ι)) : Finset ι :=
  T.labels.filter fun i ↦ T.ρ i = 1 ∨ ∀ I ∈ 𝒥, i ∉ I

/-- `P` is a primitive common interval, expressed without a cut form: no common interval
`L ⊆ P` has `2 ≤ |L| < |P|`. -/
def S6PrimCI (P : Finset ι) : Prop :=
  T.IsCommonInterval P ∧ ∀ L, L ⊆ P → T.IsCommonInterval L → L.card ≤ 1 ∨ L = P

/-- The label `s` has ratio `1` and all other labels have ratio `-1`. -/
structure S6One (s : ι) : Prop where
  mem : s ∈ T.α
  one : T.ρ s = 1
  neg : ∀ i ∈ T.α, i ≠ s → T.ρ i = -1

/-- The properties of the strip of a least odd common interval with one label `s` of `𝒪` in a
minimal counterexample: every block with at least two labels contains `s`, and the only block of
odd size at least `3` that contains `s` is the set of all labels. -/
structure S6OddCtx (s : ι) : Prop where
  isOne : T.S6One s
  odd : Odd T.len
  five : 5 ≤ T.len
  noneg : ∀ J, T.IsBlock J → 2 ≤ J.card → s ∈ J
  least : ∀ J, T.IsBlock J → s ∈ J → Odd J.card → 3 ≤ J.card → J.card = T.len

/-- The hypotheses of Lemma 6.8. -/
structure S6PrimCtx (s : ι) : Prop where
  isOne : T.S6One s
  even : Even T.len
  four : 4 ≤ T.len
  prim : T.IsPrimitive

/-- Every jump of ratio `1` extends over `T`. -/
def S6Jumps : Prop := ∀ a a' b b' : ZMod 5, IsJump 1 a a' b b' → T.Extends a a' b b'

end Strip

/-! ## Types of rows -/

/-- The first current of a row of type N (`true`) or C (`false`). -/
def S6lo (n : Bool) : ZMod 5 := if n then 1 else 2

/-- The last current of a row of type N (`true`) or C (`false`). -/
def S6hi (n : Bool) : ZMod 5 := if n then 2 else 3

/-- The quadruple whose rows have the types `nA` and `nB` extends over `T`. -/
def Strip.S6Ext {ι : Type} [DecidableEq ι] (T : Strip ι) (nA nB : Bool) : Prop :=
  T.Extends (S6lo nA) (S6hi nA) (S6lo nB) (S6hi nB)

/-! ## One row of a test -/

/-- One row of a test: the row `l`, the omitted labels `om`, the number `d` of the row, the
prescribed currents `cur g` (used at outer gaps only) and the bits `bit g` (used at tips only). -/
structure S6Row (ι : Type) where
  l : List ι
  om : Finset ι
  d : Bool
  cur : ℕ → ZMod 5
  bit : ℕ → Bool

namespace S6Row

variable {ι : Type} [DecidableEq ι] (R : S6Row ι)

/-- The label of rank `j` exists and is ordinary. -/
def ord (j : ℕ) : Bool :=
  match R.l[j]? with
  | some i => decide (i ∉ R.om)
  | none => false

/-- The index of the gap `g`: the number of ordinary labels before it. -/
def idx (g : ℕ) : ℕ := ((Finset.range g).filter fun j ↦ R.ord j = true).card

/-- The gap `g` precedes the first label of a portion (initial tip). -/
def isInit (g : ℕ) : Bool := R.ord g && (decide (g = 0) || !R.ord (g - 1))

/-- The gap `g` follows the last label of a portion (final tip). -/
def isFin (g : ℕ) : Bool := decide (0 < g) && R.ord (g - 1) && !R.ord g

/-- The gap `g` is inner: it lies between two ordinary labels. -/
def isInner (g : ℕ) : Bool := decide (0 < g) && R.ord (g - 1) && R.ord g

/-- The gap `g` is a tip, that is, an outer gap next to an ordinary label. Such a gap has exactly
one ordinary neighbour, so tips are named by their gaps. -/
def isTip (g : ℕ) : Bool := R.isInit g || R.isFin g

/-- The rank of the vertex of the tip `g`. -/
def tipRank (g : ℕ) : ℕ := if R.isInit g = true then g else g - 1

/-- The colour of the row vertex at the rank `j`; its number in the paper is `idx j + 1`. -/
def col (j : ℕ) : Bool := decide (Odd (R.idx j + 1 + R.d.toNat))

/-- The colour of the tip `g`. -/
def tipCol (g : ℕ) : Bool := R.col (R.tipRank g)

/-- The preferred value of the tip `g`. -/
def pref (g : ℕ) : Bool := xor (R.tipCol g) (R.bit g)

/-- The tip `g` is selected. -/
def sel (g : ℕ) : Bool := R.isTip g && R.bit g

/-- The current `(-1)^{j+d} (2 + 2b)` of a gap of index `j` and bit `b`. -/
def value (j : ℕ) (b : Bool) : ZMod 5 := (-1) ^ (j + R.d.toNat) * (2 + 2 * if b then 1 else 0)

/-- The vertex at the rank `j` is the vertex of a selected tip. -/
def selAt (j : ℕ) : Bool := (R.isInit j && R.bit j) || (R.isFin (j + 1) && R.bit (j + 1))

/-- The vertex at the rank `j` belongs to `D`. -/
def dAt (s : ι) (j : ℕ) : Bool := R.selAt j || (decide (R.l[j]? = some s) && R.col j)

/-- The conditions (T3) and (T5) for one row. -/
structure Valid (s : ι) : Prop where
  cur_ne : ∀ g, g ≤ R.l.length → R.isInner g = false → R.cur g ≠ 0
  cur_tip : ∀ g, g ≤ R.l.length → R.isTip g = true → R.cur g = R.value (R.idx g) (R.bit g)
  two : ∀ j, ¬ ((R.isInit j = true ∧ R.bit j = true) ∧
    (R.isFin (j + 1) = true ∧ R.bit (j + 1) = true))
  atS : ∀ j, R.l[j]? = some s → R.col j = true → R.selAt j = false

/-- The number of tips `g` with the property `P`. -/
def count (P : ℕ → Bool) : ℕ :=
  ((Finset.range (R.l.length + 1)).filter fun g ↦ (R.isTip g && P g) = true).card

/-- The number of tips. -/
def f : ℕ := R.count fun _ ↦ true

/-- The number of tips of colour `1`. -/
def f1 : ℕ := R.count fun g ↦ R.tipCol g

/-- The number of selected tips of colour `0`. -/
def q0 : ℕ := R.count fun g ↦ R.bit g && !R.tipCol g

/-- The number of selected tips of colour `1`. -/
def q1 : ℕ := R.count fun g ↦ R.bit g && R.tipCol g

/-- The value of `ζ` at the rank `j`. -/
def valAt (ζ : ι → Bool) (j : ℕ) : Bool := (R.l[j]?.map ζ).getD false

/-- The contribution of the gap `g` to the cost: `1` if the two terms of the sequence
`π, ζ(x₁), …, ζ(x_ℓ), π'` on the two sides of the gap differ. -/
def gapCost (ζ : ι → Bool) (g : ℕ) : ℕ :=
  if R.isInner g = true then (if R.valAt ζ (g - 1) ≠ R.valAt ζ g then 1 else 0)
  else if R.isTip g = true then (if R.pref g ≠ R.valAt ζ (R.tipRank g) then 1 else 0)
  else 0

/-- The cost of the portion at the ranks `p, …, q - 1`: the gaps `p, …, q` contribute. -/
def cost (ζ : ι → Bool) (p q : ℕ) : ℕ := ∑ g ∈ Finset.Icc p q, R.gapCost ζ g

/-- The sum of the costs of all portions of the row. -/
def rowCost (ζ : ι → Bool) : ℕ := ∑ g ∈ Finset.range (R.l.length + 1), R.gapCost ζ g

/-- The labels at the ranks `p, …, q - 1` form a portion. -/
def IsPortion (p q : ℕ) : Prop :=
  p < q ∧ q ≤ R.l.length ∧ (∀ j, p ≤ j → j < q → R.ord j = true) ∧
    R.isInit p = true ∧ R.isFin q = true

end S6Row

/-- What (Z3) and (Z4) say about a portion at the ranks `p, …, q - 1` of the row `l` whose tips
have the preferred values `π`, `π'` and whose cost is `c`. No condition if `q ≤ p`. -/
def S6SegOK {ι : Type} (l : List ι) (p q : ℕ) (π π' : Bool) (ζ : ι → Bool) (c : ℕ) : Prop :=
  p < q →
    (π ≠ π' → 1 ≤ c ∧ (c = 1 → ∃ k, p ≤ k ∧ k ≤ q ∧
      ∀ j i, p ≤ j → j < q → l[j]? = some i → ζ i = if j < k then π else π')) ∧
    (π = π' → (c = 0 → ∀ j i, p ≤ j → j < q → l[j]? = some i → ζ i = π) ∧ (c ≠ 0 → 2 ≤ c) ∧
      (c = 2 → ∃ k k', p ≤ k ∧ k < k' ∧ k' ≤ q ∧
        ∀ j i, p ≤ j → j < q → l[j]? = some i → (ζ i ≠ π ↔ k ≤ j ∧ j < k')))

/-- The payments of (Z2) other than the costs of the portions: `2` for every ordinary label
`i ≠ s` that disagrees and `2` for every occurrence of `s` with `ζ = 1`. -/
def Strip.S6pay {ι : Type} [DecidableEq ι] (T : Strip ι) (om : Finset ι) (s : ι)
    (ζA ζB : ι → Bool) : ℕ :=
  2 * ((T.labels \ om).filter fun i ↦ i ≠ s ∧ ζA i ≠ ζB i).card +
    2 * (ζA s).toNat + 2 * (ζB s).toNat

/-! ## Tests -/

/-- The data of a test on a strip. -/
structure S6Test (ι : Type) where
  om : Finset ι
  dA : Bool
  dB : Bool
  curA : ℕ → ZMod 5
  curB : ℕ → ZMod 5
  bitA : ℕ → Bool
  bitB : ℕ → Bool

namespace S6Test

variable {ι : Type} [DecidableEq ι] (E : S6Test ι) (T : Strip ι) (s : ι)

/-- The first row of the test. -/
def rowA : S6Row ι := ⟨T.α, E.om, E.dA, E.curA, E.bitA⟩

/-- The second row of the test. -/
def rowB : S6Row ι := ⟨T.β, E.om, E.dB, E.curB, E.bitB⟩

/-- The conditions (T1), (T3), (T4), (T5). -/
structure Valid : Prop where
  s_ord : s ∉ E.om
  oddM : Odd (T.labels \ E.om).card
  rA : (E.rowA T).Valid s
  rB : (E.rowB T).Valid s
  T4 : ∀ i ∈ T.α, i ∈ E.om →
    E.curA (T.rkA i + 1) ≠ E.curA (T.rkA i) ∧
      E.curB (T.rkB i + 1) - E.curB (T.rkB i) = -(E.curA (T.rkA i + 1) - E.curA (T.rkA i))

/-- The two occurrences of `i` have the same colour. -/
def same (i : ι) : Bool := (E.rowA T).col (T.rkA i) == (E.rowB T).col (T.rkB i)

/-- The vertices of the graph `H` of the test. -/
def verts : Finset (MV ι) :=
  ((Finset.range T.len).filter fun j ↦ (E.rowA T).ord j = true).image MV.u ∪
    ((Finset.range T.len).filter fun k ↦ (E.rowB T).ord k = true).image MV.v ∪
    ((T.labels \ E.om).filter fun i ↦ i ≠ s ∧ E.same T i = true).image MV.w

/-- The edges of `H`, each in one direction. There is no spoke path for `s`. -/
inductive Arc : MV ι → MV ι → Prop
  | rowA (j : ℕ) : (E.rowA T).ord j = true → (E.rowA T).ord (j + 1) = true →
      Arc (.u j) (.u (j + 1))
  | rowB (k : ℕ) : (E.rowB T).ord k = true → (E.rowB T).ord (k + 1) = true →
      Arc (.v k) (.v (k + 1))
  | spoke (i : ι) : i ∈ T.α → i ∉ E.om → i ≠ s → E.same T i = false →
      Arc (.u (T.rkA i)) (.v (T.rkB i))
  | spokeA (i : ι) : i ∈ T.α → i ∉ E.om → i ≠ s → E.same T i = true →
      Arc (.u (T.rkA i)) (.w i)
  | spokeB (i : ι) : i ∈ T.α → i ∉ E.om → i ≠ s → E.same T i = true →
      Arc (.w i) (.v (T.rkB i))

/-- Adjacency in `H`. -/
def Adj (a b : MV ι) : Prop := E.Arc T s a b ∨ E.Arc T s b a

/-- Membership in `D`: the vertices of the selected tips and the occurrences of `s` of
colour `1`. -/
def inD : MV ι → Bool
  | .u j => (E.rowA T).dAt s j
  | .v k => (E.rowB T).dAt s k
  | .w _ => false

/-- The vertices of `H - D`. -/
def rest : Finset (MV ι) := (E.verts T s).filter fun a ↦ E.inD T s a = false

/-- `H - D` has a perfect matching. -/
def HasPM : Prop :=
  ∃ g : MV ι → MV ι, ∀ a ∈ E.rest T s, g a ∈ E.rest T s ∧ E.Adj T s a (g a) ∧ g (g a) = a

/-- The colour of a vertex of `H`; the vertex `w i` gets the colour that the occurrences of `i`
do not have. -/
def vcol : MV ι → Bool
  | .u j => (E.rowA T).col j
  | .v k => (E.rowB T).col k
  | .w i => !(E.rowA T).col (T.rkA i)

/-- The neighbours in `H - D` of the vertices of `Y`. -/
noncomputable def nbrs (Y : Finset (MV ι)) : Finset (MV ι) :=
  open Classical in (E.rest T s).filter fun a ↦ ∃ y ∈ Y, E.Adj T s y a

/-- A set of vertices of colour `1` in `H - D` that violates Hall's condition. -/
def HallSet (Y : Finset (MV ι)) : Prop :=
  Y ⊆ E.rest T s ∧ (∀ y ∈ Y, E.vcol T y = true) ∧ (E.nbrs T s Y).card + 1 ≤ Y.card

/-- The budget `K = f₁ - 4 + 3 q₀ - q₁`. -/
def K : ℤ :=
  (((E.rowA T).f1 + (E.rowB T).f1 : ℕ) : ℤ) - 4 + 3 * (((E.rowA T).q0 + (E.rowB T).q0 : ℕ) : ℤ) -
    (((E.rowA T).q1 + (E.rowB T).q1 : ℕ) : ℤ)

/-- The test is balanced: `2 f₁ - f = 4 (1 + q₁ - q₀)`. -/
def Balanced : Prop :=
  2 * (((E.rowA T).f1 + (E.rowB T).f1 : ℕ) : ℤ) - (((E.rowA T).f + (E.rowB T).f : ℕ) : ℤ) =
    4 * (1 + (((E.rowA T).q1 + (E.rowB T).q1 : ℕ) : ℤ) -
      (((E.rowA T).q0 + (E.rowB T).q0 : ℕ) : ℤ))

/-- The properties (Z1) and (Z2) of a function `ζ` on the row vertices. It is given by two
functions on labels, `ζA` for the first row and `ζB` for the second. -/
structure Zeta (ζA ζB : ι → Bool) : Prop where
  z1A : ∀ g, g ≤ T.len → (E.rowA T).sel g = true →
    (E.rowA T).valAt ζA ((E.rowA T).tipRank g) = (E.rowA T).pref g
  z1B : ∀ g, g ≤ T.len → (E.rowB T).sel g = true →
    (E.rowB T).valAt ζB ((E.rowB T).tipRank g) = (E.rowB T).pref g
  z2 : (((E.rowA T).rowCost ζA + (E.rowB T).rowCost ζB + T.S6pay E.om s ζA ζB : ℕ) : ℤ) ≤ E.K T

end S6Test

/-! ## The tests with one omitted label (proof of Lemma 6.8)

`p` is the rank of the omitted label `r`, counted from `0`; the paper's rank is `p + 1`. The type
of a row is `n` (`true` for N, so `d = n`), and `κ = false` if the increment at `r` is `2`,
`κ = true` if it is `-2`. -/

/-- The bits of a row of a test that omits the label of rank `p`, for a row of length `m`. -/
def S6sBit (n κ : Bool) (p m g : ℕ) : Bool :=
  if g = 0 then n else if g = m then false
  else if g = p then decide (Odd (p + n.toNat + κ.toNat))
  else decide (Even (p + n.toNat + κ.toNat))

/-- A row of a test that omits only `r`; the currents are given by `S6Row.value` at all
gaps (the index of the gap `g` is `g` before `r` and `g - 1` after `r`). -/
def S6sRow {ι : Type} [DecidableEq ι] (l : List ι) (r : ι) (n κ : Bool) : S6Row ι where
  l := l
  om := {r}
  d := n
  cur := fun g ↦ (-1) ^ ((if g ≤ l.idxOf r then g else g - 1) + n.toNat) *
    (2 + 2 * if S6sBit n κ (l.idxOf r) l.length g then 1 else 0)
  bit := S6sBit n κ (l.idxOf r) l.length

/-- The test that omits only `r`; the increment at `r` in the first row is `2` if
`κA = false` and `-2` if `κA = true`, and it is the negative of this in the second row. -/
def Strip.S6sTest {ι : Type} [DecidableEq ι] (T : Strip ι) (r : ι) (nA nB κA : Bool) :
    S6Test ι where
  om := {r}
  dA := nA
  dB := nB
  curA := (S6sRow T.α r nA κA).cur
  curB := (S6sRow T.β r nB (!κA)).cur
  bitA := (S6sRow T.α r nA κA).bit
  bitB := (S6sRow T.β r nB (!κA)).bit

/-- The places allowed for `r` in a row of length `m`: the first place if the increment is `2`,
an interior place, or the last place if the increment is `-2` and the row is of type N. -/
def S6Place (n κ : Bool) (p m : ℕ) : Prop :=
  (p = 0 ∧ κ = false) ∨ (0 < p ∧ p + 1 < m) ∨ (p + 1 = m ∧ κ = true ∧ n = true)

/-- The last column of the table `eq:pos:rows` of the paper. -/
def S6kval (n κ : Bool) (p m : ℕ) : ℕ :=
  if κ then (if p + 1 = m then 6 else if n then 7 else 6)
  else if p = 0 then (if n then 0 else 1) else (if n then 3 else 2)

/-- (D1) for one row: if the increment at `r` is `-2` and the row is of type N, then the rank of
`r` is not `1` (the paper's rank `2`). -/
def S6D1 {ι : Type} [DecidableEq ι] (l : List ι) (r : ι) (n κ : Bool) : Prop :=
  κ = true → n = true → l.idxOf r ≠ 1

/-- (D2) for one row: if the increment at `r` is `2`, the selected tip next to `r` is not at `s`. -/
def S6D2 {ι : Type} [DecidableEq ι] (l : List ι) (s r : ι) (n κ : Bool) : Prop :=
  κ = false →
    (0 < l.idxOf r → Odd (l.idxOf r + n.toNat) → l[l.idxOf r - 1]? ≠ some s) ∧
    (Even (l.idxOf r + n.toNat) → l[l.idxOf r + 1]? ≠ some s)

/-- What (Z1), (Z3) and (Z4) say about one row of a test that omits only `r`: `c₁` is the cost of
the portion before `r` and `c₂` the cost of the portion after `r`. -/
structure S6RowOK {ι : Type} [DecidableEq ι] (l : List ι) (r : ι) (n κ : Bool) (ζ : ι → Bool)
    (c₁ c₂ : ℕ) : Prop where
  before : S6SegOK l 0 (l.idxOf r) true κ ζ c₁
  after : S6SegOK l (l.idxOf r + 1) l.length κ (!n) ζ c₂
  first : n = true → 0 < l.idxOf r → ∀ i, l[0]? = some i → ζ i = true
  prev : 0 < l.idxOf r → Odd (l.idxOf r + n.toNat + κ.toNat) →
    ∀ i, l[l.idxOf r - 1]? = some i → ζ i = κ
  next : Even (l.idxOf r + n.toNat + κ.toNat) → ∀ i, l[l.idxOf r + 1]? = some i → ζ i = κ

end SignedPermutationSnarks
end GraphPuzzles
