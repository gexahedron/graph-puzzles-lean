module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.PfaffianPermutation.StatementsKotzig
public import GraphPuzzles.PfaffianPermutation.SearchSpec
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range

@[expose] public section

/-!
# The two searches of Section 4: the chain of statements

`SmallStatement` (Proposition 4.1 of *Graph Puzzles IV.8*) follows from `checkA = true`,
`checkB = true` and the statements of this file; the deduction is in `SearchMain.lean`.

The arrangement is `π`; the placed labels are `p 0, …, p (k - 1)`; both rows are cut at the slot of
`p 0`, so the position of a label `x` is `posA π p x` on `A` and `posB π p x` on `B`. The groups
are given by a function `γ` on the labels. `Rep π p γ s`: the state `s` represents the arrangement
with these placed labels and groups. `Desc π p γ s y x`: the point `y` describes the label `x`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Search

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-! ### States and arrangements -/

/-- The position of `x` on the row `A` cut at the slot of `p 0`. -/
def posA (_π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (x : Fin n) : ℕ := off (p 0) x

/-- The position of `x` on the row `B` cut at the slot of `p 0`. -/
def posB (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (x : Fin n) : ℕ := off (π (p 0)) (π x)

/-- The width class of a gap with `m` slots. -/
def cls (m : ℕ) : ℕ := if m < 2 then m else 2 + m % 2

/-- The label `x` is not placed. -/
def Unplaced (p : ℕ → Fin n) (k : ℕ) (x : Fin n) : Prop := ∀ i < k, p i ≠ x

/-- The labels of the row stand at increasing positions `f`, and every width is the class of the
number of slots of the gap; the last gap ends at the position `n`. -/
def RowFits (n : ℕ) (f : ℕ → ℕ) : List Gap → Prop
  | [] => True
  | [x] => x.w = cls (n - f x.lab - 1)
  | x :: y :: l => f x.lab < f y.lab ∧ x.w = cls (f y.lab - f x.lab - 1) ∧ RowFits n f (y :: l)

/-- The row `l` represents a row with the position function `f`, apart from the groups. -/
def RowCore (f : Fin n → ℕ) (p : ℕ → Fin n) (k : ℕ) (l : List Gap) : Prop :=
  l.head?.map Gap.lab = some 0 ∧ (l.map Gap.lab).Perm (List.range k) ∧
    RowFits n (fun i ↦ f (p i)) l

/-- The label `x` lies in the gap `u` of the row `l`: the label of `u` is the last placed label
before `x`. (For unplaced labels `x`.) -/
def InGap (f : Fin n → ℕ) (p : ℕ → Fin n) (l : List Gap) (u : Gap) (x : Fin n) : Prop :=
  u ∈ l ∧ f (p u.lab) < f x ∧ ∀ v ∈ l, f (p v.lab) < f x → f (p v.lab) ≤ f (p u.lab)

/-- The unplaced labels in a gap have the group of the gap. -/
def RowGroup (f : Fin n → ℕ) (p : ℕ → Fin n) (k : ℕ) (γ : Fin n → ℕ) (l : List Gap) : Prop :=
  ∀ x, Unplaced p k x → ∀ u, InGap f p l u x → γ x = u.g

/-- The state `s` represents the arrangement `π` with the placed labels `p 0, …, p (k - 1)` and
the groups `γ` of the unplaced labels. -/
structure Rep (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State) : Prop where
  inj : ∀ i < s.k, ∀ j < s.k, p i = p j → i = j
  coreA : RowCore (posA π p) p s.k s.a
  coreB : RowCore (posB π p) p s.k s.b
  groupA : RowGroup (posA π p) p s.k γ s.a
  groupB : RowGroup (posB π p) p s.k γ s.b

/-- An arrow is covered if its labels lie in a support with five labels. -/
def Covered (π : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  ∃ S : Finset (Fin n), IsSupport π S ∧ S.card = 5 ∧ x ∈ S ∧ y ∈ S

/-- Every arrow is covered. -/
def AllCovered (π : Equiv.Perm (Fin n)) : Prop := ∀ x y, Arrow π x y → Covered π x y

/-- No proper support contains a triangle. -/
def NoProperTriangle (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), IsSupport π S → S ≠ Finset.univ → ¬ HasTriangleIn π S

/-- The number of prescribed labels: two in the search (a), three in the search (b). -/
def start (tri : Bool) : ℕ := if tri then 3 else 2

/-- The hypotheses on the arrangement in the search (a) (`tri = false`) and in the search (b)
(`tri = true`): the sign rule, and no proper support contains all prescribed labels; in (b) also
that no proper support contains a triangle and that every arrow is covered. -/
structure Setting (tri : Bool) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) : Prop where
  odd : n % 2 = 1
  sign : SignRule π
  only : ∀ S, IsSupport π S → (∀ i < start tri, p i ∈ S) → S = Finset.univ
  noTriangle : tri = true → NoProperTriangle π
  allCovered : tri = true → AllCovered π

/-! ### Points and labels -/

/-- The number of placed labels before the label `x`. -/
def before' (f : Fin n → ℕ) (p : ℕ → Fin n) (k : ℕ) (x : Fin n) : ℕ :=
  ((Finset.range k).filter fun i ↦ f (p i) < f x).card

/-- The entries of a point for one row: `q` key, `c` parity of the position, `l` the label before
the gap, `w` the width of the gap, `d` the parity of the distance from `l`. -/
def DescRow (f : Fin n → ℕ) (p : ℕ → Fin n) (k : ℕ) (r : List Gap) (x : Fin n)
    (q c l w d : ℕ) : Prop :=
  c = f x % 2 ∧
    (((∃ i < k, p i = x) ∧ q = 2 * before' f p k x ∧ w = 0) ∨
      (Unplaced p k x ∧ q + 1 = 2 * before' f p k x ∧
        ∃ u, InGap f p r u x ∧ l = u.lab ∧ w = u.w ∧ d = (f x - f (p u.lab)) % 2))

/-- The point `y` describes the label `x`. -/
structure Desc (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State) (y : Pt)
    (x : Fin n) : Prop where
  lab : (y.lab < s.k ∧ p y.lab = x) ∨ (y.lab = s.k ∧ Unplaced p s.k x ∧ y.g = γ x)
  rowA : DescRow (posA π p) p s.k s.a x y.ka y.ca y.la y.wa y.pa
  rowB : DescRow (posB π p) p s.k s.b x y.kb y.cb y.lb y.wb y.pb
  out : ∀ i, y.out.testBit i = true ↔ i < s.k ∧ Arrow π x (p i)
  inn : ∀ i, y.inn.testBit i = true ↔ i < s.k ∧ Arrow π (p i) x

/-- The list consists of candidates, and every unplaced label is described by one of them. -/
def Full (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State) (ys : List Pt) :
    Prop :=
  (∀ y ∈ ys, y.lab = s.k) ∧ ∀ x, Unplaced p s.k x → ∃ y ∈ ys, Desc π p γ s y x

/-- **Section 4.3, candidates and formula (4.2).** The list `placed s` describes the placed labels
in their order, and every unplaced label is described by a candidate. -/
def PointsStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    n % 2 = 1 → Rep π p γ s →
    (∃ P : ℕ → Pt, placed s = (List.range s.k).map P ∧ ∀ i < s.k, (P i).lab = i ∧
      Desc π p γ s (P i) (p i)) ∧
    ∀ x, Unplaced p s.k x → ∃ y ∈ (cands s).map (withArrows (placed s)), Desc π p γ s y x

/-- **Formula (4.2)** for two points: distinct keys give the parity of the distance and the order
of the positions; two labels with the same key are candidates in a gap of width `2` or `3`. -/
def DistStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    n % 2 = 1 → Rep π p γ s → ∀ (y z : Pt) (x x' : Fin n), x ≠ x' → Desc π p γ s y x →
    Desc π p γ s z x' →
    (y.ka ≠ z.ka → dA y z = off x x' % 2 ∧ (y.ka < z.ka ↔ posA π p x < posA π p x')) ∧
    (y.kb ≠ z.kb → dB y z = off (π x) (π x') % 2 ∧ (y.kb < z.kb ↔ posB π p x < posB π p x')) ∧
    (y.ka = z.ka → 2 ≤ y.wa ∧ 2 ≤ z.wa) ∧ (y.kb = z.kb → 2 ≤ y.wb ∧ 2 ≤ z.wb)

/-! ### The tests -/

/-- **Section 4.2.** A state that represents an arrangement passes the test of the groups, and at
least `bound s` labels are unplaced. -/
def GroupStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    Rep π p γ s → groupOK s = true ∧ s.k + bound s ≤ n

/-- **Section 4.3, (T1)–(T3).** No candidate that describes a label is discarded. -/
def CandStatement : Prop :=
  ∀ (n : ℕ) (tri : Bool) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    n % 2 = 1 → SignRule π → (tri = true → NoProperTriangle π) → Rep π p γ s →
    ∀ x, Unplaced p s.k x → ∃ y ∈ goodCands tri s (placed s), Desc π p γ s y x

/-- **Section 4.3**, the last rule: every parity that occurs in a gap is represented. -/
def RepresentedStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    Rep π p γ s → ∀ ys, Full π p γ s ys → represented s ys = true

/-- The labels `g 0, …, g 4` have increasing distances `d` of parities `0, 1, 0, 1, 0`, and their
distances `d'` are in the order of the positions `P` and have the parities of these positions. -/
def ReadsPattern (d d' : Fin n → ℕ) (P : List ℕ) (g : ℕ → Fin n) : Prop :=
  (∀ i j, i < j → j < 5 → d (g i) < d (g j)) ∧ (∀ i < 5, d (g i) % 2 = i % 2) ∧
    (∀ i < 5, ∀ j < 5, P.getD i 0 < P.getD j 0 → d' (g i) < d' (g j)) ∧
    ∀ i < 5, d' (g i) % 2 = P.getD i 0 % 2

/-- **Section 4.3, the four patterns.** A support with five labels that contains the arrow
`x → y` reads as one of the four patterns from `x` forwards, and as one of them from `y`
backwards. -/
def PatternStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π → ∀ x y : Fin n, Arrow π x y →
    Covered π x y →
    (∃ P ∈ patterns, ∃ g : ℕ → Fin n, g 0 = x ∧ g P.2 = y ∧
      ReadsPattern (fun z ↦ off x z) (fun z ↦ off (π x) (π z)) P.1 g) ∧
    ∃ P ∈ patterns, ∃ g : ℕ → Fin n, g 0 = y ∧ g P.2 = x ∧
      ReadsPattern (fun z ↦ off z y) (fun z ↦ off (π z) (π y)) P.1 g

/-- **Section 4.3, covered arrows.** If every arrow is covered, the test for one root neither
rejects a state that represents the arrangement nor discards the last candidate describing a
label. -/
def SweepStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    n % 2 = 1 → SignRule π → AllCovered π → Rep π p γ s → ∀ ys, Full π p γ s ys →
    ∀ t ∈ placed s, ∀ rev : Bool, ∃ zs, sweepOne (placed s) t rev ys = some zs ∧
      Full π p γ s zs

/-! ### Unique perfect matchings -/

/-- The graph on the slots in which the slots of the labels of `U` are joined as in `permGraph π`
and all other slots are isolated. -/
def restGraph (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) : SimpleGraph (Bool × Fin n) :=
  SimpleGraph.fromRel fun v w ↦
    (∃ x ∈ U, ∃ y ∈ U, Link x y ∧ v = (false, x) ∧ w = (false, y)) ∨
      (∃ x ∈ U, ∃ y ∈ U, Link (π x) (π y) ∧ v = (true, π x) ∧ w = (true, π y)) ∨
      ∃ x ∈ U, v = (false, x) ∧ w = (true, π x)

/-- The matching of the spokes with labels in `U`. -/
def spokeMate (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (v : Bool × Fin n) : Bool × Fin n :=
  match v with
  | (false, x) => if x ∈ U then (true, π x) else (false, x)
  | (true, q) => if π.symm q ∈ U then (false, π.symm q) else (true, q)

/-- **Section 4.1.** If no proper support contains the set `X`, the spokes are the only perfect
matching of the graph that remains when the slots of the labels of `X`, and of any further labels,
are deleted. -/
def UniqueStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → ∀ X U : Finset (Fin n),
    (∀ S, IsSupport π S → X ⊆ S → S = Finset.univ) → Disjoint X U →
    IsMateFunction (restGraph π U) (spokeMate π U) ∧
      ∀ ν, IsMateFunction (restGraph π U) ν → ν = spokeMate π U

/-- **Section 4.1, the bridge.** For a nonempty set `U` of labels outside `X` some spoke `x` of `U`
is the only edge between the two sides of a partition `c` of the slots. -/
def BridgeStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → ∀ X U : Finset (Fin n),
    (∀ S, IsSupport π S → X ⊆ S → S = Finset.univ) → Disjoint X U → U.Nonempty →
    ∃ x ∈ U, ∃ c : Bool × Fin n → Bool, c (false, x) = true ∧ c (true, π x) = false ∧
      (∀ y ∈ U, y ≠ x → c (false, y) = c (true, π y)) ∧
      (∀ y ∈ U, ∀ z ∈ U, Link y z → c (false, y) = c (false, z)) ∧
      ∀ y ∈ U, ∀ z ∈ U, Link (π y) (π z) → c (true, π y) = c (true, π z)

/-! ### The steps of the search -/

/-- **Formula (4.1)**, for one row. The unplaced label `x` of the gap `u` is placed. The new groups
`γ'` must agree with the row outside the gap `u`, and be `g` inside it. Then for some division of
the width of `u` that agrees with the parity of `x` the new row represents the row. -/
def InsertStatement : Prop :=
  ∀ (n : ℕ) (f : Fin n → ℕ) (p : ℕ → Fin n) (k : ℕ) (l : List Gap), Function.Injective f →
    (∀ x, f x < n) → f (p 0) = 0 → (∀ i < k, ∀ j < k, p i = p j → i = j) → RowCore f p k l →
    ∀ (x : Fin n) (u : Gap) (γ' : Fin n → ℕ) (g : ℕ), Unplaced p k x → InGap f p l u x →
    (∀ z, Unplaced p k z → z ≠ x → ∀ v, InGap f p l v z →
      γ' z = if v.lab = u.lab then g else v.g) →
    ∃ t ∈ splits u.w ((f x - f (p u.lab)) % 2),
      RowCore f (Function.update p k x) (k + 1) (insertGap u.lab k g t l) ∧
      RowGroup f (Function.update p k x) (k + 1) γ' (insertGap u.lab k g t l)

/-- The state `t` represents the arrangement with one more label placed. -/
def Extends (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (s t : State) : Prop :=
  t.k = s.k + 1 ∧ ∃ (p' : ℕ → Fin n) (γ' : Fin n → ℕ), (∀ i < s.k, p' i = p i) ∧ Rep π p' γ' t

/-- **Step (R2).** If some gap has width `1`, some child of the state represents the
arrangement. -/
def SingleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    Rep π p γ s → ∀ ys, Full π p γ s ys → singles s ys ≠ [] →
    ∃ t ∈ children s ys, Extends π p s t

/-- **Step (R3).** If no gap has width `1` and the state is not complete, some child of the state
represents the arrangement. -/
def DoubleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State) (m : ℕ),
    n % 2 = 1 → 3 ≤ n → m ≤ s.k →
    (∀ S, IsSupport π S → (∀ i < m, p i ∈ S) → S = Finset.univ) → Rep π p γ s →
    ∀ ys, Full π p γ s ys → singles s ys = [] → complete s = false →
    ∃ t ∈ children s ys, Extends π p s t

/-! ### Initial and complete states -/

/-- **Section 4.2, initial states of (a).** -/
def InitAStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → ∀ x y : Fin n, Arrow π x y →
    ∃ s ∈ initA, ∃ p : ℕ → Fin n, s.k = 2 ∧ p 0 = x ∧ p 1 = y ∧ Rep π p (fun _ ↦ 0) s

/-- **Section 4.2, initial states of (b).** -/
def InitBStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π → HasTriangleIn π Finset.univ →
    ∃ s ∈ initB, ∃ p : ℕ → Fin n, s.k = 3 ∧ Agree π (p 0) (p 1) ∧ Agree π (p 1) (p 2) ∧
      Agree π (p 0) (p 2) ∧ Rep π p (fun _ ↦ 0) s

/-- **Complete states.** All labels are placed, and `stateVec` is the position vector. -/
def CompleteStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    Rep π p γ s → complete s = true →
    (stateVec s).length = n ∧ ∀ x, (stateVec s).getD (off (p 0) x) 0 = off (π (p 0)) (π x)

/-- **Section 4.5, the comparison of position vectors.** -/
def VectorStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (z : Fin n) (v : List ℕ), v.length = n →
    (∀ x, v.getD (off z x) 0 = off (π z) (π x)) →
    (equivVec vec5 v = true → n = 5) ∧
    (equivVec vec9a v = true → EquivTo π Finset.univ rowB9a) ∧
    (equivVec vec9b v = true → EquivTo π Finset.univ rowB9b) ∧
    (equivVec vec13 v = true → EquivTo π Finset.univ rowB13)

/-- **Section 4.5, the triangles.** The agreement graphs of the three arrangements contain
triangles. -/
def EquivTriangleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 →
    (EquivTo π Finset.univ rowB9a ∨ EquivTo π Finset.univ rowB9b ∨
      EquivTo π Finset.univ rowB13) → HasTriangleIn π Finset.univ

/-! ### The statements (a) and (b) -/

/-- **Statement (a) of Section 4.** -/
def RootedStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π → ∀ x y : Fin n, Arrow π x y →
    (∀ S : Finset (Fin n), IsSupport π S → x ∈ S → y ∈ S → S = Finset.univ) →
    n = 5 ∨ EquivTo π Finset.univ rowB9a ∨ EquivTo π Finset.univ rowB9b ∨
      EquivTo π Finset.univ rowB13

/-- **Statement (b) of Section 4.** -/
def UncoveredStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π → HasTriangleIn π Finset.univ →
    NoProperTriangle π → ∃ x y : Fin n, Arrow π x y ∧ ¬ Covered π x y

/-- The search step does not lose an arrangement: a state that represents it is not rejected, and
if it is not complete, some child represents the arrangement. -/
def StepStatement : Prop :=
  ∀ (n : ℕ) (tri : Bool) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    Setting tri π p → start tri ≤ s.k → Rep π p γ s →
    ∃ l, step tri s = some l ∧ (complete s = false → ∃ t ∈ l, Extends π p s t)

end Search
end PfaffianPermutation
end GraphPuzzles
