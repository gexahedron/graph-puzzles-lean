module

@[expose] public section

/-!
# The two searches of Section 4: the computation

Core Lean only. The closed Booleans `checkA` and `checkB` are the searches (a) and (b) of
Section 4 of *Graph Puzzles IV.8*. The step from a state to the states visited from it is the
function `step`; the search itself is the generic function `explore`.

* A *state* (`State`) has two rows. A row is a list of `Gap`s: the placed label `lab`, followed by
  a gap of width class `w` (`0`, `1`: exactly so many slots; `2`: a positive even number; `3`: an
  odd number, at least three) whose unplaced labels belong to the group `g`. Both rows start with
  the label `0`. The placed labels are `0, …, k - 1` in the order in which they were placed.
* A *point* (`Pt`) describes a placed label or a candidate by its key and the parity of its
  position on each row, both rows being cut at the label `0`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Search

/-! ### Generic exploration -/

/-- Depth-first exploration with fuel. `step s = none`: the state `s` is rejected. Otherwise
`leaf s` must hold and all states of the list are explored. -/
def explore {σ : Type} (step : σ → Option (List σ)) (leaf : σ → Bool) : Nat → σ → Bool
  | 0, _ => false
  | m + 1, s =>
    match step s with
    | none => true
    | some l => leaf s && l.all (explore step leaf m)

/-! ### States -/

/-- A placed label `lab`, followed by a gap of width class `w` in the group `g`. -/
structure Gap where
  lab : Nat
  w : Nat
  g : Nat

/-- The rows `A` and `B`, both starting with the label `0`. -/
structure State where
  a : List Gap
  b : List Gap

/-- The number of placed labels; also the next label to be placed. -/
def State.k (s : State) : Nat := s.a.length

/-- All widths are zero. -/
def complete (s : State) : Bool := s.a.all (fun x ↦ x.w == 0) && s.b.all (fun x ↦ x.w == 0)

/-- The sum of the widths of the gaps of the group `g`. -/
def wsum (g : Nat) : List Gap → Nat
  | [] => 0
  | x :: l => (if x.g == g then x.w else 0) + wsum g l

/-- Some gap of the group `g` has width `2` or `3`. -/
def wide (g : Nat) (l : List Gap) : Bool := l.any fun x ↦ x.g == g && Nat.ble 2 x.w

/-- The rejection rule of Section 4.2 for one group, from the sums `p`, `q` on the two rows. -/
def groupOne (s : State) (g : Nat) : Bool :=
  let p := wsum g s.a
  let q := wsum g s.b
  (p + q) % 2 == 0 && (p == q || (if p < q then wide g s.a else wide g s.b))

/-- The test of Section 4.2. -/
def groupOK (s : State) : Bool := (List.range s.k).all (groupOne s)

/-- The number `b`: the sum over the groups of the larger of the two sums. -/
def bound (s : State) : Nat :=
  (List.range s.k).foldl (fun t g ↦ t + max (wsum g s.a) (wsum g s.b)) 0

/-! ### Points -/

/-- A placed label or a candidate. `ka`, `kb`: the keys; `ca`, `cb`: the parities of the
positions. `out`, `inn`: the sets of placed labels `x` with an arrow from the point to `x`, from
`x` to the point, as bit masks. For a candidate (`lab` is then the number of placed labels):
`la`, `lb` are the placed labels before its gaps, `wa`, `wb` the widths of its gaps, `pa`, `pb`
the parities of the distances from `la`, `lb`, and `g` is its group. -/
structure Pt where
  lab : Nat
  ka : Nat
  ca : Nat
  kb : Nat
  cb : Nat
  la : Nat := 0
  wa : Nat := 0
  pa : Nat := 0
  lb : Nat := 0
  wb : Nat := 0
  pb : Nat := 0
  g : Nat := 0
  out : Nat := 0
  inn : Nat := 0

/-- The parity of the forward distance from a label with key `q` and parity `c` to a label with
key `q'` and parity `c'` (formula (4.2) of the paper). -/
def fp (c q c' q' : Nat) : Nat := (c + c' + if q' < q then 1 else 0) % 2

/-- The parity of the distance from `x` to `y` on the row `A`. -/
def dA (x y : Pt) : Nat := fp x.ca x.ka y.ca y.ka

/-- The parity of the distance from `x` to `y` on the row `B`. -/
def dB (x y : Pt) : Nat := fp x.cb x.kb y.cb y.kb

/-- The key and the parity of the position of the placed label `x` on a row; `i` is the rank and
`c` the parity of the position of the first label of the list. -/
def look (x : Nat) : Nat → Nat → List Gap → Nat × Nat
  | _, _, [] => (0, 0)
  | i, c, y :: l => if y.lab == x then (2 * i, c) else look x (i + 1) ((c + 1 + y.w) % 2) l

/-- The placed label `x` without its arrows. -/
def placedPt (s : State) (x : Nat) : Pt :=
  let u := look x 0 0 s.a
  let v := look x 0 0 s.b
  { lab := x, ka := u.1, ca := u.2, kb := v.1, cb := v.2 }

/-- The set of the labels `x` in the list with an arrow from `y` to `x`. -/
def outMask (y : Pt) : List Pt → Nat
  | [] => 0
  | x :: l =>
    if x.lab != y.lab && dA y x == 1 && dB y x == 1 then (1 <<< x.lab) ||| outMask y l
    else outMask y l

/-- The set of the labels `x` in the list with an arrow from `x` to `y`. -/
def innMask (y : Pt) : List Pt → Nat
  | [] => 0
  | x :: l =>
    if x.lab != y.lab && dA y x == 0 && dB y x == 0 then (1 <<< x.lab) ||| innMask y l
    else innMask y l

/-- Enter the arrows between the point and the placed labels. -/
def withArrows (ps : List Pt) (y : Pt) : Pt := { y with out := outMask y ps, inn := innMask y ps }

/-- The placed labels `0, …, k - 1` as points. -/
def placed (s : State) : List Pt :=
  let ps := (List.range s.k).map (placedPt s)
  ps.map (withArrows ps)

/-! ### Candidates -/

/-- The parities of distances that occur in a gap of positive width. -/
def pars (w : Nat) : List Nat := if w == 1 then [1] else [1, 0]

/-- The gaps of positive width of a row, each with its rank and the parity of the position of its
preceding label. -/
def openGaps : Nat → Nat → List Gap → List (Nat × Nat × Gap)
  | _, _, [] => []
  | i, c, x :: l =>
    if x.w == 0 then openGaps (i + 1) ((c + 1) % 2) l
    else (i, c, x) :: openGaps (i + 1) ((c + 1 + x.w) % 2) l

/-- All candidates of the state, without arrows. -/
def cands (s : State) : List Pt :=
  let gb := openGaps 0 0 s.b
  (openGaps 0 0 s.a).flatMap fun u ↦ gb.flatMap fun v ↦
    if u.2.2.g == v.2.2.g then
      (pars u.2.2.w).flatMap fun p ↦ (pars v.2.2.w).map fun q ↦
        { lab := s.k, ka := 2 * u.1 + 1, ca := (u.2.1 + p) % 2, kb := 2 * v.1 + 1,
          cb := (v.2.1 + q) % 2, la := u.2.2.lab, wa := u.2.2.w, pa := p, lb := v.2.2.lab,
          wb := v.2.2.w, pb := q, g := u.2.2.g }
    else []

/-- (T1): `y → s → t → y` for some placed labels `s` and `t`. -/
def testOne (ps : List Pt) (y : Pt) : Bool :=
  ps.any fun x ↦ y.out.testBit x.lab && (x.out &&& y.inn) != 0

/-- The placed label `z` is adjacent in the agreement graph to the point `x`. -/
def adj (z x : Pt) : Bool := x.out.testBit z.lab || x.inn.testBit z.lab

/-- The number of pairs of the list that are adjacent is odd. The earlier member of each pair must
be a placed label. -/
def oddEdges : List Pt → Bool
  | [] => false
  | x :: l => l.foldl (fun e z ↦ e ^^ adj x z) (oddEdges l)

/-- Three points of the list are pairwise adjacent. At most the last member of the list is a
candidate. -/
def hasTri : List Pt → Bool
  | [] => false
  | x :: l => hasTri l || (let m := l.filter (adj x); m.any fun u ↦ m.any (adj u))

/-- The set of the labels of the list. -/
def mask : List Pt → Nat
  | [] => 0
  | x :: l => (1 <<< x.lab) ||| mask l

/-- The members of the set `S` in the list have the parities `p`, `1 - p`, `p`, …, where the
second component of an entry is the parity of its distance from the candidate. -/
def alternates (S : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | p, u :: l => if S.testBit u.1 then u.2 == p && alternates S (1 - p) l else alternates S p l

/-- Some sublist `M` of the list, nonempty, of even length, and with distances from the candidate
of parities `p`, `1 - p`, …, `0`, passes the test: `test (M.reverse ++ L)`. The second component
of an entry is the parity of its distance from the candidate. -/
def someSup (test : List Pt → Bool) : Nat → List Pt → List (Pt × Nat) → Bool
  | _, _, [] => false
  | p, L, u :: l =>
    (u.2 == p && ((p == 0 && test (u.1 :: L)) || someSup test (1 - p) (u.1 :: L) l)) ||
      someSup test p L l

/-- The support `L` violates the sign rule or, in the search (b), contains a triangle and is a
proper support; the second row is examined last. `L` ends with the candidate. -/
def supTest (tri : Bool) (k b : Nat) (bs : List (Nat × Nat)) (L : List Pt) : Bool :=
  (oddEdges L || (tri && (L.length ≤ k || 1 < b) && hasTri L)) && alternates (mask L) 1 bs

/-- The list read from the entry of rank `i + 1`. -/
def turn {α : Type} (i : Nat) (l : List α) : List α := l.drop (i + 1) ++ l.take (i + 1)

/-- The tests (T1), (T2) and (T3). `pa` and `pb` are the placed points in the orders of `A` and
`B`, and `b` is the bound of Section 4.2. -/
def candOK (tri : Bool) (k b : Nat) (ps pa pb : List Pt) (y : Pt) : Bool :=
  !testOne ps y &&
    !someSup (supTest tri k b ((turn (y.kb / 2) pb).map fun x ↦ (x.lab, dB y x))) 1 [y]
      ((turn (y.ka / 2) pa).map fun x ↦ (x, dA y x))

/-- The placed points in the order of a row. -/
def inOrder (ps : List Pt) (l : List Gap) : List Pt :=
  l.flatMap fun x ↦ ps.filter fun p ↦ p.lab == x.lab

/-- The candidates that pass (T1), (T2) and (T3). -/
def goodCands (tri : Bool) (s : State) (ps : List Pt) : List Pt :=
  let pa := inOrder ps s.a
  let pb := inOrder ps s.b
  let b := bound s
  ((cands s).map (withArrows ps)).filter (candOK tri s.k b ps pa pb)

/-- Every parity of slots that occurs in a gap is represented by a candidate. -/
def represented (s : State) (ys : List Pt) : Bool :=
  (s.a.all fun x ↦ x.w == 0 || (pars x.w).all fun p ↦ ys.any fun y ↦ y.la == x.lab && y.pa == p) &&
    s.b.all fun x ↦ x.w == 0 || (pars x.w).all fun p ↦ ys.any fun y ↦ y.lb == x.lab && y.pb == p

/-! ### Covered arrows -/

/-- A point seen from a placed label `t`, or, both rows and all arrows being reversed, seen
backwards from `t`: the keys counted from `t`, the parities of the distances from `t`, the arrows,
and whether two labels described by the point can lie in its gap on `A`, on `B`. -/
structure View where
  qa : Nat
  da : Nat
  qb : Nat
  db : Nat
  ta : Bool
  tb : Bool
  out : Nat
  inn : Nat
  pt : Pt

/-- The view of `z` from `t` in the arrangement (`rev = false`) or in the reversed arrangement
(`rev = true`). -/
def view (k : Nat) (rev : Bool) (t z : Pt) : View :=
  if rev then
    { qa := (t.ka + 2 * k - z.ka) % (2 * k), da := dA z t, qb := (t.kb + 2 * k - z.kb) % (2 * k),
      db := dB z t, ta := Nat.ble 2 z.wa, tb := Nat.ble 2 z.wb, out := z.inn, inn := z.out, pt := z }
  else
    { qa := (z.ka + 2 * k - t.ka) % (2 * k), da := dA t z, qb := (z.kb + 2 * k - t.kb) % (2 * k),
      db := dB t z, ta := Nat.ble 2 z.wa, tb := Nat.ble 2 z.wb, out := z.out, inn := z.inn, pt := z }

/-- The positions on `B` of the labels `0, …, 4` in the four patterns, whose orders on `B` are
`02431`, `03241`, `04132`, `04213`, and the head. -/
def patterns : List (List Nat × Nat) :=
  [([0, 4, 1, 3, 2], 3), ([0, 4, 2, 1, 3], 3), ([0, 2, 4, 3, 1], 3), ([0, 3, 2, 4, 1], 1)]

/-- The arrow `i → j` of the pattern with positions `P` on `B`. -/
def patArrow (P : List Nat) (i j : Nat) : Bool :=
  i != j && (j + 5 - i) % 5 % 2 == 1 && (P.getD j 0 + 5 - P.getD i 0) % 5 % 2 == 1

/-- The key `q` can be the key of a label standing before a label with key `q'`. -/
def before (q q' : Nat) (tie : Bool) : Bool := Nat.blt q q' || (q == q' && tie)

/-- Conditions (V1) (orders) and (V2) for the labels `i` and `j` of the pattern, described by the
points `x` and `y`. -/
def compat (P : List Nat) (i j : Nat) (x y : View) : Bool :=
  (if i < j then before x.qa y.qa x.ta else before y.qa x.qa x.ta) &&
    (if P.getD i 0 < P.getD j 0 then before x.qb y.qb x.tb else before y.qb x.qb x.tb) &&
    (!patArrow P i j || y.out &&& x.inn == 0) && (!patArrow P j i || x.out &&& y.inn == 0)

/-- Condition (V1) (parities) for the label `i` of the pattern. -/
def roleOK (P : List Nat) (i : Nat) (x : View) : Bool :=
  x.da == i % 2 && x.db == P.getD i 0 % 2

/-- An accepted choice for the pattern `P` with the head `h` in the role `e`; `i`, `j`, `l` are
the three other roles. -/
def choice (P : List Nat) (e i j l : Nat) (vs : List View) (h : View) : Bool :=
  (vs.filter fun x ↦ roleOK P i x && compat P e i h x).any fun x ↦
    (vs.filter fun y ↦ roleOK P j y && compat P e j h y && compat P i j x y).any fun y ↦
      vs.any fun z ↦ roleOK P l z && compat P e l h z && compat P i l x z && compat P j l y z

/-- The arrow from the root to `h` has an accepted choice. -/
def covered (vs : List View) (h : View) : Bool :=
  patterns.any fun P ↦ if P.2 == 1 then choice P.1 1 2 3 4 vs h else choice P.1 3 1 2 4 vs h

/-- The test for the arrows from the placed label `t` (`rev = false`), or for the arrows from
candidates to `t` (`rev = true`): `none` if an arrow between placed labels has no accepted choice;
otherwise the candidates that remain. -/
def sweepOne (ps : List Pt) (t : Pt) (rev : Bool) (ys : List Pt) : Option (List Pt) :=
  let k := ps.length
  let vs := ((ps.filter fun x ↦ x.lab != t.lab) ++ ys).map (view k rev t)
  let hs := vs.filter fun x ↦ x.da == 1 && x.db == 1
  if !rev && hs.any (fun h ↦ h.pt.lab != k && !covered vs h) then none
  else some ((vs.filter fun h ↦ h.pt.lab == k &&
    (!(h.da == 1 && h.db == 1) || covered vs h)).map View.pt)

/-- The test for a list of roots, together with the test `represented`. -/
def sweep (s : State) (ps : List Pt) : List (Pt × Bool) → List Pt → Option (List Pt)
  | [], ys => some ys
  | u :: l, ys =>
    match sweepOne ps u.1 u.2 ys with
    | none => none
    | some zs => if represented s zs then sweep s ps l zs else none

/-- Repeat the test until no candidate is discarded. -/
def prune (s : State) (ps : List Pt) (roots : List (Pt × Bool)) :
    Nat → List Pt → Option (List Pt)
  | 0, ys => some ys
  | m + 1, ys =>
    match sweep s ps roots ys with
    | none => none
    | some zs => if zs.length == ys.length then some zs else prune s ps roots m zs

/-- All tests of Sections 4.2 and 4.3: `none` if the state is rejected, otherwise the surviving
candidates. `tri` is `false` in the search (a) and `true` in the search (b). -/
def survivors (tri : Bool) (s : State) : Option (List Pt) :=
  if groupOK s then
    let ps := placed s
    let ys := goodCands tri s ps
    if represented s ys then
      if tri then prune s ps (ps.flatMap fun t ↦ [(t, false), (t, true)]) (ys.length + 1) ys
      else some ys
    else none
  else none

/-! ### The states visited from a state -/

/-- The divisions (4.1) of a gap of width `w` by a slot at a distance of parity `p` from the
label before the gap. -/
def splits (w p : Nat) : List (Nat × Nat) :=
  ([0, 1, 2, 3].flatMap fun u ↦ [0, 1, 2, 3].map fun v ↦ (u, v)).filter fun t ↦
    (t.1 + 1) % 2 == p && (t.1 + 1 + t.2) % 2 == w % 2 && Nat.ble w (t.1 + 1 + t.2) &&
      (w != 1 || t.1 + 1 + t.2 == 1)

/-- Place the label `x` in the gap after the label `l`, divided into the widths `t`; both new gaps
belong to the group `g`. -/
def insertGap (l x g : Nat) (t : Nat × Nat) : List Gap → List Gap
  | [] => []
  | y :: r => if y.lab == l then ⟨l, t.1, g⟩ :: ⟨x, t.2, g⟩ :: r else y :: insertGap l x g t r

/-- Place the candidate `y` in all ways; its new gaps on `A` belong to the group `g`, those on `B`
to the group `g'`. -/
def placeAll (s : State) (y : Pt) (g g' : Nat) : List State :=
  (splits y.wa y.pa).flatMap fun t ↦ (splits y.wb y.pb).map fun t' ↦
    ⟨insertGap y.la s.k g t s.a, insertGap y.lb s.k g' t' s.b⟩

/-- Lexicographic order on triples. -/
def lexLt (x y : Nat × Nat × Nat) : Bool :=
  Nat.blt x.1 y.1 || (x.1 == y.1 && (Nat.blt x.2.1 y.2.1 || (x.2.1 == y.2.1 && Nat.blt x.2.2 y.2.2)))

/-- The gaps of width `1`: the number of candidates using the gap, the row (`0` for `A`), and the
label before the gap. -/
def singles (s : State) (ys : List Pt) : List (Nat × Nat × Nat) :=
  ((s.a.filter fun x ↦ x.w == 1).map fun x ↦
      (ys.countP fun y ↦ y.la == x.lab, 0, x.lab)) ++
    (s.b.filter fun x ↦ x.w == 1).map fun x ↦ (ys.countP fun y ↦ y.lb == x.lab, 1, x.lab)

/-- The least member of a nonempty list of triples. -/
def least (x : Nat × Nat × Nat) (l : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  l.foldl (fun m y ↦ if lexLt y m then y else m) x

/-- All ways to give to some gaps of the group `g`, other than the gap after the label `l`, the
new group number `x`. -/
def regroup (l g x : Nat) : List Gap → List (List Gap)
  | [] => [[]]
  | y :: r =>
    let rs := regroup l g x r
    if y.lab != l && y.w != 0 && y.g == g then
      rs.map (y :: ·) ++ rs.map (⟨y.lab, y.w, x⟩ :: ·)
    else rs.map (y :: ·)

/-- Some gap of positive width other than the gap after the label `l` belongs to the group `g`. -/
def otherGap (l g : Nat) (r : List Gap) : Bool := r.any fun y ↦ y.lab != l && y.w != 0 && y.g == g

/-- The least group number of a gap of positive width. -/
def leastGroup (s : State) : Nat :=
  ((s.a ++ s.b).filter fun x ↦ x.w != 0).foldl (fun m x ↦ min m x.g) s.k

/-- Step (R3) for the candidate `y`: the part of `A` in the group keeps the group number, and the
group on the other side of the bridge gets the number of the new label. -/
def bridgeAll (s : State) (y : Pt) : List State :=
  let ra := (regroup y.la y.g s.k s.a).filter (otherGap y.la s.k)
  let rb := (regroup y.lb y.g s.k s.b).filter (otherGap y.lb y.g)
  ra.flatMap fun a ↦ rb.flatMap fun b ↦ placeAll ⟨a, b⟩ y y.g s.k

/-- Steps (R2) and (R3): the states visited from an incomplete state with the surviving
candidates `ys`. -/
def children (s : State) (ys : List Pt) : List State :=
  match singles s ys with
  | u :: l =>
    let m := least u l
    (ys.filter fun y ↦ (if m.2.1 == 0 then y.la else y.lb) == m.2.2).flatMap fun y ↦
      placeAll s y y.g y.g
  | [] =>
    let g := leastGroup s
    (ys.filter fun y ↦ y.g == g).flatMap (bridgeAll s)

/-- The search step: `none` if the state is rejected. -/
def step (tri : Bool) (s : State) : Option (List State) :=
  match survivors tri s with
  | none => none
  | some ys => if complete s then some [] else some (children s ys)

/-! ### The search (a) -/

/-- The position vectors of `H₅`, `H_{9a}`, `H_{9b}` and `H_{13}`. -/
def vec5 : List Nat := [0, 2, 1, 4, 3]
def vec9a : List Nat := [0, 2, 4, 6, 1, 8, 5, 3, 7]
def vec9b : List Nat := [0, 2, 7, 4, 8, 6, 1, 5, 3]
def vec13 : List Nat := [0, 2, 11, 4, 9, 6, 10, 8, 12, 7, 1, 5, 3]

/-- The vector `(ε (p_{i + ε j} - p_i) mod m)_j`, with `ε = -1` if `rev`. -/
def shiftVec (p : List Nat) (i : Nat) (rev : Bool) : List Nat :=
  let m := p.length
  (List.range m).map fun j ↦
    if rev then (p.getD i 0 + m - p.getD ((i + m - j) % m) 0) % m
    else (p.getD ((i + j) % m) 0 + m - p.getD i 0) % m

/-- The inverse of a vector that is a permutation of `0, …, m - 1`. -/
def invVec (p : List Nat) : List Nat := (List.range p.length).map fun j ↦ p.idxOf j

/-- The vector `v` belongs to an arrangement equivalent to that of the vector `p`. -/
def equivVec (p v : List Nat) : Bool :=
  (List.range p.length).any fun i ↦ [false, true].any fun e ↦
    let q := shiftVec p i e
    q == v || invVec q == v

/-- The position vector of a complete state: for the labels in the order of `A`, the positions
on `B`, both counted from the label `0`. -/
def stateVec (s : State) : List Nat := s.a.map fun x ↦ (s.b.map Gap.lab).idxOf x.lab

/-- A complete state of the search (a) is equivalent to one of the four arrangements. -/
def leafA (s : State) : Bool :=
  !complete s || (let v := stateVec s
    equivVec vec5 v || equivVec vec9a v || equivVec vec9b v || equivVec vec13 v)

/-- The `16` initial states of the search (a). -/
def initA : List State :=
  [0, 2].flatMap fun u ↦ [1, 3].flatMap fun v ↦ [0, 2].flatMap fun u' ↦ [1, 3].map fun v' ↦
    ⟨[⟨0, u, 0⟩, ⟨1, v, 0⟩], [⟨0, u', 0⟩, ⟨1, v', 0⟩]⟩

/-- The `64` initial states of the search (b). -/
def initB : List State :=
  [1, 3].flatMap fun u ↦ [1, 3].flatMap fun v ↦ [0, 2].flatMap fun w ↦
    [1, 3].flatMap fun u' ↦ [1, 3].flatMap fun v' ↦ [0, 2].map fun w' ↦
      ⟨[⟨0, u, 0⟩, ⟨1, v, 0⟩, ⟨2, w, 0⟩], [⟨0, u', 0⟩, ⟨1, v', 0⟩, ⟨2, w', 0⟩]⟩

/-- **Search (a)**: it ends, and every complete state is equivalent to `H₅`, `H_{9a}`, `H_{9b}` or
`H_{13}`. -/
def checkA : Bool := initA.all (explore (step false) leafA 20)

/-- **Search (b)**: it ends, and no state that passes the tests is complete. -/
def checkB : Bool := initB.all (explore (step true) (fun s ↦ !complete s) 20)

end Search
end PfaffianPermutation
end GraphPuzzles
