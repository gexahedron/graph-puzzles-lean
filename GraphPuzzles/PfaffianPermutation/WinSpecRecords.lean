module

public import GraphPuzzles.PfaffianPermutation.WinSpecLength

@[expose] public section

/-!
# Executable specification, part 4: records of triples (Section 9)

A record is a configuration of three labels: `0` is the mate on `A` of the label `1`, and `2` is
its mate on `B`. The constants at the end (`win5`, …, `records`) are closed terms; `records` is the
closed Boolean of Proposition 6.1.
-/

namespace GraphPuzzles.PfaffianPermutation.WinSpec

/-! ### Records -/

/-- The record of the triple centred at the label `c` of a window (`1 ≤ c`, `c + 1 < w.len`). -/
def recordAt (w : Win) (c : Nat) : Conf :=
  w.conf.pick (if (w.row + (c - 1)) % 2 == 0 then [c - 1, c, c + 1] else [c + 1, c, c - 1])

/-- The three records of a state with five labels. -/
def recordsOf (w : Win) : List Conf := [recordAt w 1, recordAt w 2, recordAt w 3]

/-- All lists that merge two lists. -/
def merges : List Nat → List Nat → List (List Nat)
  | [], l => [l]
  | x :: a, [] => [x :: a]
  | x :: a, y :: b => (merges a (y :: b)).map (x :: ·) ++ (merges (x :: a) b).map (y :: ·)
termination_by a b => a.length + b.length

/-- The types of six labels: `0, 1, 2` with the record `a` and `3, 4, 5` with the record `b`. -/
def pairTypes (a b : Conf) : List (Nat × Nat) := a.types ++ b.types

/-- The possible orders of the six labels on the row `r`: they merge the orders of `a` and `b`,
the gaps do not decrease, and the mates of the two dominoes of this row stand next to each
other. -/
def pairOrders (a b : Conf) (r : Nat) : List (List Nat) :=
  (merges (a.ord r) ((b.ord r).map (· + 3))).filter fun o ↦
    gapSorted ((pairTypes a b).map (codeOn r)) o &&
      (if r == 0 then adjacent o 0 1 && adjacent o 3 4 else adjacent o 1 2 && adjacent o 4 5)

/-- The intervals inside the four dominoes. -/
def pairUnits (P : Points) : List Nat :=
  [dominoUnit P 0 0 1, dominoUnit P 1 1 2, dominoUnit P 0 3 4, dominoUnit P 1 4 5]

/-- The two tests of (P2) for one pair of orders. -/
def pairOK (a b : Conf) (u v : List Nat) : Bool :=
  let R := rowsOf H9b ⟨pairTypes a b, u, v⟩
  signOK R && lengthsOK R (pairUnits R.points)

/-- (P2): some pair of orders passes both tests. -/
def compatible (a b : Conf) : Bool :=
  let V := pairOrders a b 1
  (pairOrders a b 0).any fun u ↦ V.any fun v ↦ pairOK a b u v

/-! ### Relations on numbers of records -/

/-- A relation or a set, as arrays of truth values. -/
abbrev Rel := Array (Array Bool)

/-- The pair `(a, b)` belongs to `P`. -/
def Rel.holds (P : Rel) (a b : Nat) : Bool := (P.getD a #[]).getD b false

/-- The subset of `0, …, n - 1` with the members listed. -/
def setOf (n : Nat) (l : List Nat) : Array Bool :=
  l.foldl (fun s i ↦ s.setIfInBounds i true) (Array.replicate n false)

/-- What the rounds use of a state: the type of its middle label, its five types (both encoded as
`32 * u + v`), for each of the four pairs (row, direction) the types of the labels in the gap of
the middle label that stand before it, its gaps, and the numbers of its middle record and of its
three records. -/
structure Info where
  mid : Nat
  all : List Nat
  before : List (List Nat)
  gaps : Nat
  centre : Nat
  three : List Nat

/-- The number `32 * u + v` of a type. -/
def typeCode (t : Nat × Nat) : Nat := 32 * t.1 + t.2

/-- The types of the labels in the gap of the label `2` on the row `r` that stand before it, in
the forward direction or, if `rev`, in the backward direction. -/
def beforeMid (c : Conf) (r : Nat) (rev : Bool) : List Nat :=
  let code := fun x ↦ (c.codes r).getD x 0
  (((orient rev (c.ord r)).takeWhile (· != 2)).filter fun x ↦ code x / 2 == code 2 / 2).map
    fun x ↦ typeCode (c.types.getD x (0, 0))

/-- The data of a state; `idx` numbers the records. -/
def infoOf (idx : Conf → Nat) (w : Win) : Info where
  mid := typeCode (w.conf.types.getD 2 (0, 0))
  all := w.conf.types.map typeCode
  before := [beforeMid w.conf 0 false, beforeMid w.conf 0 true,
    beforeMid w.conf 1 false, beforeMid w.conf 1 true]
  gaps := w.conf.gaps 9
  centre := idx (recordAt w 2)
  three := (recordsOf w).map idx

instance : Inhabited Info := ⟨⟨0, [], [], 0, 0, []⟩⟩

/-- A window graph of cyclic states with the data of its states. -/
structure System where
  graph : Graph
  infos : Array Info

/-- The data of the state with the number `i`. -/
def System.info (Y : System) (i : Nat) : Info := Y.infos.getD i default

/-! ### The operation (O1)–(O3) -/

/-- The label types that stand before the middle label, for the `k`-th pair (row, direction),
are all marked. -/
def ready (M : Array Bool) (k : Nat) (x : Info) : Bool :=
  (x.before.getD k []).all fun t ↦ M.getD t false

/-- One pass of (O2) over the states of a class. -/
def markPass (Y : System) (cls : List Nat) (k : Nat) (M : Array Bool) : Array Bool :=
  cls.foldl (fun M i ↦
    if ready M k (Y.info i) then M.setIfInBounds (Y.info i).mid true else M) M

/-- The set of marked types is closed under the rule of (O2). -/
def markClosed (Y : System) (cls : List Nat) (k : Nat) (M : Array Bool) : Bool :=
  cls.all fun i ↦ !ready M k (Y.info i) || M.getD (Y.info i).mid false

/-- Passes until the set is closed, at most `fuel` of them. -/
def markLoop (Y : System) (cls : List Nat) (k : Nat) : Nat → Array Bool → Array Bool
  | 0, M => M
  | fuel + 1, M =>
    if markClosed Y cls k M then M else markLoop Y cls k fuel (markPass Y cls k M)

/-- The marked types of a class for the `k`-th pair (row, direction); all types if the passes did
not lead to a closed set. -/
def marks (Y : System) (cls : List Nat) (k : Nat) : Array Bool :=
  let M := markLoop Y cls k 1000 (Array.replicate 576 false)
  if markClosed Y cls k M then M else Array.replicate 576 true

/-- (O3): the states of a class all of whose types are marked in the four markings. -/
def kept (Y : System) (cls : List Nat) : List Nat :=
  let Ms := [marks Y cls 0, marks Y cls 1, marks Y cls 2, marks Y cls 3]
  cls.filter fun i ↦ (Y.info i).all.all fun t ↦ Ms.all fun M ↦ M.getD t false

/-- One repetition of (O1)–(O3). -/
def opStep (Y : System) (s : Array Bool) : Array Bool :=
  setOf Y.graph.states.size ((classes Y.graph s).flatMap (kept Y))

/-- The operation: repeat until nothing changes, at most `fuel` times. -/
def operate (Y : System) : Nat → Array Bool → Array Bool
  | 0, s => s
  | fuel + 1, s => let t := opStep Y s; if t == s then s else operate Y fuel t

/-! ### Tait colourings of `G_H` -/

/-- The colour different from two different colours. -/
def third (a b : Nat) : Nat := 6 - a - b

/-- All lists of `k` colours. -/
def colourLists : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (colourLists k).flatMap fun l ↦ [1, 2, 3].map (· :: l)

/-- The spokes determined by the colours of the links of `A`. -/
def spokesFrom (a : List Nat) : List Nat :=
  (List.range 9).map fun j ↦ third (a.getD j 0) (a.getD ((j + 8) % 9) 0)

/-- The links of `B` determined by the spokes and by the colour `c` of the link `B9`. -/
def linksFrom (spokes : List Nat) (c : Nat) : List Nat :=
  ((H9b.foldl (fun (l, c) a ↦
    let d := third c (spokes.getD a 0)
    (d :: l, d)) (([] : List Nat), c)).1).reverse

/-- The Tait colourings of `G_H` in which `A1` has the colour `2` and `A9` the colour `1`. -/
def taits : List Colouring :=
  ((colourLists 7).flatMap fun l ↦
    let a := 2 :: l ++ [1]
    let s := spokesFrom a
    [1, 2, 3].map fun c ↦ (⟨s, a, linksFrom s c⟩ : Colouring)).filter (Colouring.proper H9b)

/-! ### Conditioning on a record -/

/-- The set of gaps with the numbers `I` on `A` and `J` on `B` (numbers of the paper). -/
def gapSet (I J : List Nat) : Nat :=
  J.foldl (fun g j ↦ g ||| 1 <<< (8 + j)) (I.foldl (fun g j ↦ g ||| 1 <<< (j - 1)) 0)

/-- The three statements of Proposition 6.1. -/
def statements : List Nat :=
  [gapSet [1, 2, 8, 9] [2, 3, 4, 8, 9], gapSet [1, 3, 4, 5, 6] [6, 7, 8, 9],
    gapSet [7, 8, 9] [2, 5, 6]]

/-- The set `Σ_a`. -/
def sigma (Y : System) (P : Rel) (a : Nat) : Array Bool :=
  let row := P.getD a #[]
  Y.infos.map fun x ↦ row.getD x.centre false

/-- The gaps of the labels of the states of a class. -/
def System.gapsOf (Y : System) (cls : List Nat) : Nat :=
  cls.foldl (fun g i ↦ g ||| (Y.info i).gaps) 0

/-- The cases (ii) and (iii), for the list `gs` of the gap sets of the components. -/
def excluded (gs : List Nat) : Bool :=
  (taits.any fun c ↦ gs.all fun g ↦ c.misses 9 g) ||
    statements.any fun J ↦ (gs.foldl (· ||| ·) 0) ||| J == J

/-- The set `Q_a`, for `R` records. -/
def qSet (Y : System) (R : Nat) (P : Rel) (a : Nat) : Array Bool :=
  if P.holds a a then
    let cl := classes Y.graph (operate Y 100000 (sigma Y P a))
    let Q := setOf R (cl.flatMap fun cls ↦ cls.map fun i ↦ (Y.info i).centre)
    if !Q.getD a false || excluded (cl.map Y.gapsOf) then #[] else Q
  else #[]

/-- The replacement (9.1). -/
def round (Y : System) (R : Nat) (P : Rel) : Rel :=
  let Q : Rel := (Array.range R).map (qSet Y R P)
  (Array.range R).map fun a ↦ (Array.range R).map fun b ↦ Q.holds a b && Q.holds b a

/-- Several rounds. -/
def rounds (Y : System) (R : Nat) : Nat → Rel → Rel
  | 0, P => P
  | k + 1, P => rounds Y R k (round Y R P)

/-! ### The cyclic states -/

/-- The numbers of the cyclic states of a graph. -/
def cyclicSet (G : Graph) : Array Bool := setOf G.states.size (classes G G.all).flatten

/-- The cyclic states. -/
def cyclicStates (G : Graph) : List Win :=
  (members G.states.size (cyclicSet G)).map fun i ↦ G.states.getD i default

/-- The windows of `W` whose two states are cyclic. -/
def cyclicWindows (G : Graph) (W : List Win) : List Win :=
  let s := cyclicSet G
  W.filter fun w ↦ s.getD (G.idx w.front) false && s.getD (G.idx w.back) false

/-- The different members of a list, in the order of their first occurrence (untrusted). -/
def distinct (l : List Conf) : Array Conf :=
  let size := 2 * l.length + 1
  (l.foldl (fun (b, out) c ↦
    let h := bucket size c
    if (b.getD h []).contains c then (b, out) else (b.modify h (c :: ·), out.push c))
    (Array.replicate size ([] : List Conf), (#[] : Array Conf))).2

/-- The system of a graph. -/
def mkSystem (idx : Conf → Nat) (G : Graph) : System := ⟨G, G.states.map (infoOf idx)⟩

/-- Every record of a state has its number. -/
def recordsNumbered (recs : Array Conf) (idx : Conf → Nat) (states : List Win) : Bool :=
  states.all fun w ↦ (recordsOf w).all fun c ↦ recs[idx c]? == some c

/-! ### The initial relation -/

/-- The pairs of records that occur in one state (untrusted; see `nearOK`). -/
def nearRel (R : Nat) (Y : System) : Rel :=
  Y.infos.foldl (fun P x ↦ x.three.foldl (fun P a ↦ x.three.foldl (fun P b ↦
    P.modify a fun row ↦ row.setIfInBounds b true) P) P)
    (Array.replicate R (Array.replicate R false))

/-- The initial relation below the diagonal: `(a, b)` with `b < a`. -/
def lowerRel (recs : Array Conf) (near : Rel) : Rel :=
  (Array.range recs.size).map fun a ↦ (Array.range a).map fun b ↦
    near.holds a b || compatible (recs.getD a default) (recs.getD b default)

/-- The initial relation, from its part below the diagonal. -/
def symmetrize (R : Nat) (L : Rel) : Rel :=
  (Array.range R).map fun a ↦ (Array.range R).map fun b ↦
    a == b || L.holds (max a b) (min a b)

/-- (P1): all pairs of records that occur in one state belong to `P`. -/
def nearOK (P : Rel) (Y : System) : Bool :=
  Y.infos.all fun x ↦ x.three.all fun a ↦ x.three.all fun b ↦ P.holds a b

/-! ### The computation -/

/-- The admissible windows of length five for `H_{9b}`. -/
def win5 : List Win := windows H9b 4

/-- The admissible windows of length six that the comparison of lengths does not reject. -/
def win6 : List Win := (extendAll H9b win5).filter (windowOK [])

/-- The window graph of length six. -/
def graphA : Graph := mkGraph win5 win6

/-- The window graph on the cyclic states. -/
def graphB : Graph := mkGraph (cyclicStates graphA) (cyclicWindows graphA win6)

/-- The records of the cyclic states. -/
def recs : Array Conf := distinct ((cyclicStates graphA).flatMap recordsOf)

/-- The numbering of the records. -/
def recTable : Table Conf := Table.ofArray recs

/-- The number of a record. -/
def recIdx (c : Conf) : Nat := recTable.find c

/-- The system of the first six rounds. -/
def systemB : System := mkSystem recIdx graphB

/-- The pairs from (P1). -/
def near : Rel := nearRel recs.size systemB

/-- The initial relation below the diagonal. -/
def lower : Rel := lowerRel recs near

/-- The initial relation `P`. -/
def rel0 : Rel := symmetrize recs.size lower

/-- The relation after round six. -/
def rel6 : Rel := rounds systemB recs.size 6 rel0

/-- The gaps `A2, A5, A6, B1, B9`, as pairs (row, index). -/
def emptyGaps : List (Nat × Nat) := [(0, 1), (0, 4), (0, 5), (1, 0), (1, 8)]

/-- No label of the configuration lies in one of the gaps of the list. -/
def avoids (gaps : List (Nat × Nat)) (c : Conf) : Bool :=
  c.types.all fun t ↦ gaps.all fun g ↦ codeOn g.1 t / 2 != g.2

/-- The windows of length six after the refinement. -/
def win6' : List Win := (win6.filter fun w ↦ avoids emptyGaps w.conf).filter (windowOK emptyGaps)

/-- The window graph after the refinement. -/
def graphC : Graph := mkGraph win5 win6'

/-- The window graph on the states that are cyclic after the refinement. -/
def graphD : Graph := mkGraph (cyclicStates graphC) (cyclicWindows graphC win6')

/-- The system of the last three rounds. -/
def systemD : System := mkSystem recIdx graphD

/-- The relation after round nine. -/
def rel9 : Rel := rounds systemD recs.size 3 rel6

/-- The codes `32 * u + v` of the fifteen types of Table 1. -/
def fifteenCodes : List Nat :=
  [204, 237, 392, 394, 395, 427, 429, 456, 488, 489, 491, 514, 524, 547, 553]

/-- `test` holds for every record `a` with `(a, a)` in `P`. -/
def forDiagonal (P : Rel) (test : Conf → Bool) : Bool :=
  (List.range recs.size).all fun a ↦ !P.holds a a || test (recs.getD a default)

/-- The type of the centre of the record is one of the fifteen. -/
def centreFifteen (c : Conf) : Bool := fifteenCodes.contains (typeCode (c.types.getD 1 (0, 0)))

/-- The four window graphs pass their checks. -/
def graphsOK : Bool :=
  graphA.ok win6 && graphB.ok (cyclicWindows graphA win6) &&
    graphC.ok win6' && graphD.ok (cyclicWindows graphC win6')

/-- The records of all cyclic states have their numbers, and `P` contains the pairs of (P1). -/
def numbersOK : Bool :=
  recordsNumbered recs recIdx (cyclicStates graphA) &&
    recordsNumbered recs recIdx (cyclicStates graphC) && nearOK rel0 systemB

/-- After round six no record on the diagonal has a label in one of the five gaps. -/
def afterSix : Bool := forDiagonal rel6 (avoids emptyGaps)

/-- After round nine the centres of the records on the diagonal have the fifteen types. -/
def afterNine : Bool := forDiagonal rel9 centreFifteen

/-- The computation of Section 9. -/
def records : Bool := graphsOK && numbersOK && afterSix && afterNine

end GraphPuzzles.PfaffianPermutation.WinSpec
