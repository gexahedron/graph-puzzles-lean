module

@[expose] public section

/-!
# Executable specification, part 1: windows, supports, components

Section 5.1 of *Graph Puzzles IV.8* as a computation in core Lean. Nothing is proved here.

Conventions. A row is a number: `0` for `A`, `1` for `B`. An arrangement of `m` anchors is given by
its row `B`, a list `H` of the labels `0, …, m - 1`; its row `A` reads `0, 1, …, m - 1`. The gap
with index `j` is the gap `j + 1` of the paper. A slot code is `2 * j` for a first and `2 * j + 1`
for a second slot of the gap with index `j`. The point `a < m` is an anchor, the point `m + x` is
the outside label `x`.
-/

namespace GraphPuzzles.PfaffianPermutation.WinSpec

/-! ### Configurations: some outside labels with their types and orders -/

/-- Outside labels `0, …, k - 1`: `types` lists their types (slot code on `A`, slot code on `B`),
`ordA` and `ordB` the orders in which they stand on the rows, read from the anchor `0`. -/
structure Conf where
  types : List (Nat × Nat)
  ordA : List Nat
  ordB : List Nat
deriving DecidableEq, Hashable, Inhabited

/-- The slot code on the row `r` of a type. -/
def codeOn (r : Nat) (t : Nat × Nat) : Nat := if r == 0 then t.1 else t.2

/-- The slot codes of the labels on the row `r`. -/
def Conf.codes (c : Conf) (r : Nat) : List Nat := c.types.map (codeOn r)

/-- The order of the labels on the row `r`. -/
def Conf.ord (c : Conf) (r : Nat) : List Nat := if r == 0 then c.ordA else c.ordB

/-- The configuration of the labels listed in `ls`, the label `ls[i]` being renamed `i`. -/
def Conf.pick (c : Conf) (ls : List Nat) : Conf where
  types := ls.map fun x ↦ c.types.getD x (0, 0)
  ordA := (c.ordA.filter ls.contains).map ls.idxOf
  ordB := (c.ordB.filter ls.contains).map ls.idxOf

/-- A slot that carries the point `pt` at a position of parity `par`, counted from the
anchor `0`. -/
structure Slot where
  pt : Nat
  par : Nat

/-- One row: every anchor is followed by the labels of its gap, in the order `ord`. -/
def rowSlots (anchors codes ord : List Nat) : List Slot :=
  anchors.zipIdx.flatMap fun (a, j) ↦
    ⟨a, j % 2⟩ :: (ord.filter fun x ↦ codes.getD x 0 / 2 == j).map fun x ↦
      ⟨anchors.length + x, (j + 1 + codes.getD x 0) % 2⟩

/-- The two rows, with the anchors and the labels of a configuration. -/
structure Rows where
  A : List Slot
  B : List Slot

/-- The rows determined by the arrangement `H` of the anchors and the configuration `c`. -/
def rowsOf (H : List Nat) (c : Conf) : Rows where
  A := rowSlots (List.range H.length) (c.codes 0) c.ordA
  B := rowSlots H (c.codes 1) c.ordB

/-! ### Supports and the sign rule

A set of points is a number: the point `p` belongs to `S` if the bit `p` of `S` is set. -/

/-- `test S k` holds for all sets `S`, with `k` elements, obtained from the start values by adding
points of the row with alternating parities; `last` is the parity of the last point (`2` at the
start). -/
@[specialize] def allAlt (test : Nat → Nat → Bool) : List Slot → Nat → Nat → Nat → Bool
  | [], _, S, k => test S k
  | s :: rest, last, S, k =>
    allAlt test rest last S k &&
      (s.par == last || allAlt test rest s.par (S ||| 1 <<< s.pt) (k + 1))

/-- The points of `S` alternate in parity along the row; `last` as before. -/
def altOn (S : Nat) : List Slot → Nat → Bool
  | [], _ => true
  | s :: rest, last =>
    if S.testBit s.pt then s.par != last && altOn S rest s.par else altOn S rest last

/-- The points of `S` in the order of the row. -/
def pointsIn (S : Nat) : List Slot → List Nat
  | [] => []
  | s :: row => if S.testBit s.pt then s.pt :: pointsIn S row else pointsIn S row

/-- The number of members of `a` that stand before `x` in the list. -/
def countBefore (x : Nat) (a : List Nat) : List Nat → Nat
  | [] => 0
  | y :: b => if y == x then 0 else (if a.contains y then 1 else 0) + countBefore x a b

/-- The number of pairs in opposite orders in the lists `a` and `b` (of the same points). -/
def inversions : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: a, b => countBefore x a b + inversions a b

/-- The sign rule (2.1) for a set `S` of size `k`. -/
def signRule (R : Rows) (S k : Nat) : Bool :=
  inversions (pointsIn S R.A) (pointsIn S R.B) % 2 == (k - 1) / 2 % 2

/-- `test S k` holds for all supports `S` among the points; `k` is the size of `S`. -/
@[inline] def allSupports (R : Rows) (test : Nat → Nat → Bool) : Bool :=
  allAlt (fun S k ↦ k % 2 == 0 || !altOn S R.B 2 || test S k) R.A 2 0 0

/-- All supports satisfy the sign rule. -/
def signOK (R : Rows) : Bool := allSupports R (signRule R)

/-! ### Windows -/

/-- A window: the labels `0, 1, …` follow each other on an outside circuit, and the labels `i` and
`i + 1` are mates on the row `(row + i) % 2`. -/
structure Win where
  row : Nat
  conf : Conf
deriving DecidableEq, Hashable, Inhabited

/-- The number of labels. -/
def Win.len (w : Win) : Nat := w.conf.types.length

/-- The admissibility test. -/
def admissible (H : List Nat) (w : Win) : Bool := signOK (rowsOf H w.conf)

/-- The admissible windows of length `1`. -/
def windows1 (H : List Nat) : List Win :=
  ([0, 1].flatMap fun r ↦ (List.range (2 * H.length)).flatMap fun u ↦
    (List.range (2 * H.length)).map fun v ↦ (⟨r, [(u, v)], [0], [0]⟩ : Win)).filter (admissible H)

/-- All ways to insert `x` in a list. -/
def inserts (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: (inserts x l).map (y :: ·)

/-- Insert `x` immediately before (`after = false`) or after `y`. -/
def insertAt (x y : Nat) (after : Bool) : List Nat → List Nat
  | [] => []
  | z :: l =>
    if z == y then (if after then y :: x :: l else x :: y :: l) else z :: insertAt x y after l

/-- The gap indices do not decrease along the order. -/
def gapSorted (codes : List Nat) : List Nat → Bool
  | x :: y :: l => codes.getD x 0 / 2 ≤ codes.getD y 0 / 2 && gapSorted codes (y :: l)
  | _ => true

/-- `x` and `y` stand next to each other. -/
def adjacent (ord : List Nat) (x y : Nat) : Bool :=
  ord.idxOf x + 1 == ord.idxOf y || ord.idxOf y + 1 == ord.idxOf x

/-- The other kind of slot of the same domino. -/
def otherSlot (c : Nat) : Nat := if c % 2 == 0 then c + 1 else c - 1

/-- The order on the mate row of the last label after the new label has been added. -/
def mateOrder (w : Win) (r : Nat) : List Nat :=
  let c := (w.conf.codes r).getD (w.len - 1) 0
  insertAt w.len (w.len - 1) (c % 2 == 0) (w.conf.ord r)

/-- The possible orders on the other row `q` when the new label has the code `c` there: the gaps
do not decrease, and no two mates of this row are separated. -/
def freeOrders (w : Win) (q c : Nat) : List (List Nat) :=
  (inserts w.len (w.conf.ord q)).filter fun o ↦
    gapSorted (w.conf.codes q ++ [c]) o &&
      (List.range (w.len - 1)).all fun i ↦ (w.row + i) % 2 != q || adjacent o i (i + 1)

/-- All consistent extensions of a window by one label. -/
def extensions (H : List Nat) (w : Win) : List Win :=
  let r := (w.row + (w.len - 1)) % 2
  let c := otherSlot ((w.conf.codes r).getD (w.len - 1) 0)
  let o := mateOrder w r
  (List.range (2 * H.length)).flatMap fun d ↦ (freeOrders w (1 - r) d).map fun o' ↦
    if r == 0 then ⟨w.row, w.conf.types ++ [(c, d)], o, o'⟩
    else ⟨w.row, w.conf.types ++ [(d, c)], o', o⟩

/-- One step of the generation: the admissible extensions of the windows of a list. -/
def extendAll (H : List Nat) (W : List Win) : List Win :=
  W.flatMap fun w ↦ (extensions H w).filter (admissible H)

/-- The admissible windows of length `l + 1`. -/
def windows (H : List Nat) : Nat → List Win
  | 0 => windows1 H
  | l + 1 => extendAll H (windows H l)

/-- The window of the first labels, all but the last. -/
def Win.front (w : Win) : Win := ⟨w.row, w.conf.pick (List.range (w.len - 1))⟩

/-- The window of the last labels, all but the first. -/
def Win.back (w : Win) : Win := ⟨1 - w.row, w.conf.pick (List.range' 1 (w.len - 1))⟩

/-- The set of the gaps of the labels: the bit `j` for the gap of `A` with index `j`, the bit
`m + j` for the gap of `B` with index `j`. -/
def Conf.gaps (m : Nat) (c : Conf) : Nat :=
  c.types.foldl (fun g t ↦ g ||| 1 <<< (t.1 / 2) ||| 1 <<< (m + t.2 / 2)) 0

/-! ### Numbering the members of a list (untrusted; the uses are checked) -/

/-- A hash table from `α` to numbers. -/
structure Table (α : Type) where
  buckets : Array (List (α × Nat))

/-- The bucket of `x`. -/
def bucket {α : Type} [Hashable α] (size : Nat) (x : α) : Nat :=
  (hash x % size.toUInt64).toNat

/-- The table that sends every member of the array to an index. -/
def Table.ofArray {α : Type} [Hashable α] (l : Array α) : Table α :=
  let size := 2 * l.size + 1
  ⟨l.zipIdx.foldl (fun b p ↦ b.modify (bucket size p.1) (p :: ·)) (Array.replicate size [])⟩

/-- The number of `x`, or `0` if there is none. -/
def Table.find {α : Type} [Hashable α] [BEq α] (t : Table α) (x : α) : Nat :=
  match (t.buckets.getD (bucket t.buckets.size x) []).find? (·.1 == x) with
  | some p => p.2
  | none => 0

/-! ### Window graphs -/

/-- A window graph: the states, the numbering of the states, and the list of the ends of the arcs
that leave each state. -/
structure Graph where
  states : Array Win
  table : Table Win
  succ : Array (List Nat)

/-- The number of a state. -/
def Graph.idx (G : Graph) (s : Win) : Nat := G.table.find s

/-- The graph with the given states and with an arc from `w.front` to `w.back` for each window
`w` of `W`. -/
def mkGraph (states W : List Win) : Graph :=
  let S := states.toArray
  let T := Table.ofArray S
  ⟨S, T, W.foldl (fun g w ↦ g.modify (T.find w.front) (T.find w.back :: ·))
    (Array.replicate S.size [])⟩

/-- The check of a graph: for each window `w` of `W` the states `w.front` and `w.back` have their
numbers, and the arc is present. -/
def Graph.ok (G : Graph) (W : List Win) : Bool :=
  W.all fun w ↦
    G.states[G.idx w.front]? == some w.front && G.states[G.idx w.back]? == some w.back &&
      (G.succ.getD (G.idx w.front) []).contains (G.idx w.back)

/-- The state of the search for strongly connected components. -/
structure Search where
  num : Array Nat
  low : Array Nat
  todo : Array (List Nat)
  done : Array Bool
  comp : Array Nat
  stack : List Nat
  path : List Nat
  time : Nat
  count : Nat

/-- Enter the vertex `v`. -/
def Search.enter (s : Search) (v : Nat) : Search :=
  { s with num := s.num.setIfInBounds v s.time, low := s.low.setIfInBounds v s.time,
           stack := v :: s.stack, path := v :: s.path, time := s.time + 1 }

/-- Give the number of the new component to the stack down to the vertex `v`. -/
def Search.close (s : Search) (v : Nat) : Search :=
  let C := s.stack.takeWhile (· != v) ++ [v]
  { s with stack := s.stack.drop C.length, count := s.count + 1,
           done := C.foldl (fun d u ↦ d.setIfInBounds u true) s.done,
           comp := C.foldl (fun d u ↦ d.setIfInBounds u s.count) s.comp }

/-- Tarjan's search with bounded number of steps. -/
def Search.run (alive : Array Bool) : Nat → Search → Search
  | 0, s => s
  | fuel + 1, s =>
    match s.path with
    | [] => s
    | v :: path =>
      match s.todo.getD v [] with
      | u :: us =>
        let s := { s with todo := s.todo.setIfInBounds v us }
        if !alive.getD u false || s.done.getD u false then run alive fuel s
        else if s.num.getD u 0 == 0 then run alive fuel (s.enter u)
        else
          let l := min (s.low.getD v 0) (s.num.getD u 0)
          run alive fuel { s with low := s.low.setIfInBounds v l }
      | [] =>
        let l := s.low.getD v 0
        let s := { s with path := path }
        let s := match path with
          | [] => s
          | p :: _ => { s with low := s.low.modify p (min l) }
        run alive fuel (if l == s.num.getD v 0 then s.close v else s)

/-- An untrusted component map of the subgraph induced on the set `alive`: the components are
numbered in the order in which the search leaves them. -/
def components (succ : Array (List Nat)) (alive : Array Bool) : Array Nat :=
  let n := succ.size
  let s : Search := ⟨Array.replicate n 0, Array.replicate n 0, succ, Array.replicate n false,
    Array.replicate n 0, [], [], 1, 0⟩
  ((List.range n).foldl (fun s v ↦
    if alive.getD v false && s.num.getD v 0 == 0 then (s.enter v).run alive 1000000000 else s)
    s).comp

/-- The members of a set of numbers below `n`. -/
def members (n : Nat) (alive : Array Bool) : List Nat :=
  (List.range n).filter fun i ↦ alive.getD i false

/-- The ends in `alive` of the arcs that leave `i`. -/
def Graph.next (G : Graph) (alive : Array Bool) (i : Nat) : List Nat :=
  (G.succ.getD i []).filter fun j ↦ alive.getD j false

/-- The check of a component map: numbers are smaller than the number of states, and the number
does not increase along an arc inside `alive`. -/
def compOK (G : Graph) (alive : Array Bool) (comp : Array Nat) : Bool :=
  (members G.states.size alive).all fun i ↦
    comp.getD i 0 < G.states.size &&
      (G.next alive i).all fun j ↦ comp.getD j 0 ≤ comp.getD i 0

/-- The states of `alive` from which an arc leads to a state of the same class, class by class. -/
def grouped (G : Graph) (alive : Array Bool) (comp : Array Nat) : List (List Nat) :=
  (((members G.states.size alive).filter fun i ↦
      (G.next alive i).any fun j ↦ comp.getD j 0 == comp.getD i 0).foldl
    (fun b i ↦ b.modify (comp.getD i 0) (i :: ·))
    (Array.replicate G.states.size [])).toList.filter fun l ↦ !l.isEmpty

/-- The nontrivial components of the subgraph induced on `alive`, as lists of states. If the check
of the component map fails, one class with all states. In both cases the states of a closed walk
inside `alive` lie in one member of the list. -/
def classes (G : Graph) (alive : Array Bool) : List (List Nat) :=
  let comp := components G.succ alive
  if compOK G alive comp then grouped G alive comp else [members G.states.size alive]

/-- The set of all states. -/
def Graph.all (G : Graph) : Array Bool := Array.replicate G.states.size true

/-- The gaps of the labels of the states of a class. -/
def classGaps (m : Nat) (G : Graph) (cls : List Nat) : Nat :=
  cls.foldl (fun g i ↦ g ||| (G.states.getD i default).conf.gaps m) 0

/-! ### Colourings of the restriction to the anchors -/

/-- A colouring of `G_H` with the colours `1, 2, 3`: the spokes in the order of the labels, the
links `A1, …, Am` and the links `B1, …, Bm`. -/
structure Colouring where
  spokes : List Nat
  linksA : List Nat
  linksB : List Nat

/-- Three colours among `1, 2, 3`, all different. -/
def rainbow (a b c : Nat) : Bool :=
  [a, b, c].all [1, 2, 3].contains && a != b && a != c && b != c

/-- The colouring is proper along the row with the anchors `anchors`: at the anchor with the index
`j` the spoke, the link before it and the link after it have different colours. -/
def properRow (spokes anchors links : List Nat) : Bool :=
  anchors.zipIdx.all fun (a, j) ↦
    rainbow (spokes.getD a 0) (links.getD j 0)
      (links.getD ((j + anchors.length - 1) % anchors.length) 0)

/-- The colouring is a Tait colouring of `G_H`. -/
def Colouring.proper (H : List Nat) (c : Colouring) : Bool :=
  properRow c.spokes (List.range H.length) c.linksA && properRow c.spokes H c.linksB

/-- Some colour does not occur on the links of the gaps of the set `gaps`. -/
def Colouring.misses (m : Nat) (c : Colouring) (gaps : Nat) : Bool :=
  [1, 2, 3].any fun x ↦ (List.range m).all fun j ↦
    (!gaps.testBit j || c.linksA.getD j 0 != x) &&
      (!gaps.testBit (m + j) || c.linksB.getD j 0 != x)

end GraphPuzzles.PfaffianPermutation.WinSpec
