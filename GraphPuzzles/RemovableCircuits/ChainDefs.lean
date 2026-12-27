module

public import GraphPuzzles.RemovableCircuits.Defs

@[expose] public section

/-!
# Chains at a deleted spoke: definitions and statements

The model display `permGraph π` has the vertices `(b, i)`, the rim edges `inl (b, i)` from
`(b, i)` to `(b, i + 1)`, and the spokes `inr j` from `(false, j)` to `(true, π j)`.  The label of
a vertex is the index of its spoke.

This file fixes the objects of the proof that a display without a removable circuit is the
standard Petersen display, and the statements proved by the separate parts of that proof.

* `IsSpokeCover`, `IsLayerCover`: families of circuits covering the rim edges once and the
  spokes other than a deleted spoke twice.
* `phase`: the two-colouring of the rim edges by the parity of the offset from the deleted spoke.
* `IsChain`: the chain of circuits of the chosen cover, encoded by levels of labels.
* `Link`, `IsEnum`, `IsDiagram`, `LinkMarked`, `IsInsertion`: the compression of two
  neighbouring circuits of the chain, its light Hamilton circuit, and the insertion of a chord.
* `Marks`: the conclusions about marked links.
* `LongPattern`, `chi`: the two final configurations.
-/

namespace GraphPuzzles
namespace RemovableCircuits

open LoopMultigraph

/-- The edges of the model display. -/
abbrev PermEdge (n : ℕ) := (Bool × Fin n) ⊕ Fin n

section Chain

variable {n : ℕ}

/-! ### Covers -/

/-- A family of circuits of the model display that contains every rim edge once, every spoke
other than `s` twice, and the spoke `s` not at all.  For `s = none` every spoke is contained
twice. -/
structure IsSpokeCover (π : Equiv.Perm (Fin n)) (s : Option (Fin n))
    (F : Finset (Finset (PermEdge n))) : Prop where
  circuit : ∀ S ∈ F, ∃ C : (permGraph π).OrdinaryCircuit, C.edges = S
  rim : ∀ x : Bool × Fin n, (F.filter fun S ↦ Sum.inl x ∈ S).card = 1
  spoke : ∀ j : Fin n, (F.filter fun S ↦ Sum.inr j ∈ S).card = if some j = s then 0 else 2

/-- A list of edge sets, each with all degrees zero or two, that together contain every rim edge
once, every spoke other than `s` twice, and the spoke `s` not at all. -/
structure IsLayerCover (π : Equiv.Perm (Fin n)) (s : Option (Fin n))
    (Hs : List (Finset (PermEdge n))) : Prop where
  regular : ∀ H ∈ Hs, ∀ v, (permGraph π).degreeIn H v = 0 ∨ (permGraph π).degreeIn H v = 2
  rim : ∀ x : Bool × Fin n, (Hs.filter fun H ↦ Sum.inl x ∈ H).length = 1
  spoke : ∀ j : Fin n, (Hs.filter fun H ↦ Sum.inr j ∈ H).length = if some j = s then 0 else 2

/-! ### Positions, labels and phases -/

/-- Rotation of the positions of a rim by `k` steps. -/
abbrev rot (n : ℕ) (k : ℤ) : Equiv.Perm (Fin n) := finRotate n ^ k

/-- The position of the end of the spoke `s` on each rim. -/
def rootPos (π : Equiv.Perm (Fin n)) (s : Fin n) (b : Bool) : Fin n := if b then π s else s

/-- A vertex is an end of the spoke `s`. -/
def IsRoot (π : Equiv.Perm (Fin n)) (s : Fin n) (x : Bool × Fin n) : Prop :=
  x.2 = rootPos π s x.1

instance (π : Equiv.Perm (Fin n)) (s : Fin n) (x : Bool × Fin n) : Decidable (IsRoot π s x) := by
  unfold IsRoot; infer_instance

/-- The label of a vertex: the index of its spoke. -/
def lab (π : Equiv.Perm (Fin n)) (x : Bool × Fin n) : Fin n := if x.1 then π.symm x.2 else x.2

/-- The other end of the spoke at a vertex. -/
def across (π : Equiv.Perm (Fin n)) (x : Bool × Fin n) : Bool × Fin n :=
  if x.1 then (false, π.symm x.2) else (true, π x.2)

/-- The number of steps from the position `r` forward to the position `i`. -/
def offset (r i : Fin n) : ℕ := (i.val + (n - r.val)) % n

/-- The colour of the rim edge `inl x`: the parity of its offset from the end of the spoke `s`.
For odd `n` the two rim edges at an end of `s` have the colour `false`, and the two rim edges at
any other vertex have different colours. -/
def phase (π : Equiv.Perm (Fin n)) (s : Fin n) (x : Bool × Fin n) : Bool :=
  decide (offset (rootPos π s x.1) x.2 % 2 = 1)

/-- The rim edge `inl x` is incident with the vertex `w`. -/
def RimAt (x w : Bool × Fin n) : Prop := w = x ∨ w = (x.1, finRotate n x.2)

/-- The edges of colour `c` together with the spokes other than `s`. -/
def phaseLayer (π : Equiv.Perm (Fin n)) (s : Fin n) (c : Bool) : Finset (PermEdge n) :=
  Finset.univ.filter fun e ↦ Sum.elim (fun x ↦ phase π s x == c) (fun j ↦ decide (j ≠ s)) e = true

/-- Adjacency in `phaseLayer π s c`. -/
def LayerAdj (π : Equiv.Perm (Fin n)) (s : Fin n) (c : Bool) (x y : Bool × Fin n) : Prop :=
  (lab π x ≠ s ∧ y = across π x) ∨ (phase π s x = c ∧ y = (x.1, finRotate n x.2)) ∨
    (phase π s y = c ∧ x = (y.1, finRotate n y.2))

/-- The other end of the rim edge of colour `c` at a vertex that is not an end of `s`. -/
def rimNext (π : Equiv.Perm (Fin n)) (s : Fin n) (c : Bool) (x : Bool × Fin n) : Bool × Fin n :=
  (x.1, rot n (if phase π s x = c then 1 else -1) x.2)

/-- The same after the suppression of the ends of `s`: if the rim edge of colour `c` at `x` leads
to an end of `s`, continue to the next vertex of the rim. -/
def rimS (π : Equiv.Perm (Fin n)) (s : Fin n) (c : Bool) (x : Bool × Fin n) : Bool × Fin n :=
  if IsRoot π s (rimNext π s c x) then
    (x.1, rot n (if phase π s x = c then 2 else -2) x.2)
  else rimNext π s c x

/-! ### The chain

The circuits of the chosen cover of `G - s` are `C_1, …, C_t`, where `C_1` contains the end of
`s` on the first rim and `C_t` the end on the second.  The circuit `C_m` has the colour `false`
exactly when `m` is odd.  A label has level `l` if its spoke lies on `C_l` and `C_{l+1}`. -/

/-- The index of the circuit of colour `c` through a vertex of level `l`. -/
def circ (c : Bool) (l : ℕ) : ℕ := if (l % 2 = 1) = (c = false) then l else l + 1

/-- The chain of the chosen cover, encoded by the levels of the labels. -/
structure IsChain (π : Equiv.Perm (Fin n)) (s : Fin n) (t : ℕ) (lev : Fin n → ℕ) : Prop where
  odd : t % 2 = 1
  three : 3 ≤ t
  range : ∀ j, j ≠ s → 1 ≤ lev j ∧ lev j < t
  nonempty : ∀ l, 1 ≤ l → l < t → ∃ j, j ≠ s ∧ lev j = l
  even : ∀ l, (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = l).card % 2 = 0
  rim : ∀ (c : Bool) (x : Bool × Fin n), ¬ IsRoot π s x → ¬ IsRoot π s (rimNext π s c x) →
    circ c (lev (lab π (rimNext π s c x))) = circ c (lev (lab π x))
  first : lev (rot n 1 s) = 1 ∧ lev (rot n (-1) s) = 1
  last : lev (π.symm (rot n 1 (π s))) = t - 1 ∧ lev (π.symm (rot n (-1) (π s))) = t - 1
  conn : ∀ (c : Bool) (x y : Bool × Fin n), ¬ IsRoot π s x → ¬ IsRoot π s y →
    circ c (lev (lab π x)) = circ c (lev (lab π y)) →
    Relation.ReflTransGen (LayerAdj π s c) x y

/-- The conclusions about marks: an interior level has exactly two labels, and a rim edge
joining two labels of the same level lies on the first or the last circuit of the chain. -/
def Marks (π : Equiv.Perm (Fin n)) (s : Fin n) (t : ℕ) (lev : Fin n → ℕ) : Prop :=
  (∀ l, 1 < l → l + 1 < t → (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = l).card = 2) ∧
    ∀ (c : Bool) (x : Bool × Fin n), ¬ IsRoot π s x → ¬ IsRoot π s (rimNext π s c x) →
      lev (lab π (rimNext π s c x)) = lev (lab π x) →
      circ c (lev (lab π x)) = 1 ∨ circ c (lev (lab π x)) = t

/-! ### Two neighbouring circuits

For a level `i`, the sites of the compression of `C_i ∪ C_{i+1}` are the spokes of level `i`.
A link runs from a vertex of level `i` along a circuit to the next vertex of level `i`. -/

/-- Follow the circuit of colour `c` from the vertex `z`, reached along a rim edge, to the first
vertex of level `i`. -/
inductive Run (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ) (c : Bool) :
    Bool × Fin n → Bool × Fin n → Prop
  | stop {z : Bool × Fin n} : lev (lab π z) = i → Run π s lev i c z z
  | hop {z y : Bool × Fin n} : lev (lab π z) ≠ i →
      Run π s lev i c (rimS π s c (across π z)) y → Run π s lev i c z y

/-- The link of colour `c` at the vertex `x` of level `i` ends at `y`. -/
def Link (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ) (c : Bool)
    (x y : Bool × Fin n) : Prop :=
  Run π s lev i c (rimS π s c x) y

/-- The colour of the link of index `m` at level `i`: links of even index lie on `C_i`, links of
odd index on `C_{i+1}`. -/
def linkColour (i m : ℕ) : Bool := decide (i % 2 = 0) != decide (m % 2 = 1)

/-- The vertices of level `i` in their cyclic order along the light circuit of the compression:
the link of index `m` joins `pos m` to `pos (m + 1)`. -/
structure IsEnum (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ) {k : ℕ}
    (pos : Fin (2 * k) → Bool × Fin n) : Prop where
  inj : Function.Injective pos
  range : ∀ x, (¬ IsRoot π s x ∧ lev (lab π x) = i) ↔ ∃ m, pos m = x
  link : ∀ m, Link π s lev i (linkColour i m.val) (pos m) (pos (finRotate (2 * k) m))

/-- The chords of the diagram are the spokes. -/
def IsDiagram (π : Equiv.Perm (Fin n)) {k : ℕ} (pos : Fin (2 * k) → Bool × Fin n)
    (c : Chords k) : Prop :=
  ∀ a : Fin k, pos (c (a, true)) = across π (pos (c (a, false)))

/-- The link of index `m` is marked: its first rim edge does not lead to a vertex of level
`i`. -/
def LinkMarked (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ) {k : ℕ}
    (pos : Fin (2 * k) → Bool × Fin n) (m : Fin (2 * k)) : Prop :=
  IsRoot π s (rimNext π s (linkColour i m.val) (pos m)) ∨
    lev (lab π (rimNext π s (linkColour i m.val) (pos m))) ≠ i

/-- The position of an old point after the insertion of new points in the links `p` and `q`. -/
def insPos (p q m : ℕ) : ℕ := m + (if p < m then 1 else 0) + (if q < m then 1 else 0)

/-- The diagram `c'` arises from `c` by the insertion of a chord with one end in the link `p`
and the other in the link `q`.  The link `m` lies between the points `m` and `m + 1`. -/
def IsInsertion {k : ℕ} (c : Chords k) (p q : Fin (2 * k)) (c' : Chords (k + 1)) : Prop :=
  (∀ (a : Fin k) (b : Bool), (c' (Fin.castSucc a, b)).val = insPos p.val q.val (c (a, b)).val) ∧
    (c' (Fin.last k, false)).val = p.val + 1 + (if q < p then 1 else 0) ∧
    (c' (Fin.last k, true)).val = q.val + 1 + (if p < q then 1 else 0)

/-- The link `m` lies on the arc from the first end of the chord `a` to its second end. -/
def Sep {k : ℕ} (c : Chords k) (a : Fin k) (m : Fin (2 * k)) : Prop :=
  min (c (a, false)) (c (a, true)) ≤ m ∧ m < max (c (a, false)) (c (a, true))

/-! ### The final configurations -/

/-- The configuration forced by a chain with at least five circuits: on the second rim the
spokes at the positions `s - 2, s + 1, s - 1, s + 2, s - 3` of the first rim are consecutive, in
the direction `ε`. -/
def LongPattern (π : Equiv.Perm (Fin n)) (s : Fin n) (ε : ℤ) : Prop :=
  π (rot n (-1) s) = rot n ε (π (rot n 1 s)) ∧
    π (rot n 2 s) = rot n (2 * ε) (π (rot n 1 s)) ∧
    π (rot n (-3) s) = rot n (3 * ε) (π (rot n 1 s)) ∧
    π (rot n (-2) s) = rot n (-ε) (π (rot n 1 s))

/-- The sign pattern `0, +, -, -, +, +, -, -, +, …` on offsets. -/
def chi (r : ℕ) : ℤ := if r = 0 then 0 else if r % 4 < 2 then 1 else -1

/-! ### Statements -/

/-- Lane `Path`: the components of the layers of a layer cover form a spoke cover. -/
def LayerCoverStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Option (Fin n)) (Hs : List (Finset (PermEdge n))),
    IsLayerCover π s Hs →
    ∃ F : Finset (Finset (PermEdge n)), IsSpokeCover π s F ∧
      (∀ S ∈ F, ∃ H ∈ Hs, S ⊆ H ∧
        ∀ e ∈ S, ∀ e' ∈ H, (permGraph π).EdgeAdjacent e e' → e' ∈ S) ∧
      (∀ H ∈ Hs, ∀ e ∈ H, ∃ S ∈ F, e ∈ S ∧ S ⊆ H)

/-- Lane `Path`: a cover of all spokes twice and all rim edges once has a removable member. -/
def FullCoverStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (F : Finset (Finset (PermEdge n))), 3 ≤ n →
    IsSpokeCover π none F → PermRemovable π

/-- Lane `Path`: without a removable circuit, the circuits of a cover of `G - s` form a path in
their intersection graph, from the circuit at one end of `s` to the circuit at the other. -/
def PathStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) (F : Finset (Finset (PermEdge n))),
    3 ≤ n → ¬ PermRemovable π → IsSpokeCover π (some s) F →
    ∃ (t : ℕ) (idx : Finset (PermEdge n) → ℕ), 2 ≤ t ∧
      (∀ S ∈ F, 1 ≤ idx S ∧ idx S ≤ t) ∧
      (∀ S ∈ F, ∀ T ∈ F, idx S = idx T → S = T) ∧
      (∀ i, 1 ≤ i → i ≤ t → ∃ S ∈ F, idx S = i) ∧
      (∀ S ∈ F, ∀ T ∈ F, (S ≠ T ∧ ∃ j, Sum.inr j ∈ S ∧ Sum.inr j ∈ T) ↔
        (idx S + 1 = idx T ∨ idx T + 1 = idx S)) ∧
      (∀ S ∈ F, Sum.inl (false, s) ∈ S → idx S = 1) ∧
      (∀ S ∈ F, Sum.inl (true, π s) ∈ S → idx S = t)

/-- Lane `Path`: without a removable circuit, a cover of `G - s` pairs the rim edges at the two
ends of every spoke in the same way: always equal phases, or always different phases. -/
def PhaseStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) (F : Finset (Finset (PermEdge n))),
    n % 2 = 1 → 3 ≤ n → ¬ PermRemovable π → IsSpokeCover π (some s) F →
    ∃ d : Bool, ∀ S ∈ F, ∀ (j : Fin n) (x y : Bool × Fin n), Sum.inr j ∈ S →
      Sum.inl x ∈ S → Sum.inl y ∈ S → RimAt x (false, j) → RimAt y (true, π j) →
      (phase π s x != phase π s y) = d

/-- Lane `Tait`: the display with rims of length two has a removable circuit. -/
def TwoStatement : Prop := ∀ π : Equiv.Perm (Fin 2), PermRemovable π

/-- Lane `Tait`: a display without a removable circuit has odd rims of length at least five and
no two labels consecutive on both rims. -/
def TaitStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → ¬ PermRemovable π →
    n % 2 = 1 ∧ 5 ≤ n ∧ NoCommonAdjacency π

/-- Lane `Chain`: the chain of the chosen cover. -/
def ChainStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n), n % 2 = 1 → 5 ≤ n → ¬ PermRemovable π →
    ∃ (t : ℕ) (lev : Fin n → ℕ), IsChain π s t lev

/-- Lane `Ham`: the light edges of the compression of two neighbouring circuits form a Hamilton
circuit. -/
def HamStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) (t : ℕ) (lev : Fin n → ℕ) (i : ℕ),
    n % 2 = 1 → 5 ≤ n → ¬ PermRemovable π → IsChain π s t lev → 1 ≤ i → i < t →
    ∃ (k : ℕ) (pos : Fin (2 * k) → Bool × Fin n), IsEnum π s lev i pos

/-- Lane `Insert`: after the insertion of a chord between opposite marked links there is no
success avoiding the new chord. -/
def InsertStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) (t : ℕ) (lev : Fin n → ℕ) (i k : ℕ)
    (pos : Fin (2 * k) → Bool × Fin n) (c : Chords k) (p q : Fin (2 * k))
    (c' : Chords (k + 1)),
    n % 2 = 1 → 5 ≤ n → ¬ PermRemovable π → IsChain π s t lev → 1 ≤ i → i < t →
    IsEnum π s lev i pos → IsDiagram π pos c → p.val % 2 = 0 → q.val % 2 = 1 →
    LinkMarked π s lev i pos p → LinkMarked π s lev i pos q → IsInsertion c p q c' →
    ¬ (c'.toMarkedPair (Fin.last k)).Success

/-- Lane `Dist`: marks at distance one.  In a valid chord diagram with an even number of chords
in which each arc between the two ends of a chord contains a marked link, and in which the
insertion of a chord between a marked link of even index and a marked link of odd index always
gives a tree: two marks of each parity force two chords; a single mark of one parity forces all
links of the other parity to be marked. -/
def DistStatement : Prop :=
  ∀ (k : ℕ) (c : Chords k) (mark : Fin (2 * k) → Prop) (root : Fin k),
    (c.toMarkedPair root).IsValid → k % 2 = 0 →
    (∀ a : Fin k, ∃ m m' : Fin (2 * k), mark m ∧ mark m' ∧ Sep c a m ∧ ¬ Sep c a m') →
    (∀ (p q : Fin (2 * k)) (c' : Chords (k + 1)), p.val % 2 = 0 → q.val % 2 = 1 → mark p →
      mark q → IsInsertion c p q c' → c'.IsTree) →
    ((∃ p p' : Fin (2 * k), p ≠ p' ∧ p.val % 2 = 0 ∧ p'.val % 2 = 0 ∧ mark p ∧ mark p') →
      (∃ q q' : Fin (2 * k), q ≠ q' ∧ q.val % 2 = 1 ∧ q'.val % 2 = 1 ∧ mark q ∧ mark q') →
      k = 2) ∧
    ((∃ p : Fin (2 * k), p.val % 2 = 0 ∧ mark p ∧
        ∀ p' : Fin (2 * k), p'.val % 2 = 0 → mark p' → p' = p) →
      ∀ q : Fin (2 * k), q.val % 2 = 1 → mark q) ∧
    ((∃ q : Fin (2 * k), q.val % 2 = 1 ∧ mark q ∧
        ∀ q' : Fin (2 * k), q'.val % 2 = 1 → mark q' → q' = q) →
      ∀ p : Fin (2 * k), p.val % 2 = 0 → mark p)

/-- Lane `Marks`: the conclusions about marks for the chain of a display without a removable
circuit. -/
def MarksStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) (t : ℕ) (lev : Fin n → ℕ),
    n % 2 = 1 → 5 ≤ n → ¬ PermRemovable π → IsChain π s t lev → Marks π s t lev

/-- Lane `Long`: the configuration of a long chain has a removable circuit. -/
def PatternStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) (ε : ℤ), 7 ≤ n → (ε = 1 ∨ ε = -1) →
    LongPattern π s ε → PermRemovable π

/-- Lane `Long`: a chain with at least five circuits gives a removable circuit. -/
def LongStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) (t : ℕ) (lev : Fin n → ℕ),
    n % 2 = 1 → 5 ≤ n → IsChain π s t lev → Marks π s t lev → 5 ≤ t → PermRemovable π

/-- Lane `Short`: a chain with three circuits gives the sign identity at `s`. -/
def ShortStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (s : Fin n) (t : ℕ) (lev : Fin n → ℕ),
    n % 2 = 1 → 5 ≤ n → IsChain π s t lev → Marks π s t lev → t = 3 →
    n % 4 = 1 ∧ ∀ j : Fin n, chi (offset (π s) (π j)) = -chi (offset s j)

/-- Lane `Short`: the sign identity at every spoke forces rims of length five. -/
def ArithStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 4 = 1 → 5 ≤ n →
    (∀ s j : Fin n, chi (offset (π s) (π j)) = -chi (offset s j)) → n = 5

end Chain

end RemovableCircuits
end GraphPuzzles
