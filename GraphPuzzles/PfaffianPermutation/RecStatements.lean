module

public import GraphPuzzles.PfaffianPermutation.WinStatements
public import GraphPuzzles.PfaffianPermutation.WinSpecRecords

@[expose] public section

/-!
# Proposition 6.1: the minimal copy, records that occur, and the chain of statements

Sections 6 and 9 of *Graph Puzzles IV.8*. The specification is `WinSpecLength.lean` and
`WinSpecRecords.lean`; occurrence of configurations and windows is defined in
`WinStatements.lean`. The statements lead from `WinSpec.records = true` to `ReductionStatement`;
the proofs are assembled in `RecMain.lean`.
The first part has the statements about arrangements, the second part (from "No arrangement" on)
has those that concern the specification only.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Rec

open RemovableCircuits BergeFulkersonPermutation WinSpec
open Win (Anchored rowB rowList Occurs WinOccurs MatesOn Describes point bits)

variable {n : ℕ}

/-! ### Lengths of gaps and the minimal copy -/

/-- The length of the gap `g = (row, index)` of the copy `f` of `H_{9b}`: the forward distance
between its two anchors. The gap is unoccupied if and only if its length is `1`. -/
def gapLen (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (g : ℕ × ℕ) : ℕ :=
  if g.1 = 0 then off (f (Fin.ofNat 9 g.2)) (f (Fin.ofNat 9 (g.2 + 1)))
  else off (rowB π f rowB9b (Fin.ofNat 9 g.2)) (rowB π f rowB9b (Fin.ofNat 9 (g.2 + 1)))

/-- The vector (6.2) of the lengths of the gaps `A2, A6, A4, A9, B2, B7, B4, B9`. -/
def gapVec (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) : List ℕ := lexGaps.map (gapLen π f)

/-- No copy of `H_{9b}` in a variant of the arrangement has a lexicographically smaller vector of
lengths. The order is the lexicographic order of lists; all vectors have eight entries. -/
def Minimal (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) : Prop :=
  ∀ (π' σ : Equiv.Perm (Fin n)) (g : Fin 9 → Fin n), IsVariant π π' σ → Anchored π' g rowB9b →
    ¬ gapVec π' g < gapVec π f

/-- If some variant contains a copy of `H_{9b}`, some variant contains a minimal copy. -/
def MinimalStatement : Prop :=
  ∀ (n : ℕ) (π π₀ σ₀ : Equiv.Perm (Fin n)) (f₀ : Fin 9 → Fin n), IsVariant π π₀ σ₀ →
    Anchored π₀ f₀ rowB9b →
    ∃ (π' σ : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n), IsVariant π π' σ ∧ Anchored π' f rowB9b ∧
      Minimal π' f

/-- A variant carries supports to supports. -/
def VariantSupportStatement : Prop :=
  ∀ (n : ℕ) (π π' σ : Equiv.Perm (Fin n)), n % 2 = 1 → IsVariant π π' σ →
    ∀ S : Finset (Fin n), IsSupport π S → IsSupport π' (S.image σ)

/-! ### Copies named by the specification -/

/-- The arrangement after exchanging the rows if `swap` and then reversing both if `rev`. -/
def varPerm (π : Equiv.Perm (Fin n)) (swap rev : Bool) : Equiv.Perm (Fin n) :=
  if rev then Fin.revPerm * (if swap then π⁻¹ else π) * Fin.revPerm
  else if swap then π⁻¹ else π

/-- The label of `varPerm π swap rev` that is the label `x` of `π`. -/
def varName (π : Equiv.Perm (Fin n)) (swap rev : Bool) : Equiv.Perm (Fin n) :=
  if rev then (if swap then Fin.revPerm * π else Fin.revPerm) else if swap then π else 1

/-- The map that a naming `N` of points describes: the name `j` belongs to the point `names[j]`,
which is the label `s names[j]` of `π`; the value is the label of the variant. -/
def copyMap {m : ℕ} (π : Equiv.Perm (Fin n)) (s : ℕ → Fin n) (N : Naming) (j : Fin (m + 1)) :
    Fin n := varName π N.swap N.rev (s (N.names.getD j.val 0))

/-- The first (`second = false`) or second row of the set of points `S` after the exchange and the
reversal: the lists `X` and `Y` of `supportRejects`. -/
def orientedRow (R : Rows) (S : ℕ) (swap rev second : Bool) : List ℕ :=
  orient rev (if (swap != second) then pointsIn S R.B else pointsIn S R.A)

/-- If the test `isCopy` succeeds for a set of points, the naming gives labels that read as `q` in
the variant and are the labels of the set. -/
def NamingStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n) (s : ℕ → Fin n) (K : ℕ) (R : Rows),
    Describes a s K R.A → Describes b (fun p ↦ π (s p)) K R.B →
    ∀ (q : Fin (m + 1) → Fin (m + 1)) (S : ℕ) (swap rev : Bool) (k : ℕ) (names : List ℕ),
      names = rotate k (orientedRow R S swap rev false) →
      isCopy (rowList q) names (orientedRow R S swap rev true) = true →
      names.length = m + 1 ∧ names.Nodup ∧ (∀ p ∈ names, p < K) ∧
        Reads (varPerm π swap rev) (copyMap (m := m) π s ⟨swap, rev, names⟩) q ∧
        Finset.univ.image (copyMap (m := m) π s ⟨swap, rev, names⟩) =
          ((bits K S).image s).image (varName π swap rev)

/-! ### Elementary intervals -/

/-- The slot of the label `x` on the row `r`. -/
def slotOn (π : Equiv.Perm (Fin n)) (r : ℕ) (x : Fin n) : Fin n := if r = 0 then x else π x

/-- The length of the elementary interval with the number `u = 2 * i + r`: the forward distance
on the row `r` from the point with the index `i` to the next one, cyclically. The point `p` is
the label `s p`. -/
def ivLen (π : Equiv.Perm (Fin n)) (s : ℕ → Fin n) (P : Points) (u : ℕ) : ℕ :=
  off (slotOn π (u % 2) (s ((P.on (u % 2)).getD (u / 2) 0)))
    (slotOn π (u % 2) (s ((P.on (u % 2)).getD ((u / 2 + 1) % (P.on (u % 2)).length) 0)))

/-- Elementary intervals have positive length, and the length of a gap of a named copy is the sum
of the lengths of its elementary intervals. (Whether the names read as `H_{9b}` is irrelevant.) -/
def IntervalStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n) (s : ℕ → Fin n) (K : ℕ) (R : Rows),
    Describes a s K R.A → Describes b (fun p ↦ π (s p)) K R.B → 2 ≤ K →
    (∀ u, u / 2 < (R.points.on (u % 2)).length → 0 < ivLen π s R.points u) ∧
      ∀ N : Naming, N.names.length = 9 → N.names.Nodup → (∀ p ∈ N.names, p < K) →
        ∀ r < 2, ∀ j < 9, gapLen (varPerm π N.swap N.rev) (copyMap (m := 8) π s N) (r, j) =
          ((gapIntervals R.points N (r, j)).map (ivLen π s R.points)).sum

/-- The intervals inside dominoes, and those of the unoccupied gaps, have length one. -/
def UnitsStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n), Anchored π f rowB9b →
    ∀ (y : ℕ → Fin n) (c : Conf), Occurs π f rowB9b y c →
    (∀ r < 2, ∀ i < c.types.length, ∀ j < c.types.length, MatesOn π f rowB9b r (y i) (y j) →
      ivLen π (point f y) (rowsOf H9b c).points (dominoUnit (rowsOf H9b c).points r i j) = 1) ∧
    ∀ r < 2, ∀ j < 9, gapLen π f (r, j) = 1 → ∀ u ∈ emptyUnits (rowsOf H9b c).points [(r, j)],
      ivLen π (point f y) (rowsOf H9b c).points u = 1

/-! ### Records that occur -/

/-- The record `c` is read from the triple `y 0, y 1, y 2`: `y 0` is the mate of the centre `y 1`
on `A`, and `y 2` is its mate on `B`. -/
structure TripleOccurs (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (y : ℕ → Fin n)
    (c : Conf) : Prop where
  conf : Occurs π f rowB9b y c
  len : c.types.length = 3
  mateA : MatesA f (y 0) (y 1)
  mateB : MatesB π f rowB9b (y 1) (y 2)

/-- The set `D`, as a set of numbers: `a` is the number of a record that occurs. -/
def InD (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (idx : Conf → ℕ) (a : ℕ) : Prop :=
  ∃ y c, TripleOccurs π f y c ∧ idx c = a

/-- The record centred at an inner label of a window that occurs is read from the triple of this
label. -/
def RecordAtStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (y : ℕ → Fin n) (w : WinSpec.Win)
    (c : ℕ), WinOccurs π f rowB9b y w → 1 ≤ c → c + 1 < w.len →
    ∃ y' : ℕ → Fin n, y' 1 = y c ∧ TripleOccurs π f y' (recordAt w c)

/-- The record centred at a label is unique. -/
def RecordUniqueStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n), Anchored π f rowB9b →
    ∀ (y y' : ℕ → Fin n) (c c' : Conf), TripleOccurs π f y c → TripleOccurs π f y' c' →
      y 1 = y' 1 → c = c'

/-- If two triples share a label, their centres are at most two steps apart on one outside
circuit. -/
def ShareStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n), Anchored π f rowB9b →
    ∀ (y y' : ℕ → Fin n) (c c' : Conf), TripleOccurs π f y c → TripleOccurs π f y' c' →
      ∀ i < 3, ∀ j < 3, y i = y' j →
      y 1 = y' 1 ∨ ∃ r : Bool, ∀ z : ℕ → Fin n, IsTraversal π f rowB9b r z → z 0 = y 1 →
        z 1 = y' 1 ∨ z 2 = y' 1

/-- The labels of two triples, one after the other. -/
def join (y y' : ℕ → Fin n) (i : ℕ) : Fin n := if i < 3 then y i else y' (i - 3)

/-- Six distinct labels that form two triples are read as one of the configurations that (P2)
considers. -/
def PairStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n), Anchored π f rowB9b →
    ∀ (y y' : ℕ → Fin n) (a b : Conf), TripleOccurs π f y a → TripleOccurs π f y' b →
      (∀ i < 3, ∀ j < 3, y i ≠ y' j) →
      ∃ u ∈ pairOrders a b 0, ∃ v ∈ pairOrders a b 1,
        Occurs π f rowB9b (join y y') ⟨pairTypes a b, u, v⟩

/-- An occupied gap contains the slot of an outside label. -/
def OccupiedStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n), Anchored π f rowB9b → ∀ j : Fin 9,
    (OccA f j → ∃ x, x ∉ Set.range f ∧ InGapA f j x) ∧
      (OccB π f j → ∃ x, x ∉ Set.range f ∧ InGapB π f rowB9b j x)

/-! ### Lemma 9.1: the data of the states along a circuit -/

/-- What the operation needs of the data `I 0, I 1, …` of the successive states of a circuit.
`all`: every type of a state is the type of the middle label of some state, and its code is
below `576`. `order`: for each of the four pairs (row, direction) the states have ranks such
that every type that stands before the middle label of a state belongs to the middle label of a
state of smaller rank. -/
structure Ranked (I : ℕ → Info) : Prop where
  all : ∀ i, ∀ t ∈ (I i).all, t < 576 ∧ ∃ j, (I j).mid = t
  order : ∀ k < 4, ∃ rank : ℕ → ℕ, ∀ i, ∀ t ∈ (I i).before.getD k [],
    ∃ j, rank j < rank i ∧ (I j).mid = t

/-- The states formed by five successive labels of a circuit have such data: the rank is the
position of the middle label on the row, in the direction considered. -/
def RankedStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n), Anchored π f rowB9b →
    ∀ (z : ℕ → Fin n) (p : ℕ) (v : ℕ → WinSpec.Win) (idx : Conf → ℕ), 1 ≤ p →
      (∀ i, z (i + p) = z i) →
      (∀ i, WinOccurs π f rowB9b (fun j ↦ z (i + j)) (v i) ∧ (v i).len = 5) →
      Ranked fun i ↦ infoOf idx (v i)

/-! ### No arrangement: lists and lengths -/

/-- The three rules of the comparison of lengths. Let every elementary interval have a positive
length `ℓ u`, equal to one for the known units. If `lexSmaller` holds, the vector of the lengths
of the proposed copy is smaller than that of the chosen one. -/
def LexStatement : Prop :=
  ∀ (P : Points) (units : List ℕ) (N : Naming) (gs : List (ℕ × ℕ)) (ℓ : ℕ → ℕ),
    (∀ g ∈ gs, g.1 < 2) → (∀ u, u / 2 < (P.on (u % 2)).length → 0 < ℓ u) →
    (∀ u ∈ units, ℓ u = 1) → lexSmaller P units N gs = true →
    (gs.map fun g ↦ ((gapIntervals P N g).map ℓ).sum) <
      gs.map fun g ↦ ((gapIntervals P chosen g).map ℓ).sum

/-- A list is a merge of the sublist of the members with a property and the sublist of the
others. -/
def MergesStatement : Prop :=
  ∀ (l : List ℕ) (p : ℕ → Bool), l ∈ merges (l.filter p) (l.filter fun x ↦ !p x)

/-! ### No arrangement: states and the operation -/

/-- Successive windows of the list `W`, each overlapping the next one, closing up after `p`
steps, are windows between cyclic states. -/
def CyclicStatement : Prop :=
  ∀ (G : Graph) (W : List WinSpec.Win) (p : ℕ) (w : ℕ → WinSpec.Win), G.ok W = true → 1 ≤ p →
    (∀ i, w i ∈ W) → (∀ i, w (i + p) = w i) → (∀ i, (w i).back = (w (i + 1)).front) →
    ∀ i, w i ∈ cyclicWindows G W ∧ (w i).front ∈ cyclicStates G

/-- A closed walk `s` with `p` steps in the graph of the system `Y`, with ranked data. -/
structure Loop (Y : System) (p : ℕ) (s : ℕ → ℕ) : Prop where
  pos : 1 ≤ p
  periodic : ∀ i, s (i + p) = s i
  lt_states : ∀ i, s i < Y.graph.states.size
  lt_infos : ∀ i, s i < Y.infos.size
  arc : ∀ i, s (i + 1) ∈ Y.graph.succ.getD (s i) []
  ranked : Ranked fun i ↦ Y.info (s i)

/-- **Lemma 9.1.** The states of such a walk survive the operation. -/
def OperateStatement : Prop :=
  ∀ (Y : System) (p : ℕ) (s : ℕ → ℕ), Loop Y p s → ∀ (fuel : ℕ) (S : Array Bool),
    (∀ i, S.getD (s i) false = true) → ∀ i, (operate Y fuel S).getD (s i) false = true

/-! ### No arrangement: the rounds -/

/-- One replacement (9.1) keeps `D × D ⊆ P`. The walks `s x`, for `x` in an index set `ι`, are
those of the outside circuits, and `D` is the set of the numbers of the records centred at the
middle labels of their states. The hypothesis on `excluded` says that the cases (ii) and (iii)
do not apply to any list of classes such that each walk lies in one of them. -/
def RoundStatement : Prop :=
  ∀ (Y : System) (R : ℕ) (P : Rel) (ι : Type) (p : ι → ℕ) (s : ι → ℕ → ℕ) (D : ℕ → Prop),
    (∀ x, Loop Y (p x) (s x)) → (∀ a, D a → a < R) →
    (∀ a, D a ↔ ∃ x i, (Y.info (s x i)).centre = a) →
    (∀ cl : List (List ℕ), (∀ x, ∃ cls ∈ cl, ∀ i, s x i ∈ cls) →
      excluded (cl.map Y.gapsOf) = false) →
    (∀ a b, D a → D b → P.holds a b = true) →
    ∀ a b, D a → D b → (round Y R P).holds a b = true

/-- The initial relation contains the diagonal and the compatible pairs. -/
def InitialStatement : Prop :=
  ∀ (recs : Array Conf) (near : Rel) (a b : ℕ), a < recs.size → b < recs.size →
    (a = b ∨ compatible (recs.getD a default) (recs.getD b default) = true ∧
      compatible (recs.getD b default) (recs.getD a default) = true) →
    (symmetrize recs.size (lowerRel recs near)).holds a b = true

/-- The set `gapsOf` contains the gaps of all labels of the states of the class. -/
def GapsOfStatement : Prop :=
  ∀ (Y : System) (idx : Conf → ℕ) (cls : List ℕ) (i : ℕ) (w : WinSpec.Win) (t : ℕ × ℕ), i ∈ cls →
    Y.info i = infoOf idx w → t ∈ w.conf.types →
    (Y.gapsOf cls).testBit (t.1 / 2) = true ∧ (Y.gapsOf cls).testBit (9 + t.2 / 2) = true

/-- The three statements `I/J` of Proposition 6.1. -/
def threeStatements : List (List ℕ × List ℕ) :=
  [([1, 2, 8, 9], [2, 3, 4, 8, 9]), ([1, 3, 4, 5, 6], [6, 7, 8, 9]), ([7, 8, 9], [2, 5, 6])]

/-- The meaning of the cases (ii) and (iii). -/
def ExcludedStatement : Prop :=
  ∀ gs : List ℕ, excluded gs = true →
    (∃ c : Colouring, c.proper H9b = true ∧ ∀ g ∈ gs, c.misses 9 g = true) ∨
      ∃ IJ ∈ threeStatements, ∀ g ∈ gs, ∀ j : Fin 9,
        (g.testBit j.val = true → j ∈ gapNums IJ.1) ∧
          (g.testBit (9 + j.val) = true → j ∈ gapNums IJ.2)

end Rec
end PfaffianPermutation
end GraphPuzzles
