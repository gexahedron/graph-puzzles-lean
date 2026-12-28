module

public import GraphPuzzles.FrankNonStrong.Defs

@[expose] public section

/-!
# Frank number of non-strong snarks: definitions shared by the statement files

The first part is the text of Section 2 of `ARCHITECT.md`. The second part, "Further shared
definitions", was added when the statements were written: values of a signed assignment at a
vertex, the edges at the ends of an edge, shores, ports, `T_m`, gaps with their matchings, blocks
of a reading, bipartite vertex sets, circuits in a graph on terminals.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Colourings of a shore -/

/-- `c` restricted to the edges meeting `S` is a colouring of `S` with its terminals: the edges at
every vertex of `S` have different colours. Edges with no end in `S` have colour `0`, so that the
colourings of `S` are counted without repetition. -/
def IsShoreColouring (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) : Prop :=
  (∀ v ∈ S, ∀ e f : E, e ≠ f → (∃ i, G.endAt e i = v) → (∃ j, G.endAt f j = v) → c e ≠ c f) ∧
    ∀ e, ¬ Meets G S e → c e = 0

/-- The edges `e` and `f` are in one `ab`-path or `ab`-circuit of the colouring `c` of `S`. -/
def SameKempe (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3) (e f : E) :
    Prop :=
  Relation.ReflTransGen (fun e f ↦ (c e = a ∨ c e = b) ∧ (c f = a ∨ c f = b) ∧
    ∃ v ∈ S, (∃ i, G.endAt e i = v) ∧ ∃ j, G.endAt f j = v) e f

/-- Exchange `a` and `b` on the path or circuit of `e`. -/
noncomputable def switchAt (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3)
    (e : E) : E → Fin 3 := by
  classical
  exact fun f ↦ if SameKempe G S c a b e f ∧ Meets G S f then Equiv.swap a b (c f)
    else c f

/-- `U` directs every `ab`-path and every `ab`-circuit of the colouring `c` of `S`: it is a sign on
the edges of colours `a`, `b` meeting `S`, zero elsewhere, with divergence zero on `S`. -/
def Directs (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3) (U : E → ℤ) :
    Prop :=
  IsSigns (Finset.univ.filter fun e ↦ Meets G S e ∧ (c e = a ∨ c e = b)) U ∧
    ∀ v ∈ S, divergence G U v = 0

/-! ### Alternating paths -/

/-- `p 0, p 1, …` runs through all elements of `X` once, and `D` and `T` alternate on it, beginning
with `D`. For `x = p i` with `i < X.card` the number `i` is the distance of `x` from `p 0`. -/
def IsAltPath {α : Type*} [DecidableEq α] (X : Finset α) (D T : α → α) (p : ℕ → α) : Prop :=
  (Finset.range X.card).image p = X ∧
    (∀ i, 2 * i + 1 < X.card → D (p (2 * i)) = p (2 * i + 1)) ∧
    ∀ i, 2 * i + 2 < X.card → T (p (2 * i + 1)) = p (2 * i + 2)

/-- `x` is met at even distance. -/
def EvenOn {α : Type*} (p : ℕ → α) (n : ℕ) (x : α) : Prop := ∃ i, 2 * i < n ∧ p (2 * i) = x

/-! ### Central pairs and rims -/

/-- `Φ` is a 2-factor of `G - w`, `R` is the vertex set of its only odd circuit, and `R` contains
the neighbours of `w`. The one-vertex component `{w}` of `Φ` is not a circuit. -/
structure IsCentralPair (G : LoopMultigraph V E) (w : V) (Φ : Finset E) (R : Finset V) : Prop where
  zero : G.degreeIn Φ w = 0
  two : ∀ v, v ≠ w → G.degreeIn Φ v = 2
  odd : oddComponents G Φ = {{w}, R}
  notMem : w ∉ R
  anchors : ∀ e a, G.Joins e w a → a ∈ R

/-- `C` is the edge set of a circuit that contains every vertex except `w`. -/
structure IsRim (G : LoopMultigraph V E) (w : V) (C : Finset E) : Prop where
  zero : G.degreeIn C w = 0
  two : ∀ v, v ≠ w → G.degreeIn C v = 2
  conn : comps G C = {{w}, Finset.univ.erase w}

/-- A reading of the circuit of `Φ` with vertex set `R`: the vertices in cyclic order, repeated with
period `R.card`. The mark is `r 0`, the rank of `r i` is `i` for `i < R.card`. -/
structure IsReading (G : LoopMultigraph V E) (Φ : Finset E) (R : Finset V) (r : ℕ → V) : Prop where
  image : (Finset.range R.card).image r = R
  period : ∀ i, r (i + R.card) = r i
  step : ∀ i, ∃ e ∈ Φ, G.Joins e (r i) (r (i + 1))

/-- `a` is an anchor: a neighbour of the omitted vertex `w`. -/
def IsAnchor (G : LoopMultigraph V E) (w a : V) : Prop := ∃ e, G.Joins e w a

/-- `b` is the mate of `a`: they are joined by a chord of the rim `C` omitting `w`. -/
def IsMate (G : LoopMultigraph V E) (w : V) (C : Finset E) (a b : V) : Prop :=
  a ≠ w ∧ b ≠ w ∧ ∃ e, e ∉ C ∧ G.Joins e a b

/-- The partner of the rank `i` in `T_m` for the mark of rank `0`: `1 ↔ 2`, `3 ↔ 4`, …. -/
def rankPartner (i : ℕ) : ℕ := if i = 0 then 0 else if i % 2 = 1 then i + 1 else i - 1

/-- The vertex `r i` of a rim has odd type: its mate is at odd distance in the reading direction. -/
def OddType (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) (i : ℕ) : Prop :=
  ∃ l, 2 * l + 1 < Fintype.card V - 1 ∧ IsMate G w C (r i) (r (i + (2 * l + 1)))

def EvenType (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) (i : ℕ) : Prop :=
  ∃ l, 0 < l ∧ 2 * l < Fintype.card V - 1 ∧ IsMate G w C (r i) (r (i + 2 * l))

/-! ### Holed matchings -/

/-- The partner of `x` in `T_j^I`, where `I` begins with an odd number and `j` is odd. -/
def ivPartner (j x : ℕ) : ℕ :=
  if x = j then x else if x < j then (if x % 2 = 1 then x + 1 else x - 1)
  else (if x % 2 = 0 then x + 1 else x - 1)

/-- A holed matching on `1, …, 2k+1`, as an involution whose only fixed point is the hole. -/
def IsHoled (k : ℕ) (μ : ℕ → ℕ) (h : ℕ) : Prop :=
  (∀ x ∈ Finset.Icc 1 (2 * k + 1), μ x ∈ Finset.Icc 1 (2 * k + 1) ∧ μ (μ x) = x) ∧
    ∀ x ∈ Finset.Icc 1 (2 * k + 1), μ x = x ↔ x = h

/-- The path test. -/
def PassesPathTest (k : ℕ) (μ : ℕ → ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 (2 * k + 1), j % 2 = 1 → ∃ p : ℕ → ℕ, p 0 = j ∧
    IsAltPath (Finset.Icc 1 (2 * k + 1)) μ (ivPartner j) p ∧ μ (p (2 * k)) = p (2 * k) ∧
    (1 < j → EvenOn p (2 * k + 1) (j - 1)) ∧ (j < 2 * k + 1 → EvenOn p (2 * k + 1) (j + 1))

/-! ### Counterexamples -/

/-- A counterexample to Theorem 5.1, as defined in Section 5. -/
structure IsCounterexample (G : LoopMultigraph V E) : Prop where
  snark : IsSnark G
  five : NoCyclicCutBelow G 5
  notPetersen : ¬ Nonempty (EndpointIso G petersen)
  near : HasNearHamiltonCircuit G
  noPair : ¬ HasPair G

/-! ## Further shared definitions

### Values at a vertex -/

/-- The value of `U` on the edge `e` measured at its end `v`: positive if `e` is directed out of
`v`. It is zero if `e` has no end at `v`. In a graph without loops `divergence G U v` is the sum of
these values. -/
def valueAt (G : LoopMultigraph V E) (U : E → ℤ) (e : E) (v : V) : ℤ :=
  if G.endAt e 0 = v then U e else if G.endAt e 1 = v then -U e else 0

/-- `e` has an end at `v`. -/
def AtVertex (G : LoopMultigraph V E) (e : E) (v : V) : Prop := ∃ i, G.endAt e i = v

/-- `b` is a neighbour of `a`. The body is that of `IsAnchor`. -/
abbrev IsNbr (G : LoopMultigraph V E) (a b : V) : Prop := IsAnchor G a b

/-- The vertices of `{v} ∪ N(v)`. -/
noncomputable def closedNbhd (G : LoopMultigraph V E) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦ x = v ∨ IsNbr G v x

/-- `e = uv`, the other two edges at `u` are `eP = up` and `eQ = uq`, and the other two edges at `v`
are `eR = vr` and `eS = vs`. The names of `p, q` and of `r, s` can be exchanged. -/
structure EdgeNbhd (G : LoopMultigraph V E) (e : E) (u v p q r s : V) (eP eQ eR eS : E) :
    Prop where
  mid : G.Joins e u v
  up : G.Joins eP u p
  uq : G.Joins eQ u q
  vr : G.Joins eR v r
  vs : G.Joins eS v s
  neP : eP ≠ e
  neQ : eQ ≠ e
  neR : eR ≠ e
  neS : eS ≠ e
  nePQ : eP ≠ eQ
  neRS : eR ≠ eS

/-! ### Shores and ports -/

/-- `A` is a shore of a cyclic edge cut of size `k`. -/
def IsShore (G : LoopMultigraph V E) (A : Finset V) (k : ℕ) : Prop :=
  IsCyclicCut G A ∧ cutCard G A = k

/-- The ports of `A` as vertices: the ends in `A` of the edges of the cut. -/
def portEnds (G : LoopMultigraph V E) (A : Finset V) : Finset V := (ports G A).image (innerEnd G A)

/-- Different edges of the cut have different ends in `A`. -/
def DistinctPorts (G : LoopMultigraph V E) (A : Finset V) : Prop :=
  ∀ e ∈ ports G A, ∀ f ∈ ports G A, e ≠ f → innerEnd G A e ≠ innerEnd G A f

/-- The cut of `C` splits `A`: both shores meet `A`. -/
def Splits (C A : Finset V) : Prop := (A ∩ C).Nonempty ∧ (A \ C).Nonempty

/-- `e(X, Y)`: the number of edges joining the disjoint sets `X` and `Y`. -/
def between (G : LoopMultigraph V E) (X Y : Finset V) : ℕ :=
  (Finset.univ.filter fun e ↦ (G.endAt e 0 ∈ X ∧ G.endAt e 1 ∈ Y) ∨
    (G.endAt e 0 ∈ Y ∧ G.endAt e 1 ∈ X)).card

/-- The graph induced by `X` is bipartite. -/
def IsBipOn (G : LoopMultigraph V E) (X : Finset V) : Prop :=
  ∃ χ : V → Bool, ∀ e, Inside G X e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)

/-- The sets `A` and `B` of the subsection "Excluding cyclic five-edge cuts": disjoint shores of
cyclic 5-edge cuts, each inclusion-minimal among the shores of cyclic 5-edge cuts. -/
structure IsMinimalPair (G : LoopMultigraph V E) (A B : Finset V) : Prop where
  shoreA : IsShore G A 5
  shoreB : IsShore G B 5
  minA : ∀ X ⊆ A, IsShore G X 5 → X = A
  minB : ∀ X ⊆ B, IsShore G X 5 → X = B
  disj : Disjoint A B

/-- `X` is a shore of a large cut: a cyclic 6-edge cut without a shore of six vertices. -/
def IsLarge (G : LoopMultigraph V E) (X : Finset V) : Prop :=
  IsShore G X 6 ∧ X.card ≠ 6 ∧ Xᶜ.card ≠ 6

/-! ### The matching `T_m` -/

/-- The edges of `Φ` in `T_m`, where `m = r 0` for the reading `r` of the circuit on `R`: they join
the ranks `1` and `2`, `3` and `4`, …. -/
noncomputable def markMatching (G : LoopMultigraph V E) (Φ : Finset E) (R : Finset V) (r : ℕ → V) :
    Finset E := by
  classical
  exact Φ.filter fun e ↦ ∃ i, 2 * i + 2 < R.card ∧
    G.Joins e (r (2 * i + 1)) (r (2 * i + 2))

/-- `T` is the map of the matching `T_m`, where `m = r 0`, on the `n` vertices of the circuit; the
mark is its only fixed point. -/
def IsMarkMap (n : ℕ) (r : ℕ → V) (T : V → V) : Prop := ∀ j < n, T (r j) = r (rankPartner j)

/-- The edges outside `Φ` that are not at `w`: the set `M_0`; for a rim, the chords. -/
def chordSet (G : LoopMultigraph V E) (w : V) (Φ : Finset E) : Finset E :=
  Finset.univ.filter fun e ↦ e ∉ Φ ∧ G.endAt e 0 ≠ w ∧ G.endAt e 1 ≠ w

/-- `D_J` from `D_0`: the ends `α`, `β` of the gap are joined by the virtual edge. -/
def gapMap (D : V → V) (α β : V) : V → V := fun x ↦ if x = α then β else if x = β then α else D x

/-! ### Gaps -/

/-- `ρ` reads the circuit on `R` from an anchor `ρ 0`, the next anchor is `ρ b`, and `γ` is the
third anchor. The gap `J` consists of the vertices `ρ 0, …, ρ b`. -/
structure IsGap (G : LoopMultigraph V E) (w : V) (Φ : Finset E) (R : Finset V) (ρ : ℕ → V) (b : ℕ)
    (γ : V) : Prop where
  reading : IsReading G Φ R ρ
  pos : 0 < b
  lt : b < R.card
  first : IsAnchor G w (ρ 0)
  last : IsAnchor G w (ρ b)
  inner : ∀ i, 0 < i → i < b → ¬ IsAnchor G w (ρ i)
  third : IsAnchor G w γ
  neFirst : γ ≠ ρ 0
  neLast : γ ≠ ρ b

/-- `D` is the map of `D_0` for a rim: the mate of a vertex, and an anchor is fixed. -/
def IsMateMap (G : LoopMultigraph V E) (w : V) (C : Finset E) (D : V → V) : Prop :=
  ∀ x, x ≠ w → (IsAnchor G w x → D x = x) ∧ (¬ IsAnchor G w x → IsMate G w C x (D x))

/-- The anchors have the ranks `0`, `β`, `γ` in the reading `r`. -/
def AnchorRanks (G : LoopMultigraph V E) (w : V) (n : ℕ) (r : ℕ → V) (β γ : ℕ) : Prop :=
  0 < β ∧ β < γ ∧ γ < n ∧ ∀ i < n, IsAnchor G w (r i) ↔ i = 0 ∨ i = β ∨ i = γ

/-- The vertices of `A` are consecutive on the circuit, and `r` numbers them `1, …, A.card`. -/
def IsBlock (r : ℕ → V) (A : Finset V) : Prop := (Finset.Icc 1 A.card).image r = A

/-! ### Graphs on terminals -/

/-- The value at `i` occurs at no other element of `T`. -/
def OnceOn {ι κ : Type*} (T : Finset ι) (col : ι → κ) (i : ι) : Prop :=
  ∀ t ∈ T, t ≠ i → col t ≠ col i

/-- The finite simple graph with adjacency `rel` contains a circuit: there is a nonempty set in
which every element is joined to two others. -/
def HasCore {ι : Type*} (rel : ι → ι → Prop) : Prop :=
  ∃ X : Finset ι, X.Nonempty ∧ ∀ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ rel a b ∧ rel a c

end FrankNonStrong
end GraphPuzzles
