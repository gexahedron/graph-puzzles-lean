module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Graph Puzzles IV.1 · Unique factorisation of snarks

In either class, splitting along cyclic four-edge cuts ends in a unique multiset of
graphs up to isomorphism, with all factors still in the class. The same holds for
the intersection. The three nonzero colours are the nonzero elements of the Klein
group. Vertex and edge names are natural numbers. The two sides of a cut retain
their dangling edges. Every colouring pairs the boundary colours equally on one
side and unequally on the other. The first side receives a cap, the second a join.
The comparison covers Theorems 1.1 and 1.2 and Corollary 1.3, including multiplicity.
-/

namespace GraphPuzzles
abbrev F₂ := ZMod 2
abbrev Color := F₂ × F₂

/-- A finite labelled multigraph on natural-number labels. -/
structure FinGraph where
  /-- The vertex labels. -/
  Vs : Finset ℕ
  /-- The edge labels. -/
  Es : Finset ℕ
  /-- The two numbered ends of every edge label. -/
  ends : ℕ → Fin 2 → ℕ

namespace FinGraph

open Finset
variable (Γ : FinGraph)

/-- The half-edges of an edge set at a vertex. -/
def halfEdgesIn (F : Finset ℕ) (v : ℕ) : Finset (ℕ × Fin 2) :=
  (F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h ↦ Γ.ends h.1 h.2 = v

/-- The degree of a vertex inside an edge set (half-edge incidences). -/
def degIn (F : Finset ℕ) (v : ℕ) : ℕ := (Γ.halfEdgesIn F v).card

/-- The degree of a vertex. -/
def deg (v : ℕ) : ℕ := Γ.degIn Γ.Es v

/-- Every vertex label has degree three. -/
def IsCubic : Prop := ∀ v ∈ Γ.Vs, Γ.deg v = 3

/-- No dangling edges: every end of every edge is a vertex label. -/
def IsClosed : Prop := ∀ e ∈ Γ.Es, ∀ i, Γ.ends e i ∈ Γ.Vs

/-- The edges with both ends in `X`. -/
def edgesIn (X : Finset ℕ) : Finset ℕ := Γ.Es.filter fun e ↦ ∀ i, Γ.ends e i ∈ X

/-- The boundary of `X`: edges with exactly one end in `X`. -/
def bd (X : Finset ℕ) : Finset ℕ :=
  Γ.Es.filter fun e ↦ ¬ ((Γ.ends e 0 ∈ X) ↔ (Γ.ends e 1 ∈ X))

/-- An even edge set: every vertex has even degree in it. -/
def IsEven (F : Finset ℕ) : Prop := ∀ v ∈ Γ.Vs, Even (Γ.degIn F v)

/-- `X` spans a nonempty even edge set (equivalently, a cycle). -/
def HasCycle (X : Finset ℕ) : Prop := ∃ F ⊆ Γ.edgesIn X, F.Nonempty ∧ Γ.IsEven F

/-- The dangling edges: edges with an end outside the vertex set. -/
def dangling : Finset ℕ := Γ.Es.filter fun e ↦ ∃ i, Γ.ends e i ∉ Γ.Vs

/-- The pole on `X`: vertices `X`, edges inside `X` together with the boundary edges. -/
def pole (X : Finset ℕ) : FinGraph := ⟨X, Γ.edgesIn X ∪ Γ.bd X, Γ.ends⟩

/-- A proper three-edge-colouring: nonzero colours, distinct at every vertex. -/
def IsColouring (c : ℕ → Color) : Prop :=
  (∀ e ∈ Γ.Es, c e ≠ 0) ∧
    ∀ v ∈ Γ.Vs, ∀ h₁ ∈ Γ.halfEdgesIn Γ.Es v, ∀ h₂ ∈ Γ.halfEdgesIn Γ.Es v,
      c h₁.1 = c h₂.1 → h₁ = h₂

/-- Admits a proper three-edge-colouring. -/
def Colourable : Prop := ∃ c, Γ.IsColouring c

/-- Girth at least five: every nonempty even edge set has at least five edges.  This excludes
loops and parallel edges as well. -/
def Girth5 : Prop := ∀ F ⊆ Γ.Es, F.Nonempty → Γ.IsEven F → 5 ≤ F.card

/-- Cyclically four-edge-connected: a cut separating two cyclic sides has at least four edges. -/
def Cyc4Conn : Prop :=
  ∀ X ⊆ Γ.Vs, Γ.HasCycle X → Γ.HasCycle (Γ.Vs \ X) → 4 ≤ (Γ.bd X).card

/-- A cycle-separating four-edge-cut, given by its shore. -/
def CycSep (X : Finset ℕ) : Prop :=
  X ⊆ Γ.Vs ∧ (Γ.bd X).card = 4 ∧ Γ.HasCycle X ∧ Γ.HasCycle (Γ.Vs \ X)

/-- A cubic multipole with four dangling edges, every edge having an end at a vertex. -/
structure IsPole4 : Prop where
  cubic : Γ.IsCubic
  card_dangling : Γ.dangling.card = 4
  has_inner : ∀ e ∈ Γ.Es, ∃ i, Γ.ends e i ∈ Γ.Vs

variable {Γ}

/-- Two edges of `F` sharing an end. -/
def AdjIn (Γ : FinGraph) (F : Finset ℕ) (e f : ℕ) : Prop :=
  e ∈ F ∧ f ∈ F ∧ ∃ i j, Γ.ends e i = Γ.ends f j

/-- An edge set is connected when any two of its edges are joined by a chain of adjacent edges. -/
def IsConnected (Γ : FinGraph) (F : Finset ℕ) : Prop :=
  ∀ e ∈ F, ∀ f ∈ F, Relation.ReflTransGen (Γ.AdjIn F) e f

/-- A Hamilton cycle of the subgraph induced on `S`: a connected edge set inside `S` with degree
two at every vertex of `S`. -/
structure IsHamCycle (Γ : FinGraph) (S : Finset ℕ) (F : Finset ℕ) : Prop where
  subset : F ⊆ Γ.edgesIn S
  deg : ∀ v ∈ S, Γ.degIn F v = 2
  connected : Γ.IsConnected F

/-- Hamiltonian: a Hamilton cycle through all vertices. -/
def IsHamiltonian (Γ : FinGraph) : Prop := ∃ F, Γ.IsHamCycle Γ.Vs F

/-- Hypohamiltonian: not Hamiltonian, but every vertex-deleted subgraph is. -/
def IsHypohamiltonian (Γ : FinGraph) : Prop :=
  ¬ Γ.IsHamiltonian ∧ ∀ u ∈ Γ.Vs, ∃ F, Γ.IsHamCycle (Γ.Vs.erase u) F

/-- A permutation structure: rims `R₁`, `R₂` on the vertex sets `V₁`, `V₂`, each an induced
Hamilton cycle of its side, the remaining edges (spokes) forming a perfect matching.  Rims of
length one or two are excluded (the two-vertex dumbbell-like cases); for a snark the rims are
odd (`IsPermGraph.odd`). -/
structure IsPermGraph (Γ : FinGraph) (V₁ V₂ R₁ R₂ : Finset ℕ) : Prop where
  disj : Disjoint V₁ V₂
  union : V₁ ∪ V₂ = Γ.Vs
  ham₁ : Γ.IsHamCycle V₁ R₁
  ham₂ : Γ.IsHamCycle V₂ R₂
  induced₁ : Γ.edgesIn V₁ = R₁
  induced₂ : Γ.edgesIn V₂ = R₂
  spoke : ∀ v ∈ Γ.Vs, Γ.degIn (Γ.bd V₁) v = 1
  three : 3 ≤ V₁.card

/-- **Permutation snarks**: closed cubic uncolourable permutation graphs. -/
def IsPermutationSnark (Γ : FinGraph) : Prop :=
  Γ.IsClosed ∧ Γ.IsCubic ∧ ¬ Γ.Colourable ∧ ∃ V₁ V₂ R₁ R₂, Γ.IsPermGraph V₁ V₂ R₁ R₂

def IsHypohamiltonianSnark (Γ : FinGraph) : Prop :=
  Γ.IsClosed ∧ Γ.IsCubic ∧ ¬ Γ.Colourable ∧ Γ.IsHypohamiltonian ∧ 6 ≤ Γ.Vs.card
def IsHPSnark (Γ : FinGraph) : Prop := IsHypohamiltonianSnark Γ ∧ IsPermutationSnark Γ
def sw (b : Bool) (i : Fin 2) : Fin 2 := if b then Fin.rev i else i

structure Iso (Γ₁ Γ₂ : FinGraph) where
  fv : ℕ → ℕ
  gv : ℕ → ℕ
  fe : ℕ → ℕ
  ge : ℕ → ℕ
  flip : ℕ → Bool
  fv_mem : ∀ v ∈ Γ₁.Vs, fv v ∈ Γ₂.Vs
  gv_mem : ∀ v ∈ Γ₂.Vs, gv v ∈ Γ₁.Vs
  gv_fv : ∀ v ∈ Γ₁.Vs, gv (fv v) = v
  fv_gv : ∀ v ∈ Γ₂.Vs, fv (gv v) = v
  fe_mem : ∀ e ∈ Γ₁.Es, fe e ∈ Γ₂.Es
  ge_mem : ∀ e ∈ Γ₂.Es, ge e ∈ Γ₁.Es
  ge_fe : ∀ e ∈ Γ₁.Es, ge (fe e) = e
  fe_ge : ∀ e ∈ Γ₂.Es, fe (ge e) = e
  ends_iff : ∀ e ∈ Γ₁.Es, ∀ i, Γ₁.ends e i ∈ Γ₁.Vs ↔ Γ₂.ends (fe e) (sw (flip e) i) ∈ Γ₂.Vs
  map_ends : ∀ e ∈ Γ₁.Es, ∀ i, Γ₁.ends e i ∈ Γ₁.Vs →
    fv (Γ₁.ends e i) = Γ₂.ends (fe e) (sw (flip e) i)

def pairing : Fin 3 → Fin 4 → Fin 4
  | 0 => ![1, 0, 3, 2]
  | 1 => ![2, 3, 0, 1]
  | 2 => ![3, 2, 1, 0]

noncomputable def bdEmb (hP : Γ.IsPole4) : Fin 4 ↪o ℕ :=
  Γ.dangling.orderEmbOfFin hP.card_dangling

/-- The boundary vector of a colouring. -/
noncomputable def tvec (hP : Γ.IsPole4) (c : ℕ → Color) : Fin 4 → Color := fun i ↦ c (bdEmb hP i)

/-- The boundary vectors of the colourings of a pole. -/
def Col (hP : Γ.IsPole4) : Set (Fin 4 → Color) := {t | ∃ c, Γ.IsColouring c ∧ tvec hP c = t}

/-- The pairing `m` is isochromatic: every colouring gives equal colours to paired boundary
edges. -/
def IsoWith (hP : Γ.IsPole4) (m : Fin 3) : Prop := ∀ t ∈ Col hP, ∀ i, t i = t (pairing m i)

/-- The pairing `m` is heterochromatic: every colouring gives distinct colours to paired
boundary edges. -/
def HetWith (hP : Γ.IsPole4) (m : Fin 3) : Prop := ∀ t ∈ Col hP, ∀ i, t i ≠ t (pairing m i)

def freshV (P : FinGraph) : ℕ := P.Vs.sup id + 1
def freshE (P : FinGraph) : ℕ := P.Es.sup id + 1

/-- A cyclic four-cut with a pairing valid on both shores. -/
structure ValidDatum (Γ : FinGraph) (X : Finset ℕ) (m : Fin 3) : Prop where
  cycSep : Γ.CycSep X
  iso : ∃ hP : (Γ.pole X).IsPole4, IsoWith hP m
  het : ∃ hP : (Γ.pole (Γ.Vs \ X)).IsPole4, HetWith hP m
end FinGraph

namespace GP41
open FinGraph

variable {Γ : FinGraph}
theorem exists_unique_inner (hP : Γ.IsPole4) {e : ℕ} (he : e ∈ Γ.dangling) :
    ∃ i, Γ.ends e i ∈ Γ.Vs ∧ Γ.ends e (Fin.rev i) ∉ Γ.Vs := by
  obtain ⟨heE, j, hj⟩ := Finset.mem_filter.mp
    (show e ∈ Γ.Es.filter (fun f ↦ ∃ i, Γ.ends f i ∉ Γ.Vs) from he)
  obtain ⟨i, hi⟩ := hP.has_inner e heE
  refine ⟨i, hi, ?_⟩
  have rev : ∀ i j : Fin 2, j ≠ i → j = Fin.rev i := by decide
  have : j = Fin.rev i := rev i j (by rintro rfl; exact hj hi)
  exact this ▸ hj

noncomputable def innerIdx (hP : Γ.IsPole4) {a : ℕ} (ha : a ∈ Γ.dangling) : Fin 2 :=
  Classical.choose (exists_unique_inner hP ha)

section
variable {P : FinGraph} (hP : P.IsPole4)

noncomputable def innerEnd (d : ℕ) : ℕ :=
  if h : d ∈ P.dangling then P.ends d (innerIdx hP h) else 0

/-- A representative of the pair that does not contain index zero. -/
def other (m : Fin 3) : Fin 4 :=
  if m = ⟨0, Nat.zero_lt_succ _⟩ then ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩
  else ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))⟩

noncomputable def couple₁ (m : Fin 3) : Finset ℕ :=
  {bdEmb hP ⟨0, Nat.zero_lt_succ _⟩, bdEmb hP (pairing m ⟨0, Nat.zero_lt_succ _⟩)}

/-- Cap an isochromatic shore with two adjacent vertices, one for each pair. -/
noncomputable def cap (m : Fin 3) : FinGraph where
  Vs := insert (freshV P) (insert (freshV P + 1) P.Vs)
  Es := insert (freshE P) P.Es
  ends e i :=
    if e = freshE P then (if i = ⟨0, Nat.zero_lt_succ _⟩ then freshV P else freshV P + 1)
    else if e ∈ P.dangling ∧ P.ends e i ∉ P.Vs then
      (if e ∈ couple₁ hP m then freshV P else freshV P + 1)
    else P.ends e i

/-- Replace each pair on a heterochromatic shore by one edge. -/
noncomputable def join (m : Fin 3) : FinGraph where
  Vs := P.Vs
  Es := insert (freshE P) (insert (freshE P + 1) (P.Es \ P.dangling))
  ends e i :=
    if e = freshE P then
      (if i = ⟨0, Nat.zero_lt_succ _⟩ then innerEnd hP (bdEmb hP ⟨0, Nat.zero_lt_succ _⟩) else innerEnd hP (bdEmb hP (pairing m ⟨0, Nat.zero_lt_succ _⟩)))
    else if e = freshE P + 1 then
      (if i = ⟨0, Nat.zero_lt_succ _⟩ then innerEnd hP (bdEmb hP (other m))
        else innerEnd hP (bdEmb hP (pairing m (other m))))
    else P.ends e i

end

open Classical in
/-- The factor of a graph at a shore: the cap of an isochromatic pole, the join of a
heterochromatic one. -/
noncomputable def factorOf (Δ : FinGraph) (Z : Finset ℕ) : FinGraph :=
  if h : ∃ (hP : (Δ.pole Z).IsPole4) (m : Fin 3), IsoWith hP m then
    cap h.choose h.choose_spec.choose
  else if h' : ∃ (hP : (Δ.pole Z).IsPole4) (m : Fin 3), HetWith hP m then
    join h'.choose h'.choose_spec.choose
  else Δ

/-- Split a graph along a valid cut. The two factors are unordered. -/
def Step (Δ C D : FinGraph) : Prop :=
  ∃ Z m, Δ.IsClosed ∧ Δ.IsCubic ∧ Δ.Girth5 ∧ (Δ.pole Z).Colourable ∧
    (Δ.pole (Δ.Vs \ Z)).Colourable ∧ ValidDatum Δ Z m ∧
    ((C = factorOf Δ Z ∧ D = factorOf Δ (Δ.Vs \ Z)) ∨
      (C = factorOf Δ (Δ.Vs \ Z) ∧ D = factorOf Δ Z))

/-- Each leaf admits no split. Each internal node records one admissible split. -/
inductive Factors : FinGraph → Multiset FinGraph → Prop
  | leaf {G} : (¬ ∃ A B, Step G A B) → Factors G {G}
  | split {G A B M N} : Step G A B → Factors A M → Factors B N → Factors G (M + N)

/-- The final factors lie in the same class and admit no further cyclic four-cut.
Any two full decompositions agree up to reordering and isomorphism. -/
def UniqueFactors (P : FinGraph → Prop) (G : FinGraph) : Prop :=
  ∃ M, Factors G M ∧ (∀ H ∈ M, P H ∧ ∀ X, ¬ H.CycSep X) ∧
    ∀ N, Factors G N → Multiset.Rel (fun A B ↦ Nonempty (FinGraph.Iso A B)) M N

theorem hypohamiltonian {G : FinGraph} (h : IsHypohamiltonianSnark G) :
    UniqueFactors IsHypohamiltonianSnark G := by sorry

theorem permutation {G : FinGraph} (h : IsPermutationSnark G) :
    UniqueFactors IsPermutationSnark G := by sorry

theorem both {G : FinGraph} (h : IsHPSnark G) :
    UniqueFactors IsHPSnark G := by sorry
end GP41
end GraphPuzzles
