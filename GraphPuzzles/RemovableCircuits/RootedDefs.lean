module

public import GraphPuzzles.Core.Tactics
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# Rooted reduction: definitions

A *marked pair* is a cubic multigraph with a perfect matching of heavy edges (the *sites*; the two
ends of a site are its *slots*) whose light edges are split into the links of two alternating
Hamilton circuits `P` and `Q`, together with a distinguished site, the *root*.

* `MarkedPair S`: slots are `S × Bool`, the heavy edge of `s` joins `(s, false)` and `(s, true)`,
  `p x` is the other end of the `P`-link at the slot `x`, likewise `q`.
* `MarkedPair.Success`: an alternating circuit that avoids the root and whose light edges can be
  deleted leaving a connected bridgeless graph.
* `MarkedPair.Reduction`, `MarkedPair.Reducible`: inner digon reductions.
* `Geo N`: the normal form of a marked pair with `N` sites besides the root, as a permutation with
  signs; `Geo.toMarkedPair`.
* `GeoConstraints`, `Config1`, `Config2`, `Config3`: the interface of the geometric part.
-/

namespace GraphPuzzles
namespace RemovableCircuits

/-- The other slot of the same site. -/
def flipSlot {S : Type} (x : S × Bool) : S × Bool := (x.1, !x.2)

/-- A marked pair on the set `S` of sites. -/
structure MarkedPair (S : Type) where
  /-- the other end of the `P`-link at a slot -/
  p : S × Bool → S × Bool
  /-- the other end of the `Q`-link at a slot -/
  q : S × Bool → S × Bool
  /-- the root -/
  root : S

namespace MarkedPair

variable {S : Type} (M : MarkedPair S)

/-- The links are genuine edges without loops, and the heavy edges together with the links of `P`,
respectively of `Q`, form one circuit through all slots. -/
structure IsValid : Prop where
  p_invol : ∀ x, M.p (M.p x) = x
  q_invol : ∀ x, M.q (M.q x) = x
  p_ne : ∀ x, M.p x ≠ x
  q_ne : ∀ x, M.q x ≠ x
  hamP : ∀ x y, Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = M.p a) x y
  hamQ : ∀ x y, Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = M.q a) x y

/-- A set of light links, described by the slots it meets. -/
structure Links where
  inP : S × Bool → Bool
  inQ : S × Bool → Bool
  symP : ∀ x, inP (M.p x) = inP x
  symQ : ∀ x, inQ (M.q x) = inQ x

variable {M}

/-- The slot is an end of a link of the set. -/
def Links.used (D : M.Links) (x : S × Bool) : Bool := D.inP x || D.inQ x

/-- The links of `D` together with the heavy edges at their ends form one alternating circuit. -/
structure Links.IsAltCircuit (D : M.Links) : Prop where
  nonempty : ∃ x, D.used x = true
  one : ∀ x, ¬ (D.inP x = true ∧ D.inQ x = true)
  closed : ∀ x, D.used x = true → D.used (flipSlot x) = true
  connected : ∀ x y, D.used x = true → D.used y = true →
    Relation.ReflTransGen
      (fun a b ↦ b = flipSlot a ∨ (D.inP a = true ∧ b = M.p a) ∨ (D.inQ a = true ∧ b = M.q a)) x y

/-- A colouring is constant along every heavy edge except possibly that of `s₀`. -/
def RespHeavy (c : S × Bool → Bool) (s₀ : Option S) : Prop :=
  ∀ s : S, some s ≠ s₀ → c (s, true) = c (s, false)

/-- A colouring is constant along every link of `P` outside `D`, except possibly the link at
`x₀`. -/
def Links.RespP (D : M.Links) (c : S × Bool → Bool) (x₀ : Option (S × Bool)) : Prop :=
  ∀ x, some x ≠ x₀ → some (M.p x) ≠ x₀ → D.inP x = false → c (M.p x) = c x

/-- The same for `Q`. -/
def Links.RespQ (D : M.Links) (c : S × Bool → Bool) (x₀ : Option (S × Bool)) : Prop :=
  ∀ x, some x ≠ x₀ → some (M.q x) ≠ x₀ → D.inQ x = false → c (M.q x) = c x

/-- After deleting the links of `D` the graph is connected and bridgeless: a two-colouring of the
slots that is constant along all remaining edges but at most one is constant. -/
structure Links.Residual2EC (D : M.Links) : Prop where
  conn : ∀ c, RespHeavy c none → D.RespP c none → D.RespQ c none → ∀ x y, c x = c y
  heavy : ∀ s₀ c, RespHeavy c (some s₀) → D.RespP c none → D.RespQ c none → ∀ x y, c x = c y
  linkP : ∀ x₀ c, RespHeavy c none → D.RespP c (some x₀) → D.RespQ c none → ∀ x y, c x = c y
  linkQ : ∀ x₀ c, RespHeavy c none → D.RespP c none → D.RespQ c (some x₀) → ∀ x y, c x = c y

variable (M)

/-- A success: an alternating circuit avoiding the root whose light edges can be deleted leaving
a connected bridgeless graph. -/
def Success : Prop :=
  ∃ D : M.Links, D.IsAltCircuit ∧ (∀ b, D.used (M.root, b) = false) ∧ D.Residual2EC

/-- Exchange the roles of `P` and `Q`. -/
def swap : MarkedPair S := ⟨M.q, M.p, M.root⟩

/-- The slot map of the reduction that merges `j` into `i`: all slots of `i` go to the first slot
of the merged site and all slots of `j` to its second slot. -/
def slotMap {S' : Type} [DecidableEq S] (f : S → S') (i j : S) (x : S × Bool) : S' × Bool :=
  if x.1 = i then (f i, false) else if x.1 = j then (f i, true) else (f x.1, x.2)

/-- An inner digon reduction from `M` to `M'`.  The sites `i ≠ j` are joined by the `P`-link at
`(i, a)` and by the `Q`-link at `(i, c)`; the digon is inner; `f` identifies `i` with `j`;
every other link of `M` is a link of `M'` between the images of its ends. -/
structure Reduction {S' : Type} [DecidableEq S] (M : MarkedPair S) (M' : MarkedPair S') where
  i : S
  j : S
  a : Bool
  c : Bool
  f : S → S'
  hij : i ≠ j
  hp : (M.p (i, a)).1 = j
  hq : (M.q (i, c)).1 = j
  inner : a = c ∨ M.p (i, a) = M.q (i, c)
  f_surj : Function.Surjective f
  f_ij : f i = f j
  f_inj : ∀ s t, f s = f t → s = t ∨ (s = i ∧ t = j) ∨ (s = j ∧ t = i)
  map_p : ∀ x, x ≠ (i, a) → x ≠ M.p (i, a) → M'.p (slotMap f i j x) = slotMap f i j (M.p x)
  map_q : ∀ x, x ≠ (i, c) → x ≠ M.q (i, c) → M'.q (slotMap f i j x) = slotMap f i j (M.q x)
  root : M'.root = f M.root

end MarkedPair

open MarkedPair in
/-- Successive inner digon reductions lead to a single site. -/
inductive Reducible : ∀ {S : Type} [Fintype S] [DecidableEq S], MarkedPair S → Prop
  | single {S : Type} [Fintype S] [DecidableEq S] (M : MarkedPair S) :
      Fintype.card S = 1 → Reducible M
  | step {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
      (M : MarkedPair S) (M' : MarkedPair S') :
      Nonempty (Reduction M M') → M'.IsValid → Reducible M' → Reducible M

/-- **Theorem (rooted reduction).** A marked pair without a success is reducible. -/
def RootedStatement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : MarkedPair S),
    M.IsValid → ¬ M.Success → Reducible M

/-- An isomorphism of marked pairs: a bijection of slots commuting with the heavy edges, the
links of `P`, the links of `Q`, and sending root to root. -/
structure MarkedPair.Iso {S S' : Type} (M : MarkedPair S) (M' : MarkedPair S') where
  slot : S × Bool ≃ S' × Bool
  map_flip : ∀ x, slot (flipSlot x) = flipSlot (slot x)
  map_p : ∀ x, slot (M.p x) = M'.p (slot x)
  map_q : ∀ x, slot (M.q x) = M'.q (slot x)
  map_root : (slot (M.root, false)).1 = M'.root

/-! ## The normal form -/

/-- A marked pair with `N` sites besides the root, in normal form.  The sites other than the root
are named by their positions along `P`; `ht x` is the position along `Q` of the site `x`; `sg x`
is `true` when `P` and `Q` traverse the site `x` in opposite directions, and `sgRoot` is the same
bit at the root. -/
structure Geo (N : ℕ) where
  ht : Equiv.Perm (Fin N)
  sg : Fin N → Bool
  sgRoot : Bool

namespace Geo

variable {N : ℕ} (g : Geo N)

/-- The site at a position along `Q`, the root being at position `0`. -/
def qsite : Fin (N + 1) → Fin (N + 1) := Fin.cases 0 (fun h ↦ (g.ht.symm h).succ)

/-- The position of a site along `Q`. -/
def qpos : Fin (N + 1) → Fin (N + 1) := Fin.cases 0 (fun x ↦ (g.ht x).succ)

/-- The sign of a site, the root being the site `0`. -/
def sign : Fin (N + 1) → Bool := Fin.cases g.sgRoot g.sg

/-- The marked pair of a normal form.  The site `0` is the root and the site `x + 1` is the point
`x`.  `P` enters every site at its slot `false` and leaves at its slot `true`; `Q` enters the
site `k` at the slot `sign k`. -/
def toMarkedPair : MarkedPair (Fin (N + 1)) where
  p x := if x.2 = true then (x.1 + 1, false) else (x.1 - 1, true)
  q x :=
    if x.2 = !g.sign x.1 then
      (g.qsite (g.qpos x.1 + 1), g.sign (g.qsite (g.qpos x.1 + 1)))
    else
      (g.qsite (g.qpos x.1 - 1), !g.sign (g.qsite (g.qpos x.1 - 1)))
  root := 0

/-- Exchange the two orders. -/
def transpose : Geo N := ⟨g.ht.symm, fun h ↦ g.sg (g.ht.symm h), g.sgRoot⟩

/-- Read the second order backwards. -/
def revQ : Geo N := ⟨g.ht.trans Fin.revPerm, fun x ↦ !g.sg x, !g.sgRoot⟩

/-- The normal forms obtained from `g` by exchanging the orders and reversing the second one. -/
inductive Sym (g : Geo N) : Geo N → Prop
  | refl : Sym g g
  | transpose {g' : Geo N} : Sym g g' → Sym g g'.transpose
  | revQ {g' : Geo N} : Sym g g' → Sym g g'.revQ

/-- Two points are inverted: their two orders disagree. -/
def Inv (x y : Fin N) : Prop := (x < y ∧ g.ht y < g.ht x) ∨ (y < x ∧ g.ht x < g.ht y)

/-- The points of an open quadrant at `w`. -/
def Quad (w : Fin N) (right up : Bool) (z : Fin N) : Prop :=
  (if right then w < z else z < w) ∧ (if up then g.ht w < g.ht z else g.ht z < g.ht w)

/-- The points strictly between `v` and `w` in both orders. -/
def Rect (v w z : Fin N) : Prop :=
  ((v < z ∧ z < w) ∨ (w < z ∧ z < v)) ∧
    ((g.ht v < g.ht z ∧ g.ht z < g.ht w) ∨ (g.ht w < g.ht z ∧ g.ht z < g.ht v))

/-- `g'` is the normal form on the points of `R`, read in the indicated directions, with both
orders started at one slot of a new root. -/
def IsRestriction {n : ℕ} (R : Fin N → Prop) (revP revQ : Bool) (g' : Geo n) : Prop :=
  g'.sgRoot = false ∧ ∃ φ : Fin n → Fin N, Function.Injective φ ∧ (∀ z, R z ↔ ∃ k, φ k = z) ∧
    (∀ k l, k < l ↔ if revP then φ l < φ k else φ k < φ l) ∧
    (∀ k l, g'.ht k < g'.ht l ↔
      if revQ then g.ht (φ l) < g.ht (φ k) else g.ht (φ k) < g.ht (φ l)) ∧
    ∀ k, g'.sg k = xor (g.sg (φ k)) (xor revP revQ)

/-- A graph on a set of points is connected. -/
def ConnOn (R : Fin N → Prop) (adj : Fin N → Fin N → Prop) : Prop :=
  ∀ c : Fin N → Bool, (∀ x y, R x → R y → adj x y → c x = c y) → ∀ x y, R x → R y → c x = c y

/-- Four points induce a path in the inversion graph. -/
def InducedPath (p₁ p₂ p₃ p₄ : Fin N) : Prop :=
  g.Inv p₁ p₂ ∧ g.Inv p₂ p₃ ∧ g.Inv p₃ p₄ ∧ ¬ g.Inv p₁ p₃ ∧ ¬ g.Inv p₁ p₄ ∧ ¬ g.Inv p₂ p₄

/-- The constraints satisfied by a minimum counterexample to the rooted reduction theorem. -/
structure Constraints : Prop where
  /-- no two points are consecutive in both orders -/
  noDigon : ∀ x y : Fin N, x.1 + 1 = y.1 →
    (g.ht x).1 + 1 ≠ (g.ht y).1 ∧ (g.ht y).1 + 1 ≠ (g.ht x).1
  /-- no point is extreme in both orders -/
  noCorner : ∀ x : Fin N, (x.1 = 0 ∨ x.1 + 1 = N) → (g.ht x).1 ≠ 0 ∧ (g.ht x).1 + 1 ≠ N
  /-- (a) there is no proper common interval of size at least two -/
  simple : ∀ a b c d : ℕ, a + 2 ≤ b → b ≤ N →
    (∀ x : Fin N, (a ≤ x.1 ∧ x.1 < b) ↔ (c ≤ (g.ht x).1 ∧ (g.ht x).1 < d)) → a = 0 ∧ b = N
  /-- (b) no induced four-vertex path among the neighbours of a point -/
  nbr : ∀ v p₁ p₂ p₃ p₄, g.Inv v p₁ → g.Inv v p₂ → g.Inv v p₃ → g.Inv v p₄ →
    ¬ g.InducedPath p₁ p₂ p₃ p₄
  /-- (b) no induced four-vertex path among the other points -/
  nonnbr : ∀ v p₁ p₂ p₃ p₄, p₁ ≠ v → p₂ ≠ v → p₃ ≠ v → p₄ ≠ v →
    ¬ g.Inv v p₁ → ¬ g.Inv v p₂ → ¬ g.Inv v p₃ → ¬ g.Inv v p₄ → ¬ g.InducedPath p₁ p₂ p₃ p₄
  /-- (c) in a quadrant of two noninverted directions with connected inversion graph some point
  of sign one is inverted with all the others -/
  quadPos : ∀ (w : Fin N) (b : Bool) (x y : Fin N), g.Quad w b b x → g.Quad w b b y → x ≠ y →
    ConnOn (g.Quad w b b) g.Inv →
    ∃ u, g.Quad w b b u ∧ g.sg u = true ∧ ∀ z, g.Quad w b b z → z ≠ u → g.Inv u z
  /-- (c) in a quadrant of two inverted directions with connected complement some point of sign
  zero is inverted with none of the others -/
  quadNeg : ∀ (w : Fin N) (b : Bool) (x y : Fin N), g.Quad w b (!b) x → g.Quad w b (!b) y →
    x ≠ y → ConnOn (g.Quad w b (!b)) (fun s t ↦ s ≠ t ∧ ¬ g.Inv s t) →
    ∃ u, g.Quad w b (!b) u ∧ g.sg u = false ∧ ∀ z, g.Quad w b (!b) z → z ≠ u → ¬ g.Inv u z

/-- First configuration: the first and last points of `P` are consecutive in `Q`, both have sign
one, and so has the root. -/
def Config1 : Prop :=
  g.sgRoot = true ∧ ∃ l r : Fin N, l.1 = 0 ∧ r.1 + 1 = N ∧ (g.ht l).1 + 1 = (g.ht r).1 ∧
    g.sg l = true ∧ g.sg r = true

/-- Second configuration: the root has sign zero and two points `i`, `j` of sign zero span an
empty rectangle, with no point left of `i` above it and no point right of `j` below it. -/
def Config2 : Prop :=
  g.sgRoot = false ∧ ∃ i j : Fin N, i < j ∧ g.ht j < g.ht i ∧ g.sg i = false ∧ g.sg j = false ∧
    (∀ z, ¬ g.Rect i j z) ∧ (∀ z, z < i → g.ht z < g.ht i) ∧ (∀ z, j < z → g.ht j < g.ht z)

/-- Third configuration: `P` begins with `l, b` and ends with `a, r`, while `Q` begins with
`a, l` and ends with `r, b`; the signs of `l, r` are zero and those of `a, b` are one. -/
def Config3 : Prop :=
  ∃ l b a r : Fin N, l.1 = 0 ∧ b.1 = 1 ∧ a.1 + 2 = N ∧ r.1 + 1 = N ∧
    (g.ht a).1 = 0 ∧ (g.ht l).1 = 1 ∧ (g.ht r).1 + 2 = N ∧ (g.ht b).1 + 1 = N ∧ 4 ≤ N ∧
    g.sg l = false ∧ g.sg r = false ∧ g.sg a = true ∧ g.sg b = true

/-- Two points of `R` are consecutive within `R` in both orders. -/
def AdjOn (R : Fin N → Prop) (x y : Fin N) : Prop :=
  ∀ z, R z → ¬ (x < z ∧ z < y) ∧ ¬ (y < z ∧ z < x) ∧
    ¬ (g.ht x < g.ht z ∧ g.ht z < g.ht y) ∧ ¬ (g.ht y < g.ht z ∧ g.ht z < g.ht x)

/-- The points `x`, `y` are consecutive in both orders and their digon is inner. -/
def InnerDigon (x y : Fin N) : Prop :=
  x.1 + 1 = y.1 ∧
    (((g.ht x).1 + 1 = (g.ht y).1 ∧ (g.sg x = false ∨ g.sg y = false)) ∨
      ((g.ht y).1 + 1 = (g.ht x).1 ∧ (g.sg x = true ∨ g.sg y = true)))

/-- The consequences of an admissible tree that the proof uses. -/
structure TreeFacts : Prop where
  /-- every set of at least two points has two points consecutive within it in both orders -/
  twin : ∀ R : Fin N → Prop, (∃ x y, R x ∧ R y ∧ x ≠ y) →
    ∃ x y, R x ∧ R y ∧ x ≠ y ∧ g.AdjOn R x y
  /-- (i) the inversion graph has no induced four-vertex path -/
  p4free : ∀ p₁ p₂ p₃ p₄, ¬ g.InducedPath p₁ p₂ p₃ p₄
  /-- (ii) without inner digons the orders agree and all signs are one -/
  agree : 2 ≤ N → (∀ x y, ¬ g.InnerDigon x y) → (∀ x, g.ht x = x) ∧ ∀ x, g.sg x = true
  /-- (iii) a connected inversion graph has a vertex of sign one adjacent to all others -/
  universal : 2 ≤ N → ConnOn (fun _ ↦ True) g.Inv → ∃ u, g.sg u = true ∧ ∀ z, z ≠ u → g.Inv u z

end Geo

/-! ## Chord diagrams -/

/-- A chord diagram with `k` chords on a circuit with `2 * k` points: the chord `j` has its ends
at the positions `c (j, false)` and `c (j, true)`. -/
abbrev Chords (k : ℕ) := Fin k × Bool ≃ Fin (2 * k)

namespace Chords

variable {k : ℕ}

/-- The other end of the light edge of even index at a point of the circuit. -/
def stepEven (y : Fin (2 * k)) : Fin (2 * k) :=
  if y.1 % 2 = 0 then finRotate (2 * k) y else (finRotate (2 * k)).symm y

/-- The other end of the light edge of odd index at a point of the circuit. -/
def stepOdd (y : Fin (2 * k)) : Fin (2 * k) :=
  if y.1 % 2 = 0 then (finRotate (2 * k)).symm y else finRotate (2 * k) y

/-- The cubic multigraph of a chord diagram, with the light edges of even index as the links of
`P` and those of odd index as the links of `Q`. -/
def toMarkedPair (c : Chords k) (root : Fin k) : MarkedPair (Fin k) :=
  ⟨fun x ↦ c.symm (stepEven (c x)), fun x ↦ c.symm (stepOdd (c x)), root⟩

/-- Two chords cross: exactly one end of `j` lies strictly between the ends of `i`. -/
def Cross (c : Chords k) (i j : Fin k) : Prop :=
  (min (c (i, false)) (c (i, true)) < c (j, false) ∧
      c (j, false) < max (c (i, false)) (c (i, true))) ↔
    ¬ (min (c (i, false)) (c (i, true)) < c (j, true) ∧
      c (j, true) < max (c (i, false)) (c (i, true)))

instance (c : Chords k) : DecidableRel c.Cross := fun _ _ ↦ by
  unfold Cross; infer_instance

/-- The intersection graph of the chords is a tree: it is connected and has `k - 1` edges. -/
def IsTree (c : Chords k) : Prop :=
  (∀ col : Fin k → Bool, (∀ i j, c.Cross i j → col i = col j) → ∀ i j, col i = col j) ∧
    (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ c.Cross p.1 p.2).card + 1 = k

end Chords

open MarkedPair in
/-- Successive contractions of triangles lead to a single site.  Each step is an inner digon
reduction whose two links share a slot at exactly one of the two sites, so that the links and
the heavy edge of the other site form a triangle. -/
inductive TriangleReducible : ∀ {S : Type} [Fintype S] [DecidableEq S], MarkedPair S → Prop
  | single {S : Type} [Fintype S] [DecidableEq S] (M : MarkedPair S) :
      Fintype.card S = 1 → TriangleReducible M
  | step {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
      (M : MarkedPair S) (M' : MarkedPair S') (r : Reduction M M') :
      ¬ (r.a = r.c ∧ M.p (r.i, r.a) = M.q (r.i, r.c)) → TriangleReducible M' →
      TriangleReducible M

/-! ## Statements proved by the lanes of the rooted part

Each lane proves the statements assigned to it and may assume, as explicit hypotheses, the
statements assigned to other lanes. -/

open MarkedPair

/-- Lane `Lift`: an inner digon reduction of a valid pair gives a valid pair with one site fewer,
and a success after the reduction lifts to a success before it. -/
def ReductionStatement : Prop :=
  ∀ (S S' : Type) [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    (M : MarkedPair S) (M' : MarkedPair S'), M.IsValid → Nonempty (Reduction M M') →
    M'.IsValid ∧ Fintype.card S' + 1 = Fintype.card S ∧ (M'.Success → M.Success)

/-- Lane `Lift`: every inner digon of a valid pair can be reduced. -/
def ReductionExistsStatement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : MarkedPair S) (n : ℕ), M.IsValid →
    Fintype.card S = n + 1 → ∀ (i j : S) (a c : Bool), i ≠ j → (M.p (i, a)).1 = j →
    (M.q (i, c)).1 = j → (a = c ∨ M.p (i, a) = M.q (i, c)) →
    ∃ M' : MarkedPair (Fin n), Nonempty (Reduction M M')

/-- Lane `Normal`: the marked pair of a normal form is valid. -/
def ToMarkedPairValidStatement : Prop := ∀ (N : ℕ) (g : Geo N), g.toMarkedPair.IsValid

/-- Lane `Normal`: every valid marked pair has a normal form read from a common starting slot. -/
def NormalFormStatement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : MarkedPair S) (N : ℕ), M.IsValid →
    Fintype.card S = N + 1 →
    ∃ g : Geo N, g.sgRoot = false ∧ Nonempty (MarkedPair.Iso M g.toMarkedPair)

/-- Lane `Normal`: validity, successes and reducibility are invariant under isomorphism. -/
def IsoTransferStatement : Prop :=
  ∀ (S S' : Type) [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    (M : MarkedPair S) (M' : MarkedPair S'), Nonempty (MarkedPair.Iso M M') →
    (M.IsValid → M'.IsValid) ∧ (M.Success → M'.Success) ∧ (Reducible M → Reducible M')

/-- Lane `Normal`: the same for the exchange of `P` and `Q`. -/
def SwapStatement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : MarkedPair S),
    (M.IsValid → M.swap.IsValid) ∧ (M.Success → M.swap.Success) ∧
      (Reducible M → Reducible M.swap)

/-- Lane `Normal`: the two symmetries of normal forms. -/
def SymStatement : Prop :=
  ∀ (N : ℕ) (g : Geo N), g.revQ.toMarkedPair = g.toMarkedPair ∧
    Nonempty (MarkedPair.Iso g.transpose.toMarkedPair g.toMarkedPair.swap)

/-- Lane `Normal`: each of the three configurations has a success. -/
def ConfigStatement : Prop :=
  ∀ (N : ℕ) (g : Geo N), (g.Config1 ∨ g.Config2 ∨ g.Config3) → g.toMarkedPair.Success

/-- Lane `Tree`: a reducible pair read from a common starting slot has an admissible tree; here
in the form of the consequences that are used. -/
def TreeStatement : Prop :=
  ∀ (N : ℕ) (g : Geo N), g.sgRoot = false → Reducible g.toMarkedPair → g.TreeFacts

/-- Lane `Compress`: a success of the compression at the root and a point `w`, retaining an open
quadrant at `w`, lifts. -/
def CompressQuadStatement : Prop :=
  ∀ (N n : ℕ) (g : Geo N) (g' : Geo n) (w : Fin N) (right up : Bool),
    g.IsRestriction (g.Quad w right up) right up g' → g'.toMarkedPair.Success →
    g.toMarkedPair.Success

/-- Lane `Compress`: a success of the compression at two points `v`, `w`, retaining the open
rectangle between them, lifts. -/
def CompressRectStatement : Prop :=
  ∀ (N n : ℕ) (g : Geo N) (g' : Geo n) (v w : Fin N), v ≠ w →
    g.IsRestriction (g.Rect v w) (decide (w < v)) (decide (g.ht w < g.ht v)) g' →
    g'.toMarkedPair.Success → g.toMarkedPair.Success

/-- The rooted reduction theorem for all marked pairs with at most `N` sites. -/
def RootedBelow (N : ℕ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : MarkedPair S), Fintype.card S ≤ N →
    M.IsValid → ¬ M.Success → Reducible M

/-- Lane `Minimal`: a minimum counterexample in normal form satisfies the constraints. -/
def MinimalStatement : Prop :=
  ∀ (N : ℕ) (g : Geo N), 0 < N → RootedBelow N → ¬ g.toMarkedPair.Success →
    ¬ Reducible g.toMarkedPair → g.Constraints

/-- Lane `Geometry`: the constraints, in all orientations, force one of the three
configurations in some orientation. -/
def GeometryStatement : Prop :=
  ∀ (N : ℕ) (g : Geo N), 0 < N → (∀ g', g.Sym g' → g'.Constraints) →
    ∃ g', g.Sym g' ∧ (g'.Config1 ∨ g'.Config2 ∨ g'.Config3)

/-- Lane `Chord`: the case of a Hamilton circuit of light edges. -/
def ChordStatement : Prop :=
  ∀ (k : ℕ) (c : Chords k) (root : Fin k), ¬ (c.toMarkedPair root).Success →
    c.IsTree ∧ TriangleReducible (c.toMarkedPair root)

end RemovableCircuits
end GraphPuzzles
