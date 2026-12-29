module

public import GraphPuzzles.SignedFlowSix.Defs
public import GraphPuzzles.RemovableCircuits.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Signed permutation snarks: definitions

The definitions of *Graph Puzzles V.8*.

* `IsFlowIn`, `HasF5Flow`: flows of a signed graph with contributions in a commutative ring.
* `model π neg`: the model signed display (the graph `permGraph π` with a signature).
* `Strip`: two rows of labels with ratios; `Strip.IsCS` current systems; `Strip.Extends`,
  `Strip.Closed`.
* Blocks, restriction, contraction of a block, the symmetries of strips.
* The matching graph `H(T,t)` (`Strip.MAdj`, `Strip.HasPM`) and obstructions.
* Segment problems.
* The display read from a strip: cyclic adjacency, common intervals, breaks, colourability.

**Ranks are counted from `0` in Lean and from `1` in the paper.** The label of `α`-rank `j`
(Lean) has the increment `x (j + 1) - x j`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

open LoopMultigraph SignedFlowSix RemovableCircuits

/-! ## Flows with contributions in a commutative ring -/

section Flows

variable {R : Type} [CommRing R]

/-- The sign of an edge as an element of a commutative ring. -/
def sgnIn (R : Type) [CommRing R] (S : SG) (e : S.E) : R := if S.neg e then -1 else 1

/-- The sum of the contributions at the vertex `v`. -/
def sumAtIn (S : SG) (φ : S.E → Fin 2 → R) (v : S.V) : R :=
  ∑ h ∈ (Finset.univ : Finset (S.E × Fin 2)).filter (fun h ↦ S.graph.endAt h.1 h.2 = v),
    φ h.1 h.2

/-- An `R`-flow: contributions `φ e i` of the edge `e` at its end number `i` with
`φ e 1 = -σ(e) φ e 0` (F1) and zero sum at every vertex (F2). -/
structure IsFlowIn (S : SG) (φ : S.E → Fin 2 → R) : Prop where
  ends : ∀ e, φ e 1 = -(sgnIn R S e) * φ e 0
  vertex : ∀ v, sumAtIn S φ v = 0

/-- A nowhere-zero `𝔽₅`-flow exists. -/
def HasF5Flow (S : SG) : Prop :=
  ∃ φ : S.E → Fin 2 → ZMod 5, IsFlowIn S φ ∧ ∀ e, φ e 0 ≠ 0

/-- An integer flow with all contributions between `1` and `k - 1` in absolute value exists. -/
def HasIntFlow (S : SG) (k : ℤ) : Prop :=
  ∃ ψ : S.E → Fin 2 → ℤ, IsFlowIn S ψ ∧ ∀ e, 1 ≤ |ψ e 0| ∧ |ψ e 0| ≤ k - 1

end Flows

/-- No loops. -/
def Loopless (S : SG) : Prop := ∀ e, S.graph.endAt e 0 ≠ S.graph.endAt e 1

/-- The edge set `C` contains an odd number of negative edges. For a circuit this says that the
circuit is negative. -/
def NegSet (S : SG) (C : Finset S.E) : Prop := Odd (C.filter fun e ↦ S.neg e = true).card

/-- `S` has no proper `3`-edge-colouring. -/
def Uncolourable (S : SG) : Prop := ¬ ∃ col, S.IsProperEdgeColouring col

/-- Cyclically `5`-edge-connected: at least five edges leave every vertex set `X` such that
both `X` and its complement span a circuit. -/
def IsCyc5 (S : SG) : Prop :=
  ∀ X : Finset S.V,
    (∃ C : S.graph.OrdinaryCircuit, ∀ e ∈ C.edges, ∀ i, S.graph.endAt e i ∈ X) →
    (∃ C : S.graph.OrdinaryCircuit, ∀ e ∈ C.edges, ∀ i, S.graph.endAt e i ∉ X) →
    5 ≤ (cutEdges S.graph X).card

/-- The signed graph `P^σ`: the Petersen graph whose negative edges are the five edges
`0, …, 4` of the outer circuit. -/
def pSigma : SG where
  V := Fin 10
  E := Fin 15
  graph := petersen
  neg := fun e ↦ decide (e.val < 5)

/-- `S` is the Petersen graph with a signature switching equivalent to that of `P^σ`. -/
def IsPSigma (S : SG) : Prop := SwitchIso S pSigma

/-! ## The model signed display -/

/-- The model display `permGraph π` with a signature. The rim `C_A` consists of the vertices
`(false, i)` and the rim `C_B` of the vertices `(true, i)`; the rim edge `inl (b, i)` joins the
positions `i` and `i + 1` of the rim `b`, and the spoke `inr i` joins `(false, i)` to
`(true, π i)`. -/
def model {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool) : SG where
  V := Bool × Fin n
  E := (Bool × Fin n) ⊕ Fin n
  graph := permGraph π
  neg := neg

/-- The rim `b` of the model is negative: it has an odd number of negative edges. -/
def RimNeg {n : ℕ} (neg : (Bool × Fin n) ⊕ Fin n → Bool) (b : Bool) : Prop :=
  Odd ((Finset.univ : Finset (Fin n)).filter fun i ↦ neg (.inl (b, i)) = true).card

/-- Cut form for the standard cut: every rim edge other than the two closing edges
`inl (b, n - 1)` is positive. -/
def InCutForm {n : ℕ} (neg : (Bool × Fin n) ⊕ Fin n → Bool) : Prop :=
  ∀ (b : Bool) (i : Fin n), i.val + 1 < n → neg (.inl (b, i)) = false

/-- The sign of the closing edge of the rim `b`. -/
def closingSign {n : ℕ} (neg : (Bool × Fin n) ⊕ Fin n → Bool) (b : Bool) : ℤˣ :=
  if ∃ i : Fin n, i.val + 1 = n ∧ neg (.inl (b, i)) = true then -1 else 1

/-! ## Strips and current systems -/

/-- The image of a sign in `𝔽₅`. -/
def sg (u : ℤˣ) : ZMod 5 := ((u : ℤ) : ZMod 5)

/-- A strip `(α, β, ρ)`: two linear orders (rows) of the same labels, and a ratio `ρ i = ±1`
for every label. (`ρ` is a total function; only its values on the labels matter.) -/
structure Strip (ι : Type) [DecidableEq ι] where
  α : List ι
  β : List ι
  ρ : ι → ℤˣ
  nodup : α.Nodup
  perm : α.Perm β

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- The length `m`. -/
def len : ℕ := T.α.length

/-- The `α`-rank, counted from `0`. -/
def rkA (i : ι) : ℕ := T.α.idxOf i

/-- The `β`-rank, counted from `0`. -/
def rkB (i : ι) : ℕ := T.β.idxOf i

/-- The set of labels. -/
def labels : Finset ι := T.α.toFinset

/-- A current system: non-zero currents `x 0, …, x m` and `y 0, …, y m` such that every label
has a non-zero increment in the first row and `ρ i` times this increment in the second. -/
structure IsCS (x y : ℕ → ZMod 5) : Prop where
  x_ne : ∀ j, j ≤ T.len → x j ≠ 0
  y_ne : ∀ k, k ≤ T.len → y k ≠ 0
  ratio : ∀ i ∈ T.α,
    y (T.rkB i + 1) - y (T.rkB i) = sg (T.ρ i) * (x (T.rkA i + 1) - x (T.rkA i))
  step : ∀ i ∈ T.α, x (T.rkA i + 1) ≠ x (T.rkA i)

/-- The quadruple `(a, a'; b, b')` extends over `T`. -/
def Extends (a a' b b' : ZMod 5) : Prop :=
  ∃ x y, T.IsCS x y ∧ x 0 = a ∧ x T.len = a' ∧ y 0 = b ∧ y T.len = b'

/-- A current system with `x₀ = ε_A xₙ` and `y₀ = ε_B yₙ` exists. A strip of length `n` with
the signs `ε_A`, `ε_B` stands for a signed display in cut form: `ρ i = -σ(s_i)`, and `ε_A`,
`ε_B` are the signs of the closing edges, which are the signs of the rims. -/
def Closed (εA εB : ℤˣ) : Prop :=
  ∃ x y, T.IsCS x y ∧ x 0 = sg εA * x T.len ∧ y 0 = sg εB * y T.len

/-- All labels have the same ratio. -/
def IsConstant : Prop := ∃ τ : ℤˣ, ∀ i ∈ T.α, T.ρ i = τ

/-- The labels of ratio `τ`. -/
def ratioClass (τ : ℤˣ) : Finset ι := T.labels.filter fun i ↦ T.ρ i = τ

/-! ### Blocks -/

/-- The labels at the `α`-ranks `p, …, p + ℓ - 1`. -/
def segA (p ℓ : ℕ) : List ι := (T.α.drop p).take ℓ

/-- The labels at the `β`-ranks `q, …, q + ℓ - 1`. -/
def segB (q ℓ : ℕ) : List ι := (T.β.drop q).take ℓ

/-- `J` is a block occupying the `α`-ranks `p, …, p + |J| - 1` and the `β`-ranks
`q, …, q + |J| - 1`. -/
def IsBlockAt (J : Finset ι) (p q : ℕ) : Prop :=
  J.Nonempty ∧ p + J.card ≤ T.len ∧ q + J.card ≤ T.len ∧
    (T.segA p J.card).toFinset = J ∧ (T.segB q J.card).toFinset = J

/-- `J` is a block: a non-empty set of labels at consecutive ranks in both rows. -/
def IsBlock (J : Finset ι) : Prop := ∃ p q, T.IsBlockAt J p q

/-- Primitive: no block `J` with `2 ≤ |J| < m`. -/
def IsPrimitive : Prop := ∀ J, T.IsBlock J → J.card ≤ 1 ∨ J.card = T.len

/-- The strip on the labels of `K`, in the induced orders. `T|J` is `T.restrict J`. -/
def restrict (K : Finset ι) : Strip ι where
  α := T.α.filter (· ∈ K)
  β := T.β.filter (· ∈ K)
  ρ := T.ρ
  nodup := T.nodup.filter _
  perm := T.perm.filter _

/-- Change the ratio of one label. -/
def setRatio (r : ι) (τ : ℤˣ) : Strip ι := { T with ρ := Function.update T.ρ r τ }

/-- `T - J`: the labels of `J` are deleted. -/
def erase (J : Finset ι) : Strip ι := T.restrict (T.labels \ J)

/-- `T /_τ J`: the labels of the block `J` are replaced by one label of ratio `τ`. The new label
is the label `r` of `J`. -/
def contract (J : Finset ι) (r : ι) (τ : ℤˣ) : Strip ι :=
  (T.restrict (insert r (T.labels \ J))).setRatio r τ

/-! ### Symmetries -/

/-- Reverse the first row. -/
def revA : Strip ι where
  α := T.α.reverse
  β := T.β
  ρ := T.ρ
  nodup := List.nodup_reverse.mpr T.nodup
  perm := (List.reverse_perm T.α).trans T.perm

/-- Reverse the second row. -/
def revB : Strip ι where
  α := T.α
  β := T.β.reverse
  ρ := T.ρ
  nodup := T.nodup
  perm := T.perm.trans (List.reverse_perm T.β).symm

/-- Replace `ρ` by `-ρ`. -/
def negRho : Strip ι := { T with ρ := fun i ↦ -T.ρ i }

/-- Exchange the rows. -/
def swap : Strip ι where
  α := T.β
  β := T.α
  ρ := T.ρ
  nodup := T.perm.nodup_iff.mp T.nodup
  perm := T.perm.symm

/-- Move the first label of the first row to the end of this row and multiply its ratio by
`ε_A`. For a display this moves the closing edge of `C_A` by one place. -/
def rotA (εA : ℤˣ) : Strip ι where
  α := T.α.rotate 1
  β := T.β
  ρ := fun i ↦ if T.α.head? = some i then εA * T.ρ i else T.ρ i
  nodup := List.nodup_rotate.mpr T.nodup
  perm := (List.rotate_perm T.α 1).trans T.perm

/-- Move the first label of the second row to the end of this row and multiply its ratio by
`ε_B`. -/
def rotB (εB : ℤˣ) : Strip ι where
  α := T.α
  β := T.β.rotate 1
  ρ := fun i ↦ if T.β.head? = some i then εB * T.ρ i else T.ρ i
  nodup := T.nodup
  perm := T.perm.trans (List.rotate_perm T.β 1).symm

/-! ### Jumps -/

end Strip

/-- A jump of ratio `τ`: four non-zero elements with `b' - b = τ (a' - a) ≠ 0`. -/
def IsJump (τ : ℤˣ) (a a' b b' : ZMod 5) : Prop :=
  a ≠ 0 ∧ a' ≠ 0 ∧ b ≠ 0 ∧ b' ≠ 0 ∧ a' ≠ a ∧ b' - b = sg τ * (a' - a)

/-! ## The matching graph -/

/-- `h_j(c) = 2 (-1)^j (1 + c)`. -/
def hh (j : ℕ) (c : Bool) : ZMod 5 := 2 * (-1) ^ j * (1 + if c then 1 else 0)

/-- The vertices of matching graphs: the row vertices `u j` and `v k` (ranks from `0`, so the
paper's `u_{j+1}` and `v_{k+1}`) and the vertices `w i`. -/
inductive MV (ι : Type) where
  | u (j : ℕ) : MV ι
  | v (k : ℕ) : MV ι
  | w (i : ι) : MV ι
  deriving DecidableEq

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- The vertex set of `H(T, t)`. -/
def mverts (t : ι → Bool) : Set (MV ι) :=
  {a | match a with
    | .u j => j < T.len
    | .v k => k < T.len
    | .w i => i ∈ T.α ∧ t i = true}

/-- The edges of `H(T, t)`, each in one direction. -/
inductive MArc (t : ι → Bool) : MV ι → MV ι → Prop
  | rowA (j : ℕ) : j + 1 < T.len → MArc t (.u j) (.u (j + 1))
  | rowB (k : ℕ) : k + 1 < T.len → MArc t (.v k) (.v (k + 1))
  | spoke (i : ι) : i ∈ T.α → t i = false → MArc t (.u (T.rkA i)) (.v (T.rkB i))
  | spokeA (i : ι) : i ∈ T.α → t i = true → MArc t (.u (T.rkA i)) (.w i)
  | spokeB (i : ι) : i ∈ T.α → t i = true → MArc t (.w i) (.v (T.rkB i))

/-- Adjacency in `H(T, t)`. -/
def MAdj (t : ι → Bool) (a b : MV ι) : Prop := T.MArc t a b ∨ T.MArc t b a

/-- `H(T, t) - Q` has a perfect matching: a fixed-point-free involution `f` of its vertex set
that maps every vertex to a neighbour. -/
def HasPM (t : ι → Bool) (Q : Set (MV ι)) : Prop :=
  ∃ f : MV ι → MV ι, ∀ a ∈ T.mverts t \ Q,
    f a ∈ T.mverts t \ Q ∧ T.MAdj t a (f a) ∧ f (f a) = a

/-- The set of ends selected by four bits: `u_1`, `u_m`, `v_1`, `v_m` in the paper's
numbering. -/
def endSet (c c' e e' : Bool) : Set (MV ι) :=
  {a | (a = .u 0 ∧ c = true) ∨ (a = .u (T.len - 1) ∧ c' = true) ∨
       (a = .v 0 ∧ e = true) ∨ (a = .v (T.len - 1) ∧ e' = true)}

/-- `t(J) = 1`: the sum of the bits `t i` over `J` is odd. -/
def tOdd (t : ι → Bool) (J : Finset ι) : Prop := Odd (J.filter fun i ↦ t i = true).card

/-- `t` has multiplier `lam`: `t_i ≡ j + k + [ρ_i ≠ lam]` for the label `i` of ranks `j`, `k`.
(The sum `j + k` has the same parity for ranks counted from `0` and from `1`.) -/
def HasMult (t : ι → Bool) (lam : ℤˣ) : Prop :=
  ∀ i ∈ T.α, (t i = true ↔ Odd (T.rkA i + T.rkB i + if T.ρ i ≠ lam then 1 else 0))

/-- An obstruction for `(T, t, Q)`, where `Q` is the set of ends selected by the four bits.
The functions `s_α`, `s_β` of the paper, defined on the entries of the compressed rows, are
given here as functions on the labels that vanish on the labels of the blocks. -/
structure IsObstruction (t : ι → Bool) (c c' e e' : Bool) (𝒥 : Finset (Finset ι))
    (sα sβ : ι → Bool) : Prop where
  blocks : ∀ J ∈ 𝒥, T.IsBlock J ∧ 2 ≤ J.card
  disjoint : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J'
  O1 : ∀ J ∈ 𝒥, tOdd t J ∧ ∀ i ∈ J, sα i = false ∧ sβ i = false
  O2A : ∀ j i i', T.α[j]? = some i → T.α[j + 1]? = some i' →
    (∃ J ∈ 𝒥, i ∈ J ∧ i' ∈ J) ∨ sα i ≠ sα i'
  O2B : ∀ k i i', T.β[k]? = some i → T.β[k + 1]? = some i' →
    (∃ J ∈ 𝒥, i ∈ J ∧ i' ∈ J) ∨ sβ i ≠ sβ i'
  O3A : (∀ i, T.α.head? = some i → sα i = c) ∧ (∀ i, T.α.getLast? = some i → sα i = c')
  O3B : (∀ i, T.β.head? = some i → sβ i = e) ∧ (∀ i, T.β.getLast? = some i → sβ i = e')
  O4 : ∀ i ∈ T.α, (∀ J ∈ 𝒥, i ∉ J) → (sα i != sβ i) = !(t i)

/-- The number of entries of the compressed row `l / 𝒥` before the label `i`: the labels
outside the blocks that precede `i`, and the blocks all of whose labels precede `i`. The
position of `i` in the compressed row, counted from `1`, is this number plus `1`. -/
def entriesBefore (𝒥 : Finset (Finset ι)) (l : List ι) (i : ι) : ℕ :=
  ((l.take (l.idxOf i)).filter fun a ↦ ∀ J ∈ 𝒥, a ∉ J).length +
    (𝒥.filter fun J ↦ ∀ a ∈ J, l.idxOf a < l.idxOf i).card

/-- The number of entries of the compressed row `l / 𝒥`. -/
def numEntries (𝒥 : Finset (Finset ι)) (l : List ι) : ℕ :=
  (l.filter fun a ↦ ∀ J ∈ 𝒥, a ∉ J).length + 𝒥.card

/-- The labels of the compressed strip `T / 𝒥` when the block `J` is represented by its label
`rep J`. -/
def compLabels (𝒥 : Finset (Finset ι)) (rep : Finset ι → ι) : Finset ι :=
  T.labels.filter fun i ↦ (∀ J ∈ 𝒥, i ∉ J) ∨ ∃ J ∈ 𝒥, i = rep J

/-- The bits `t / 𝒥`: the value `t(J)` at the representative of `J`, and `t` elsewhere. -/
noncomputable def compBits (t : ι → Bool) (𝒥 : Finset (Finset ι)) (rep : Finset ι → ι) :
    ι → Bool :=
  open Classical in
  fun i ↦ if h : ∃ J ∈ 𝒥, i = rep J then decide (tOdd t h.choose) else t i

/-! ### The display of a strip -/

/-- `i` and `j` are neighbours in the cyclic order given by the list `l`. -/
def CycAdj (l : List ι) (i j : ι) : Prop :=
  i ∈ l ∧ j ∈ l ∧ i ≠ j ∧
    ((l.idxOf i + 1) % l.length = l.idxOf j ∨ (l.idxOf j + 1) % l.length = l.idxOf i)

/-- `A`-adjacent. -/
def AAdj (i j : ι) : Prop := CycAdj T.α i j

/-- `B`-adjacent. -/
def BAdj (i j : ι) : Prop := CycAdj T.β i j

/-- No two labels are both `A`-adjacent and `B`-adjacent. -/
def NoCommonAdj : Prop := ∀ i j, ¬ (T.AAdj i j ∧ T.BAdj i j)

/-- `J` is an arc of the cyclic order given by `l`: a non-empty proper subset whose labels are
consecutive in the cyclic order. -/
def IsCycArc (l : List ι) (J : Finset ι) : Prop :=
  J.Nonempty ∧ J.card < l.length ∧ ∃ r, ((l.rotate r).take J.card).toFinset = J

/-- A common interval of the display. -/
def IsCommonInterval (J : Finset ι) : Prop := IsCycArc T.α J ∧ IsCycArc T.β J

/-- A nontrivial common interval: `2 ≤ |J| ≤ n - 2`. -/
def IsNontrivialCI (J : Finset ι) : Prop :=
  T.IsCommonInterval J ∧ 2 ≤ J.card ∧ J.card + 2 ≤ T.len

/-- The cycle permutation graph given by the two cyclic orders has a proper `3`-edge-colouring.
`cA j` is the colour of the edge of `C_A` from the label of `α`-rank `j` to the next label in
the cyclic order, `cB k` likewise on `C_B`, and `cS i` is the colour of the spoke `s_i`. -/
def Colourable : Prop :=
  ∃ (cA cB : ℕ → Fin 3) (cS : ι → Fin 3), ∀ i ∈ T.α,
    (cA (T.rkA i) ≠ cA ((T.rkA i + T.len - 1) % T.len) ∧ cS i ≠ cA (T.rkA i) ∧
      cS i ≠ cA ((T.rkA i + T.len - 1) % T.len)) ∧
    (cB (T.rkB i) ≠ cB ((T.rkB i + T.len - 1) % T.len) ∧ cS i ≠ cB (T.rkB i) ∧
      cS i ≠ cB ((T.rkB i + T.len - 1) % T.len))

/-- For a strip with `ε_A = 1` and `ε_B = -1` (the rim `C_A` positive, the rim `C_B` negative):
the edge of `C_B` from the label of `β`-rank `k` to the next label in the cyclic order is a
break. For `k + 1 < n` this means that the two ratios differ, and for the closing edge
(`k + 1 = n`) that they are equal. -/
def IsBreakAt (k : ℕ) : Prop :=
  ∃ i i', T.β[k]? = some i ∧ T.β[(k + 1) % T.len]? = some i' ∧
    if k + 1 = T.len then T.ρ i = T.ρ i' else T.ρ i ≠ T.ρ i'

/-- The number `D` of breaks. -/
noncomputable def breaks : ℕ :=
  open Classical in ((Finset.range T.len).filter fun k ↦ T.IsBreakAt k).card

end Strip

/-- The strip of the model display for the standard cut: the first row lists the labels by
their positions on `C_A`, the second by their positions on `C_B`, and `ρ i = -σ(s_i)`. -/
def modelStrip {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool) :
    Strip (Fin n) where
  α := List.finRange n
  β := (List.finRange n).map π.symm
  ρ := fun i ↦ if neg (.inr i) then 1 else -1
  nodup := List.nodup_finRange n
  perm := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      ((List.nodup_finRange n).map π.symm.injective)).mpr fun a ↦ ?_
    simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
    exact ⟨π a, by simp⟩

/-! ## Segment problems -/

/-- A segment `(u; i_1, …, i_ℓ; u')`. -/
structure Seg (ι : Type) where
  u : ℤ
  l : List ι
  u' : ℤ

namespace Seg

variable {ι : Type} [DecidableEq ι] (s : Seg ι)

/-- The conditions on a segment: `u, u' ∈ {1, 2, 3, 4}`, `u' - u ≡ ℓ (mod 2)`, and `u' = u` if
`ℓ = 0`. -/
def Valid : Prop :=
  1 ≤ s.u ∧ s.u ≤ 4 ∧ 1 ≤ s.u' ∧ s.u' ≤ 4 ∧ (2 : ℤ) ∣ (s.u' - s.u - s.l.length) ∧
    (s.l = [] → s.u' = s.u)

/-- The least element `c⁻_j` of the allowed set of the gap `j`. -/
def cmin (j : ℕ) : ℤ :=
  if j = 0 then s.u else if j = s.l.length then s.u' else if (2 : ℤ) ∣ (s.u + j) then 2 else 1

/-- The greatest element `c⁺_j` of the allowed set of the gap `j`. -/
def cmax (j : ℕ) : ℤ :=
  if j = 0 then s.u else if j = s.l.length then s.u' else if (2 : ℤ) ∣ (s.u + j) then 4 else 3

/-- The labels between the gaps `p < q` form a maximal run of `X` in the segment. -/
def IsMaxRun (X : Finset ι) (p q : ℕ) : Prop :=
  p < q ∧ q ≤ s.l.length ∧ (∀ j, p ≤ j → j < q → ∃ i, s.l[j]? = some i ∧ i ∈ X) ∧
    (∀ i, 0 < p → s.l[p - 1]? = some i → i ∉ X) ∧ (∀ i, s.l[q]? = some i → i ∉ X)

/-- The sum of the maximal gains `c⁺_q - c⁻_p` of the maximal runs of `X` in the segment. -/
noncomputable def maxGain (X : Finset ι) : ℤ :=
  open Classical in
  ∑ pq ∈ ((Finset.range (s.l.length + 1)) ×ˢ (Finset.range (s.l.length + 1))).filter
      (fun pq ↦ s.IsMaxRun X pq.1 pq.2), (s.cmax pq.2 - s.cmin pq.1)

/-- The sum of the minimal gains `c⁻_q - c⁺_p` of the maximal runs of `X` in the segment. -/
noncomputable def minGain (X : Finset ι) : ℤ :=
  open Classical in
  ∑ pq ∈ ((Finset.range (s.l.length + 1)) ×ˢ (Finset.range (s.l.length + 1))).filter
      (fun pq ↦ s.IsMaxRun X pq.1 pq.2), (s.cmin pq.2 - s.cmax pq.1)

/-- The numbers `c_j = u + ε_{i_1} + ⋯ + ε_{i_j}` lie in `{1, 2, 3, 4}`, and `c_ℓ = u'`. -/
def Solved (ε : ι → ℤ) : Prop :=
  ∀ j, j ≤ s.l.length →
    1 ≤ s.u + ((s.l.take j).map ε).sum ∧ s.u + ((s.l.take j).map ε).sum ≤ 4 ∧
      (j = s.l.length → s.u + ((s.l.take j).map ε).sum = s.u')

end Seg

/-- A segment problem: two families of segments, the first row and the second row. -/
structure SegProblem (ι : Type) where
  row1 : List (Seg ι)
  row2 : List (Seg ι)

namespace SegProblem

variable {ι : Type} [DecidableEq ι] (P : SegProblem ι)

/-- The conditions on a segment problem on the label set `I`: every label occurs exactly once
in each row, and the two rows have the same sum of the differences `u' - u`. -/
def Valid (I : Finset ι) : Prop :=
  (∀ s ∈ P.row1, s.Valid) ∧ (∀ s ∈ P.row2, s.Valid) ∧
    (P.row1.flatMap fun s ↦ s.l).Nodup ∧ (P.row1.flatMap fun s ↦ s.l).toFinset = I ∧
    (P.row2.flatMap fun s ↦ s.l).Nodup ∧ (P.row2.flatMap fun s ↦ s.l).toFinset = I ∧
    (P.row1.map fun s ↦ s.u' - s.u).sum = (P.row2.map fun s ↦ s.u' - s.u).sum

/-- A solution. -/
def IsSolution (ε : ι → ℤ) : Prop :=
  (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ s ∈ P.row1, s.Solved ε) ∧ (∀ s ∈ P.row2, s.Solved ε)

/-- `M(X)`: the sum of the maximal gains of the maximal runs of `X` in the first row. -/
noncomputable def M (X : Finset ι) : ℤ := (P.row1.map fun s ↦ s.maxGain X).sum

/-- `m(Y)`: the sum of the minimal gains of the maximal runs of `Y` in the second row. -/
noncomputable def m (Y : Finset ι) : ℤ := (P.row2.map fun s ↦ s.minGain Y).sum

end SegProblem

end SignedPermutationSnarks
end GraphPuzzles
