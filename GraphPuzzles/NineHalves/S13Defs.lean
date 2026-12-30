module

public import GraphPuzzles.NineHalves.Statements
public import GraphPuzzles.FrankPermutation.FrankStatements
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Section 9 (cyclic cuts with four edges): definitions

Section 9 of *Graph Puzzles V.9* is formalized for the model `RemovableCircuits.permGraph π`,
in which the vertex `(b, i)` is the position `i` of the rim `b`, and the spoke `inr i` joins the
position `i` of the first rim to the position `π i` of the second.

* `S9`, `HasModularFlow`: the set `S = {2, …, 7}` and the modular `(9, 2)`-flows.
* `joinPerm σ ρ`: the graph `G` of the section after the numbering of its vertices. The odd shore
  has the paths `a₀ … a_{p-1}`, `b₀ … b_{p-1}` and the spokes `a_i b_{σ i}`, the even shore has the
  paths `c₀ … c_{q-1}`, `d₀ … d_{q-1}` and the spokes `c_i d_{ρ i}`. The rims are
  `a₀ … a_{p-1} c_{q-1} … c₀` and `b₀ … b_{p-1} d_{q-1} … d₀`.
* The three closures are `permGraph σ` (the odd closure `O`), `permGraph (capPerm ρ)` (the even
  closure `C`) and `permGraph ρ` (the graph `E`).
* `IsSplit p q σ ρ`: the standing assumptions of the section.
* `wordsOdd`, `wordsEven`: the sets `W(X)` and `W(Y)`; `DSet π`: the set `D(π)`.
-/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness

/-! ### Flows with values in the integers modulo 9 -/

/-- The set `S = {2, 3, …, 7}` of integers modulo `9`. -/
def S9 : Finset (ZMod 9) := Finset.univ.filter fun x ↦ 2 ≤ x.val ∧ x.val ≤ 7

section General

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The graph has a modular `(9, 2)`-flow, for the reference orientation of the edges from end
`0` to end `1`. -/
def HasModularFlow (G : LoopMultigraph V E) : Prop :=
  ∃ φ : E → ZMod 9, IsFlow G φ ∧ ∀ e, φ e ∈ S9

/-- A partial flow on the vertex set `Z`: the values on the edges with at least one end in `Z`
belong to `S`, and the flow is conserved at every vertex of `Z`. The values on the other edges do
not matter. -/
def IsPartialFlow (G : LoopMultigraph V E) (Z : Finset V) (φ : E → ZMod 9) : Prop :=
  (∀ e, Meets G Z e → φ e ∈ S9) ∧ ∀ v ∈ Z, div G φ v = 0

end General

/-! ### The frame of a model display -/

/-- The frame whose labels are the positions on the first rim; the label `i` has the position
`π i` on the second rim. Its graph is isomorphic to `permGraph π`. -/
def Frame.ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Frame n :=
  ⟨fun c ↦ if c then π else Equiv.refl _⟩

/-! ### The numbering of the vertices -/

/-- The edges of the model display with rims of length `n`. -/
abbrev PermE (n : ℕ) := (Bool × Fin n) ⊕ Fin n

section Join

variable {p q : ℕ}

/-- The positions of the vertices of the two shores on a rim of length `p + q`: the vertex number
`i` of the path of the odd shore has the position `i`, and the vertex number `i` of the path of the
even shore has the position `p + q - 1 - i`. -/
def shorePos (p q : ℕ) : Fin p ⊕ Fin q ≃ Fin (p + q) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

/-- The spokes of the graph `G` of Section 9: `a_i b_{σ i}` and `c_i d_{ρ i}`. -/
def joinPerm (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (p + q)) :=
  (shorePos p q).symm.trans ((Equiv.sumCongr σ ρ).trans (shorePos p q))

/-- The spokes of the even closure `C`: the new vertices `a*` and `b*` have the last position
`q` on their rims and are joined by a spoke. -/
def capPerm (ρ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q + 1)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr ρ (Equiv.refl (Fin 1))).trans finSumFinEquiv)

/-- The odd shore `X`, with the vertices `a_i` and `b_i`. -/
def oddShore (p q : ℕ) : Finset (Bool × Fin (p + q)) := Finset.univ.filter fun v ↦ v.2.val < p

/-- The even shore `Y`, with the vertices `c_i` and `d_i`. -/
def evenShore (p q : ℕ) : Finset (Bool × Fin (p + q)) := Finset.univ.filter fun v ↦ p ≤ v.2.val

/-- The edge of the rim `b` between the vertices number `0` of the two paths: `e₁ = a₀c₀` for
`b = false` and `e₃ = b₀d₀` for `b = true`. Its reference direction is from the even shore to the
odd shore. -/
def firstCut (hp : 0 < p) (b : Bool) : PermE (p + q) := .inl (b, ⟨p + q - 1, by omega⟩)

/-- The edge of the rim `b` between the last vertices of the two paths: `e₂ = a_{p-1}c_{q-1}` for
`b = false` and `e₄ = b_{p-1}d_{q-1}` for `b = true`. Its reference direction is from the odd shore
to the even shore. -/
def lastCut (hp : 0 < p) (b : Bool) : PermE (p + q) := .inl (b, ⟨p - 1, by omega⟩)

/-- The standing assumptions of Section 9 after the numbering of the vertices: `G` is
`permGraph (joinPerm σ ρ)`, it has no `3`-edge-colouring, `p` is odd and at least `3`, and `q` is
even and at least `2`. -/
structure IsSplit (p q : ℕ) (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) : Prop where
  odd : Odd p
  three : 3 ≤ p
  even : Even q
  two : 2 ≤ q
  snark : ¬ IsColourable (permGraph (joinPerm σ ρ))

theorem IsSplit.pos {σ : Equiv.Perm (Fin p)} {ρ : Equiv.Perm (Fin q)} (h : IsSplit p q σ ρ) :
    0 < p := by have := h.three; omega

theorem IsSplit.pos' {σ : Equiv.Perm (Fin p)} {ρ : Equiv.Perm (Fin q)} (h : IsSplit p q σ ρ) :
    0 < q := by have := h.two; omega

end Join

/-! ### Words -/

/-- A word `(w₁, w₂, w₃, w₄)`; the entry `w_{i+1}` is `w i`. -/
abbrev Word := Fin 4 → ZMod 9

section Words

variable {p q : ℕ}

/-- The values of `φ` on `e₁, e₂, e₃, e₄` in the direction away from the odd shore. -/
def outWord (hp : 0 < p) (φ : PermE (p + q) → ZMod 9) : Word :=
  ![-φ (firstCut hp false), φ (lastCut hp false), -φ (firstCut hp true), φ (lastCut hp true)]

/-- The set `W(X)` of the words of the partial flows on the odd shore. -/
def wordsOdd (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (hp : 0 < p) : Set Word :=
  {w | ∃ φ, IsPartialFlow (permGraph (joinPerm σ ρ)) (oddShore p q) φ ∧ w = outWord hp φ}

/-- The set `W(Y)` of the words of the partial flows on the even shore. The values are taken in
the direction away from the even shore. -/
def wordsEven (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (hp : 0 < p) : Set Word :=
  {w | ∃ φ, IsPartialFlow (permGraph (joinPerm σ ρ)) (evenShore p q) φ ∧ w = -outWord hp φ}

/-- The word `(-x, x, -y, y)`. -/
def loopWord (x y : ZMod 9) : Word := ![-x, x, -y, y]

end Words

/-! ### The graph `E` -/

section Even

variable {q : ℕ}

/-- The edge of the rim `b` of `permGraph ρ` from the last vertex to the first one:
`c_{q-1}c₀` for `b = false` and `d_{q-1}d₀` for `b = true`, in this reference direction. For the
odd closure `permGraph σ` these are the edges `a_{p-1}a₀` and `b_{p-1}b₀`. -/
def closing (hq : 0 < q) (b : Bool) : PermE q := .inl (b, ⟨q - 1, by omega⟩)

/-- The spokes and one perfect matching of each rim of `permGraph ρ`, for even `q`. On the rim `b`
it is the matching that contains the closing edge if `m b = true`, and the other one if
`m b = false`. The edge number `i` of the rim joins the vertices number `i` and `i + 1`, and the
closing edge has the odd number `q - 1`. This is the `2`-factor `F` in the proof of Lemma
`fc:words` (iii). -/
def rimFactor (q : ℕ) (m : Bool → Bool) : Finset (PermE q) :=
  Finset.univ.filter fun e ↦
    e.elim (fun x ↦ decide (x.2.val % 2 = 1) == m x.1) (fun _ ↦ true) = true

end Even

/-! ### The sets `D(π)` -/

section Recurrence

variable {m : ℕ}

/-- The sequence `z₀ = a`, `z_{i+1} = z_i + d_i` for `0 ≤ i < m`. -/
def rowSeq (a : ZMod 9) (d : Fin m → ZMod 9) : ℕ → ZMod 9
  | 0 => a
  | i + 1 => rowSeq a d i + if h : i < m then d ⟨i, h⟩ else 0

/-- The elements `u₀, …, u_m` of (eq:fc-rec): `u₀ = -g` and `u_{i+1} = u_i - x_i`. -/
def uSeq (g : ZMod 9) (x : Fin m → ZMod 9) : ℕ → ZMod 9 := rowSeq (-g) fun i ↦ -x i

/-- The elements `v₀, …, v_m` of (eq:fc-rec): `v₀ = -h` and `v_{j+1} = v_j + x_{π⁻¹(j)}`. -/
def vSeq (π : Equiv.Perm (Fin m)) (h : ZMod 9) (x : Fin m → ZMod 9) : ℕ → ZMod 9 :=
  rowSeq (-h) fun j ↦ x (π.symm j)

/-- The word `w = (g, u_m, h, v_m)` belongs to `D(π)`. -/
def InD (π : Equiv.Perm (Fin m)) (w : Word) : Prop :=
  (∀ i, w i ∈ S9) ∧ ∃ x : Fin m → ZMod 9, (∀ i, x i ∈ S9) ∧
    (∀ i : Fin (m + 1), uSeq (w 0) x i ∈ S9 ∧ vSeq π (w 2) x i ∈ S9) ∧
    w 1 = uSeq (w 0) x m ∧ w 3 = vSeq π (w 2) x m

instance (π : Equiv.Perm (Fin m)) : DecidablePred (InD π) := fun w ↦ by
  unfold InD; infer_instance

/-- The set `D(π)`. -/
def DSet (π : Equiv.Perm (Fin m)) : Finset Word := Finset.univ.filter (InD π)

end Recurrence

/-- One of the ten permutations `i ↦ k + 2i` and `i ↦ k - 2i` modulo `5`; note that
`k - 2i = k + 3i` modulo `5`. -/
def IsOddPetersenPerm {p : ℕ} (σ : Equiv.Perm (Fin p)) : Prop :=
  p = 5 ∧ ∃ k < 5, (∀ i, (σ i).val = (k + 2 * i.val) % 5) ∨ ∀ i, (σ i).val = (k + 3 * i.val) % 5

/-- One of the two permutations `(1, 3, 0, 2)` and `(2, 0, 3, 1)`. -/
def IsEvenPetersenPerm {q : ℕ} (ρ : Equiv.Perm (Fin q)) : Prop :=
  q = 4 ∧ ((∀ i, (ρ i).val = [1, 3, 0, 2].getD i.val 0) ∨
    ∀ i, (ρ i).val = [2, 0, 3, 1].getD i.val 0)

end NineHalves
end GraphPuzzles
