module

public import GraphPuzzles.RemovableCircuits.Defs
public import GraphPuzzles.CycleCovers.CircuitExtensionCorollaries
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Berge–Fulkerson covers of cycle permutation graphs: definitions

The definitions of *Graph Puzzles I.2* in the endpoint-multigraph model.

* `IsMatchingSum G k m`: the multiplicities `m` are a sum of `k` perfect matchings;
  `HasBergeFulkersonCover G`: six perfect matchings containing every edge twice.
* The model `permGraph π` of `GraphPuzzles.RemovableCircuits`: the vertex `(false, i)` is the
  vertex `u_i` of the first rim `U`, the vertex `(true, p)` is the position `p` of the second rim
  `V`, the spoke `inr i` joins `u_i` to the position `π i`. The label of a vertex of `V` is the
  label of its spoke, so `v_i = (true, π i)`.
* `twoMult`, `fourMult`: the multigraphs `R` of the trials; `Succeeds`; `AllFail`.
* `Frame`: a block of consecutive labels read in a direction of `U` with an orientation of `V`;
  steps, even displacements, neighbours on `V`, and the circuit `H` of a two-label trial.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation

open LoopMultigraph RemovableCircuits

universe u v

section General

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The multiplicities `m` are the sum of `k` perfect matchings. -/
def IsMatchingSum (G : LoopMultigraph V E) (k : ℕ) (m : E → ℕ) : Prop :=
  ∃ M : Fin k → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧
    ∀ e, (Finset.univ.filter fun i ↦ e ∈ M i).card = m e

/-- A Berge–Fulkerson cover: six perfect matchings containing every edge exactly twice. -/
def HasBergeFulkersonCover (G : LoopMultigraph V E) : Prop :=
  IsMatchingSum G 6 fun _ ↦ 2

end General

/-! ### Positions on a rim -/

variable {n : ℕ}

/-- The edges of the model: rim edges `inl (b, i)` from the position `i` to the next position of
the rim `b`, and spokes `inr i`. -/
abbrev PEdge (n : ℕ) := (Bool × Fin n) ⊕ Fin n

/-- The forward distance from the position `i` to the position `j`. -/
def off (i j : Fin n) : ℕ := (j.val + (n - i.val)) % n

/-- The position `k` steps after `i`. -/
def sh (i : Fin n) (k : ℕ) : Fin n := ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩

/-- The spokes of an edge set of the model, as labels. -/
def spokes (M : Finset (PEdge n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (Sum.inr i : PEdge n) ∈ M

/-- The even displacement `[i, j]`: the even integer in `(-n, n)` congruent modulo `n` to the
difference of the positions of the labels `i` and `j` on the second rim (`n` odd). -/
def ed (π : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if (((π i).val : ℤ) - (π j).val) % 2 = 0 then ((π i).val : ℤ) - (π j).val
  else if (π j).val < (π i).val then ((π i).val : ℤ) - (π j).val - n
  else ((π i).val : ℤ) - (π j).val + n

/-- The label after `j` on the second rim. -/
def up (π : Equiv.Perm (Fin n)) (j : Fin n) : Fin n := π.symm (sh (π j) 1)

/-- The label before `j` on the second rim. -/
def dn (π : Equiv.Perm (Fin n)) (j : Fin n) : Fin n := π.symm (sh (π j) (n - 1))

/-! ### Trials -/

/-- Multiplicities of the rim edges for one selected arc of `len` edges starting at `s`:
`2, 0, 2, …` on the arc and `1` elsewhere. The argument `p` is the edge from `p` to `sh p 1`. -/
def arcMult (s : Fin n) (len : ℕ) (p : Fin n) : ℕ :=
  if off s p < len then (if off s p % 2 = 0 then 2 else 0) else 1

/-- Start and length of the odd arc between two distinct positions of a rim of odd length. -/
def oddArc (a b : Fin n) : Fin n × ℕ :=
  if off a b % 2 = 1 then (a, off a b) else (b, off b a)

/-- The multigraph `R` of the two-label trial on the labels `i` and `sh i ℓ`: the arc of `U` from
`i` to `sh i ℓ` and the odd arc of `V` between the two active vertices are selected. -/
def twoMult (π : Equiv.Perm (Fin n)) (i : Fin n) (ℓ : ℕ) : PEdge n → ℕ
  | .inr j => if j = i ∨ j = sh i ℓ then 1 else 2
  | .inl (false, j) => arcMult i ℓ j
  | .inl (true, p) =>
      arcMult (oddArc (π i) (π (sh i ℓ))).1 (oddArc (π i) (π (sh i ℓ))).2 p

/-- The multigraph `R` of a four-label trial on the labels `i, …, sh i 3`: the first and the third
edge of the block are selected on `U`, and the arcs of `l₁` edges from `s₁` and of `l₂` edges from
`s₂` on `V`. -/
def fourMult (i : Fin n) (s₁ : Fin n) (l₁ : ℕ) (s₂ : Fin n) (l₂ : ℕ) : PEdge n → ℕ
  | .inr j => if off i j ≤ 3 then 1 else 2
  | .inl (false, j) => if off i j = 0 ∨ off i j = 2 then 2 else 1
  | .inl (true, p) =>
      if off s₁ p < l₁ then (if off s₁ p % 2 = 0 then 2 else 0)
      else if off s₂ p < l₂ then (if off s₂ p % 2 = 0 then 2 else 0) else 1

/-- The selected arcs of a four-label trial are odd, disjoint, and their ends are the four active
vertices of `V`. -/
def FourValid (π : Equiv.Perm (Fin n)) (i : Fin n) (s₁ : Fin n) (l₁ : ℕ) (s₂ : Fin n) (l₂ : ℕ) :
    Prop :=
  l₁ % 2 = 1 ∧ l₂ % 2 = 1 ∧ l₁ < off s₁ s₂ ∧ off s₁ s₂ + l₂ < n ∧
    ({s₁, sh s₁ l₁, s₂, sh s₂ l₂} : Finset (Fin n)) =
      Finset.image π {i, sh i 1, sh i 2, sh i 3}

/-- A trial succeeds: `R` is a sum of four perfect matchings and `2G - R` a sum of two. -/
def Succeeds (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ) : Prop :=
  IsMatchingSum (permGraph π) 4 m ∧ IsMatchingSum (permGraph π) 2 fun e ↦ 2 - m e

/-- No trial succeeds on the first rim. -/
def AllFail (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ (i : Fin n) (ℓ : ℕ), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n →
      ¬ Succeeds π (twoMult π i ℓ)) ∧
    ∀ (i s₁ s₂ : Fin n) (l₁ l₂ : ℕ), 5 ≤ n → FourValid π i s₁ l₁ s₂ l₂ →
      ¬ Succeeds π (fourMult i s₁ l₁ s₂ l₂)

/-! ### Doubled edges -/

/-- Two vertices joined by an edge of multiplicity two. -/
def DAdj (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ) (v w : Bool × Fin n) : Prop :=
  ∃ e, m e = 2 ∧
    (((permGraph π).endAt e 0 = v ∧ (permGraph π).endAt e 1 = w) ∨
      ((permGraph π).endAt e 0 = w ∧ (permGraph π).endAt e 1 = v))

/-- Two vertices joined by a walk of doubled edges. -/
def DJoin (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ) : Bool × Fin n → Bool × Fin n → Prop :=
  Relation.ReflTransGen (DAdj π m)

/-- The edge `e` joins the vertices `v` and `w`. -/
def Joins (π : Equiv.Perm (Fin n)) (e : PEdge n) (v w : Bool × Fin n) : Prop :=
  ((permGraph π).endAt e 0 = v ∧ (permGraph π).endAt e 1 = w) ∨
    ((permGraph π).endAt e 0 = w ∧ (permGraph π).endAt e 1 = v)

/-! ### The structure `R = H + 2D` -/

/-- The label of the spoke at a vertex. -/
def spokeAt (π : Equiv.Perm (Fin n)) : Bool × Fin n → Fin n
  | (false, i) => i
  | (true, q) => π.symm q

/-- The standing conditions on the multiplicities of a trial: no multiplicity exceeds two, the
three edges at a vertex (the rim edge leaving it, the rim edge arriving at it, its spoke) have
total multiplicity four, and no spoke has multiplicity zero. -/
structure TrialLike (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ) : Prop where
  le_two : ∀ e, m e ≤ 2
  quartic : ∀ v : Bool × Fin n,
    m (.inl v) + m (.inl (v.1, sh v.2 (n - 1))) + m (.inr (spokeAt π v)) = 4
  spoke_pos : ∀ i, 1 ≤ m (.inr i)

/-- A vertex of `H`: a vertex incident with an edge of multiplicity one. -/
def IsH (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ) (v : Bool × Fin n) : Prop :=
  ∃ e, m e = 1 ∧ ((permGraph π).endAt e 0 = v ∨ (permGraph π).endAt e 1 = v)

/-- An active vertex: its spoke has multiplicity one. -/
def Active (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ) (v : Bool × Fin n) : Prop :=
  m (.inr (spokeAt π v)) = 1

/-- A traversal of `H`: its vertices are listed by `vert`, and `hedge w` is an edge of
multiplicity one from `vert w` to `vert (next w)`; distinct `w` give distinct edges. -/
structure Traversal (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ) (W : Type) where
  /-- the vertex of `H` listed at `w` -/
  vert : W → Bool × Fin n
  vert_inj : Function.Injective vert
  vert_isH : ∀ w, IsH π m (vert w)
  vert_surj : ∀ v, IsH π m v → ∃ w, vert w = v
  /-- the successor on the circuits of `H` -/
  next : Equiv.Perm W
  /-- the edge of `H` from `vert w` to `vert (next w)` -/
  hedge : W → PEdge n
  hedge_one : ∀ w, m (hedge w) = 1
  hedge_joins : ∀ w, Joins π (hedge w) (vert w) (vert (next w))
  hedge_inj : Function.Injective hedge

/-! ### The parity test -/

/-- The structure used in Section 3: the vertices of `H`, the successor on the circuits of `H`,
the pairing of the vertices of `H` by the path components of `D`, and the ends of the even
paths (the marks). The edge of `H` from `w` to `next w` is named by `w`. -/
structure MarkSystem (W : Type) [Fintype W] [DecidableEq W] where
  /-- the successor on the circuits of `H` -/
  next : Equiv.Perm W
  /-- the other end of the path of `D` -/
  partner : W → W
  partner_partner : ∀ w, partner (partner w) = w
  partner_ne : ∀ w, partner w ≠ w
  /-- the ends of the even paths -/
  even : W → Bool
  even_partner : ∀ w, even (partner w) = even w

namespace MarkSystem

variable {W : Type} [Fintype W] [DecidableEq W] (S : MarkSystem W)

/-- A colouring of the edges of `H` which extends to a proper 4-edge-colouring of `R`: the two
edges at a vertex differ, the two pairs at the ends of an odd path agree, the two pairs at the
ends of an even path are disjoint. -/
def IsColouring (c : W → Fin 4) : Prop :=
  (∀ w, c (S.next.symm w) ≠ c w) ∧
    (∀ w, S.even w = false → ({c (S.next.symm w), c w} : Finset (Fin 4)) =
      {c (S.next.symm (S.partner w)), c (S.partner w)}) ∧
    ∀ w, S.even w = true → Disjoint ({c (S.next.symm w), c w} : Finset (Fin 4))
      {c (S.next.symm (S.partner w)), c (S.partner w)}

/-- `w'` is the first mark after `w` on its circuit. -/
def NextMark (w w' : W) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (S.next ^ k) w = w' ∧ S.even w' = true ∧
    ∀ j, 0 < j → j < k → S.even ((S.next ^ j) w) = false

/-- Every circuit of `H` is marked. -/
def Marked : Prop := ∀ w, ∃ k : ℕ, S.even ((S.next ^ k) w) = true

/-- The multigraph `T` is loopless. -/
def Loopless : Prop :=
  ∀ w w', S.even w = true → S.NextMark w w' → w' ≠ w ∧ w' ≠ S.partner w

/-- Some edge multiplicity of `T` is odd: for two distinct letters, the number of marks `w`
whose step to the next mark joins the two letters is odd. -/
def OddPair : Prop :=
  ∃ a b : W, S.even a = true ∧ S.even b = true ∧ b ≠ a ∧ b ≠ S.partner a ∧
    Nat.card {w : W // S.even w = true ∧ ∃ w', S.NextMark w w' ∧
      (((w = a ∨ w = S.partner a) ∧ (w' = b ∨ w' = S.partner b)) ∨
        ((w = b ∨ w = S.partner b) ∧ (w' = a ∨ w' = S.partner a)))} % 2 = 1

/-- The number of marks: twice the number `h` of letters. -/
noncomputable def numMarks : ℕ := Nat.card {w : W // S.even w = true}

/-- The terminals: the two incidences of `H` at each mark. The terminal `(w, false)` is the end
at `w` of the edge arriving at `w`, the terminal `(w, true)` the end at `w` of the edge leaving
`w`. -/
abbrev Term : Type := {w : W // S.even w = true} × Bool

/-- The colours of an assignment at the terminals. -/
def term (c : W → Fin 4) (x : S.Term) : Fin 4 :=
  if x.2 = true then c x.1.1 else c (S.next.symm x.1.1)

/-- The conditions at the unmarked vertices: the two edges differ and the pairs at the two ends
of an odd path agree. No condition is imposed at the marks. -/
def Valid (c : W → Fin 4) : Prop :=
  ∀ w, S.even w = false → c (S.next.symm w) ≠ c w ∧
    ({c (S.next.symm w), c w} : Finset (Fin 4)) =
      {c (S.next.symm (S.partner w)), c (S.partner w)}

/-- The gap equations for a binary terminal word: along the gap of `k` edges from the mark `w`
to the next mark `w'` the two colours alternate. -/
def GapEq (t : S.Term → Fin 4) : Prop :=
  ∀ (w w' : {w : W // S.even w = true}) (k : ℕ), 0 < k → (S.next ^ k) w.1 = w'.1 →
    (∀ j, 0 < j → j < k → S.even ((S.next ^ j) w.1) = false) →
    ((t (w, true)).val + (t (w', false)).val + k) % 2 = 1

end MarkSystem

/-- Words on `h` groups of four terminals. -/
abbrev GWord (h : ℕ) : Type := Fin h × Fin 4 → Fin 4

/-- Two groups: the first group is `0123` and the second a permutation. -/
def rain2 : Set (GWord 2) :=
  {t | (∀ i, t (0, i) = i) ∧ ∀ i j, t (1, i) = t (1, j) → i = j}

/-- Two groups: binary words with first group `0000`. -/
def bin2 : Set (GWord 2) :=
  {t | (∀ i, t (0, i) = 0) ∧ ∀ i, (t (1, i)).val < 2}

/-- Four groups `A, B, C, D = 0, 1, 2, 3`: every group is a permutation of the colours, the
group `A` is `0123`, and the permutation at `C` is even (it has an even number of
inversions). -/
def rain4 : Set (GWord 4) :=
  {t | (∀ i, t (0, i) = i) ∧ (∀ g i j, t (g, i) = t (g, j) → i = j) ∧
    Nat.card {q : Fin 4 × Fin 4 // q.1 < q.2 ∧ t (2, q.2) < t (2, q.1)} % 2 = 0}

/-- Four groups: binary words with `A_i + A_4 = C_i + C_4 = 1` for `i ≤ 3`,
`B_1 + B_2 + B_3 + B_4 = 1` and `D_4 = 1`. -/
def bin4 : Set (GWord 4) :=
  {t | (∀ x, (t x).val < 2) ∧ (∀ i : Fin 4, i ≠ 3 → t (0, i) ≠ t (0, 3)) ∧
    (∀ i : Fin 4, i ≠ 3 → t (2, i) ≠ t (2, 3)) ∧
    ((t (1, 0)).val + (t (1, 1)).val + (t (1, 2)).val + (t (1, 3)).val) % 2 = 1 ∧
    t (3, 3) = 1}

/-- The number of pairs of a pairing of the sixteen terminals between the groups `g` and `h`. -/
noncomputable def gmult (J : Equiv.Perm (Fin 4 × Fin 4)) (g h : Fin 4) : ℕ :=
  Nat.card {i : Fin 4 // (J (g, i)).1 = h}

/-- The value `f(J) = 1`: no pair lies inside a group, and for the multiplicities
`a = m_{AB}`, `b = m_{AC}` either `b = 1`, or `b = 0` and `a` is odd. -/
def fval (J : Equiv.Perm (Fin 4 × Fin 4)) : Prop :=
  (∀ x, (J x).1 ≠ x.1) ∧ (gmult J 0 2 = 1 ∨ (gmult J 0 2 = 0 ∧ gmult J 0 1 % 2 = 1))

/-! ### Words -/

/-- The success test for a cyclic word in which each of four letters occurs twice: no two
cyclically consecutive letters are equal, and some unordered pair of distinct letters occurs an
odd number of times as a pair of cyclically consecutive letters. -/
def goodWord (w : List (Fin 4)) : Bool :=
  (w.zip (w.rotate 1)).all (fun p ↦ decide (p.1 ≠ p.2)) &&
    (List.finRange 4).any fun x ↦ (List.finRange 4).any fun y ↦
      decide (x ≠ y) &&
        decide (((w.zip (w.rotate 1)).countP fun p ↦
          decide ((p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x))) % 2 = 1)

/-- Exactly one of `r`, `s` lies strictly between `p` and `q`. -/
def Interleave (p q r s : ℕ) : Prop :=
  ((min p q < r ∧ r < max p q) ∧ ¬(min p q < s ∧ s < max p q)) ∨
    (¬(min p q < r ∧ r < max p q) ∧ (min p q < s ∧ s < max p q))

/-! ### Frames -/

/-- A frame: a starting label, a direction of reading on the first rim and an orientation of the
second rim. The label with local number `k` is the `k`-th label from the start in the direction of
reading. -/
structure Frame (n : ℕ) where
  /-- the positions on the second rim of the spokes -/
  π : Equiv.Perm (Fin n)
  /-- the label with local number `0` -/
  i : Fin n
  /-- the first rim is read forwards -/
  fwdU : Bool
  /-- the second rim keeps its orientation -/
  fwdV : Bool

namespace Frame

variable (F : Frame n)

/-- The label with local number `k`. -/
def lab (k : ℕ) : Fin n := if F.fwdU then sh F.i k else sh F.i (n - k % n)

/-- The local number of a label, in `[0, n)`. -/
def num (j : Fin n) : ℕ := if F.fwdU then off F.i j else off j F.i

/-- The sign of the orientation of the second rim. -/
def sg : ℤ := if F.fwdV then 1 else -1

/-- The even displacement `[j, k]` between the labels with local numbers `j` and `k`. -/
def D (j k : ℕ) : ℤ := F.sg * ed F.π (F.lab j) (F.lab k)

/-- The step `x_k = [k, k + 1]`. -/
def x (k : ℕ) : ℤ := F.D k (k + 1)

/-- The label after `j` on the second rim, in the orientation of the frame. -/
def up (j : Fin n) : Fin n :=
  if F.fwdV then BergeFulkersonPermutation.up F.π j else BergeFulkersonPermutation.dn F.π j

/-- The label before `j` on the second rim, in the orientation of the frame. -/
def dn (j : Fin n) : Fin n :=
  if F.fwdV then BergeFulkersonPermutation.dn F.π j else BergeFulkersonPermutation.up F.π j

/-- The local number of `k⁺`. -/
def p (k : ℕ) : ℕ := F.num (F.up (F.lab k))

/-- The local number of `k⁻`. -/
def m (k : ℕ) : ℕ := F.num (F.dn (F.lab k))

/-- The forward distance on the second rim, in the orientation of the frame, from the label with
local number `0` to the label `j`. -/
def fd (j : Fin n) : ℕ :=
  if F.fwdV then off (F.π (F.lab 0)) (F.π j) else off (F.π j) (F.π (F.lab 0))

/-- The forward distance on the second rim from the local label `0` to the local label `k`. -/
def fdn (k : ℕ) : ℕ := F.fd (F.lab k)

/-- The frame with the same orientations starting at the local label `s`. -/
def shift (s : ℕ) : Frame n := { F with i := F.lab s }

/-- The frame with the opposite orientation of the second rim. -/
def flip : Frame n := { F with fwdV := !F.fwdV }

/-- Reversal: the block `0, …, ℓ` read from its other end, with both rims reversed. -/
def rev (ℓ : ℕ) : Frame n := ⟨F.π, F.lab ℓ, !F.fwdU, !F.fwdV⟩

/-! #### The two-label trial on the local labels `0` and `ℓ` -/

/-- The multigraph `R` of the two-label trial on the local labels `0` and `ℓ`. -/
def mult (ℓ : ℕ) : PEdge n → ℕ :=
  if F.fwdU then twoMult F.π F.i ℓ else twoMult F.π (F.lab ℓ) ℓ

/-- The vertex of the first rim with local number `k`. -/
def uv (k : ℕ) : Bool × Fin n := (false, F.lab k)

/-- The vertex of the second rim with local number `k`. -/
def vv (k : ℕ) : Bool × Fin n := (true, F.π (F.lab k))

/-- The four starts `X = u_0`, `A = v_0`, `B = v_ℓ`, `Y = u_ℓ`. -/
def start (ℓ : ℕ) : Fin 4 → Bool × Fin n := ![F.uv 0, F.vv 0, F.vv ℓ, F.uv ℓ]

/-- The position on the circuit `H` of the two-label trial, read from `u_0` across the first
spoke, through the even arc of `V`, across the last spoke and back through the exterior of `U`.
The value is meaningful on the vertices satisfying `onH`. -/
def hpos (ℓ : ℕ) : Bool × Fin n → ℕ
  | (false, j) => if j = F.lab 0 then 0 else 2 + (F.D 0 ℓ).natAbs + (F.num j - ℓ)
  | (true, q) =>
      if F.π.symm q = F.lab 0 then 1
      else if 0 < F.D 0 ℓ then 1 + (n - F.fd (F.π.symm q)) else 1 + F.fd (F.π.symm q)

/-- The length of the circuit `H` of the two-label trial on the local labels `0` and `ℓ`. -/
def hlen (ℓ : ℕ) : ℕ := 2 + (F.D 0 ℓ).natAbs + (n - ℓ)

/-- The vertices of the circuit `H` of the two-label trial. -/
def onH (ℓ : ℕ) : Bool × Fin n → Prop
  | (false, j) => j = F.lab 0 ∨ ℓ ≤ F.num j
  | (true, q) =>
      F.π.symm q = F.lab 0 ∨ (0 < F.D 0 ℓ ∧ (n : ℤ) - F.fd (F.π.symm q) ≤ F.D 0 ℓ) ∨
        (F.D 0 ℓ < 0 ∧ (F.fd (F.π.symm q) : ℤ) ≤ -F.D 0 ℓ)

/-- The eight marks of a two-label trial with four even paths: the four starts, then their
second marks `mk`. -/
def marks8 (ℓ : ℕ) (mk : Fin 4 → Bool × Fin n) (k : Fin 8) : Bool × Fin n :=
  if h : k.val < 4 then F.start ℓ ⟨k.val, h⟩ else mk ⟨k.val - 4, by omega⟩

/-! #### The table of second marks (Lemma 4.2) -/

/-- The label `1` lies on the selected arc of the trial on `0, ℓ`, so that the second mark of `X`
is on the exterior. -/
def Xext (ℓ : ℕ) : Prop :=
  (0 < F.D 0 ℓ ∧ 0 < F.x 0 ∧ F.D 0 ℓ < F.x 0) ∨ (0 < F.D 0 ℓ ∧ F.x 0 < 0 ∧ F.D 0 ℓ < n + F.x 0) ∨
    (F.D 0 ℓ < 0 ∧ F.x 0 < 0 ∧ F.x 0 < F.D 0 ℓ) ∨ (F.D 0 ℓ < 0 ∧ 0 < F.x 0 ∧ -F.D 0 ℓ < n - F.x 0)

/-- The label `ℓ - 1` lies on the selected arc of the trial on `0, ℓ`. -/
def Yext (ℓ : ℕ) : Prop :=
  (0 < F.D 0 ℓ ∧ 0 < F.x (ℓ - 1) ∧ F.D 0 ℓ < F.x (ℓ - 1)) ∨
    (0 < F.D 0 ℓ ∧ F.x (ℓ - 1) < 0 ∧ F.D 0 ℓ < n + F.x (ℓ - 1)) ∨
    (F.D 0 ℓ < 0 ∧ F.x (ℓ - 1) < 0 ∧ F.x (ℓ - 1) < F.D 0 ℓ) ∨
    (F.D 0 ℓ < 0 ∧ 0 < F.x (ℓ - 1) ∧ -F.D 0 ℓ < n - F.x (ℓ - 1))

/-- The local number of the exterior second mark of `X`: the label `1^{-sgn α}`. -/
def mX : ℕ := if 0 < F.x 0 then F.m 1 else F.p 1

/-- The local number of the second mark of `A`: the label `0^{sgn τ}`. -/
def mA (ℓ : ℕ) : ℕ := if 0 < F.D 0 ℓ then F.p 0 else F.m 0

/-- The local number of the second mark of `B`: the label `ℓ^{-sgn τ}`. -/
def mB (ℓ : ℕ) : ℕ := if 0 < F.D 0 ℓ then F.m ℓ else F.p ℓ

/-- The local number of the exterior second mark of `Y`: the label `(ℓ-1)^{sgn β}`. -/
def mY (ℓ : ℕ) : ℕ := if 0 < F.x (ℓ - 1) then F.p (ℓ - 1) else F.m (ℓ - 1)

/-- No doubled edge of the second rim joins one of the labels `0, 1, ℓ - 1, ℓ` to another label
of the block: the four doubled neighbours are exterior. -/
def NoDbl (ℓ : ℕ) : Prop :=
  ℓ < F.mA ℓ ∧ ℓ < F.mB ℓ ∧ (F.Xext ℓ → ℓ < F.mX) ∧ (F.Yext ℓ → ℓ < F.mY ℓ)

end Frame

/-- The rule table for the first step `α`, the middle displacement `ρ` and the last step `β` of
a trial: the inequalities (11) of the paper and their images under the change of all signs. -/
def Rules (n : ℕ) (α ρ β : ℤ) : Prop :=
  (0 < α → 0 < ρ → 0 < β → n < ρ + max α β) ∧
    (0 < α → 0 < ρ → β < 0 → α + ρ < n) ∧
    (α < 0 → 0 < ρ → 0 < β → β + ρ < n) ∧
    (α < 0 → 0 < ρ → β < 0 → max (-α) (-β) < ρ) ∧
    (α < 0 → ρ < 0 → β < 0 → n < -ρ + max (-α) (-β)) ∧
    (α < 0 → ρ < 0 → 0 < β → -α - ρ < n) ∧
    (0 < α → ρ < 0 → β < 0 → -β - ρ < n) ∧
    (0 < α → ρ < 0 → 0 < β → max α β < -ρ)

/-- The number of a label counted from the base `s`: the forward distance from `s` to `a`. -/
def rel (n s a : ℕ) : ℕ := if s ≤ a then a - s else a + n - s

/-- The number of a label after reversal of the block `0, …, ℓ`. -/
def revnum (n ℓ a : ℕ) : ℕ := if a ≤ ℓ then ℓ - a else n + ℓ - a

/-- The standing hypothesis of Sections 4–10: `n` is odd and no trial succeeds on the first
rim. -/
def Hyp (F : Frame n) : Prop := n % 2 = 1 ∧ 3 ≤ n ∧ AllFail F.π

end BergeFulkersonPermutation
end GraphPuzzles
