module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction

@[expose] public section

/-!
# Signed permutation snarks: matching tests (Section 9), definitions

A strip `T` of odd length `n` with the signs `ε_A = 1`, `ε_B = -1` stands for the signed display.

* `Strip.bitR`: the bits `R_i` of the normalised all-negative form.
* `IsBalance`: the balance system of Lemma 9.3.
* `TestGraph`: the test graphs `Θ` of both kinds, their prescribed bits, `Q`, conflicts, perfect
  matchings, weights, costs and components.
* `Strip.testR d r`, `Strip.testE x`: the test at the label `r` in the direction `d` and the test
  at the edge of `C_A` from `x` to the next label. `Strip.IsTest`: the tests of `(G, σ)`.
* `TestGraph.Barrier S K`: the conclusion (a)–(e) of Lemma 9.11.

Positions in lists are counted from `0`; the paper's rank `j` in `α` is the position plus `1`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

/-! ## Cyclic orders given by lists -/

section Lists

variable {ι : Type} [DecidableEq ι]

/-- The label after `i` in the cyclic order given by `l`. -/
def cycNext (l : List ι) (i : ι) : ι := l.getD ((l.idxOf i + 1) % l.length) i

/-- The label before `i` in the cyclic order given by `l`. -/
def cycPrev (l : List ι) (i : ι) : ι := l.getD ((l.idxOf i + l.length - 1) % l.length) i

/-- The labels other than `r` in the order in which they follow `r` in the cyclic order. -/
def labelsAfter (l : List ι) (r : ι) : List ι := (l.rotate (l.idxOf r)).tail

/-- A row read in one of the two directions: `true` is the direction of the row. -/
def dirRow (d : Bool) (l : List ι) : List ι := if d then l else l.reverse

/-- The number of pairs of consecutive entries of `l` with equal bits. -/
def eqCount (R : ι → Bool) : List ι → ℕ
  | i :: j :: l => (if R i = R j then 1 else 0) + eqCount R (j :: l)
  | _ => 0

/-- The balance system (53) for the cyclic orders `P` of `C_A` and `P'` of `C_B`:
`ψ_i + ψ_{prv_B i} = (-1)^{1 + R_i} (φ_i - φ_{prv_A i}) ≠ 0` with non-zero `φ_i`, `ψ_i`. -/
def IsBalance (P P' : List ι) (R : ι → Bool) (φ ψ : ι → ZMod 5) : Prop :=
  ∀ i ∈ P, φ i ≠ 0 ∧ ψ i ≠ 0 ∧ φ i ≠ φ (cycPrev P i) ∧
    ψ i + ψ (cycPrev P' i) = (if R i then 1 else -1) * (φ i - φ (cycPrev P i))

end Lists

/-! ## The all-negative form, positive runs, footprints -/

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- The bits of one of the two all-negative forms: switching at the vertices of `C_B` of odd
`β`-rank (counted from `0`) makes all edges of `C_B` negative, and the spoke `s_i` gets the
sign `-ρ_i (-1)^{rkB i}`. -/
def rawBit (i : ι) : Bool := decide (T.ρ i = 1) != decide (Odd (T.rkB i))

/-- The bits `R_i` of the all-negative form normalised by (52): their sum is congruent to `k`
modulo `2`, where `n = 2k + 1`. -/
def bitR (i : ι) : Bool :=
  T.rawBit i !=
    decide ((T.labels.filter fun a ↦ T.rawBit a = true).card % 2 ≠ (T.len / 2) % 2)

/-- The number `d_b` of breaks that join two labels of bit `b`. -/
noncomputable def breaksOfBit (b : Bool) : ℕ :=
  open Classical in
  ((Finset.range T.len).filter fun k ↦ T.IsBreakAt k ∧ ∀ i, T.β[k]? = some i → T.bitR i = b).card

/-- `P` is a positive run: the label set of a component of `C_B` minus the breaks. The labels
are those at the cyclic `β`-positions `s, …, s + ℓ - 1`. -/
def IsPosRun (P : Finset ι) : Prop :=
  ∃ s ℓ, s < T.len ∧ 1 ≤ ℓ ∧ ℓ ≤ T.len ∧ P = ((T.β.rotate s).take ℓ).toFinset ∧
    (∀ j, j + 1 < ℓ → ¬ T.IsBreakAt ((s + j) % T.len)) ∧
    T.IsBreakAt ((s + ℓ - 1) % T.len) ∧ T.IsBreakAt ((s + T.len - 1) % T.len)

/-- The breaks outside the footprint of `I`: neither of the two labels is in `I`. -/
noncomputable def outBreaks (I : Finset ι) : Finset ℕ :=
  open Classical in
  (Finset.range T.len).filter fun k ↦ T.IsBreakAt k ∧ (∀ i, T.β[k]? = some i → i ∉ I) ∧
    ∀ i, T.β[(k + 1) % T.len]? = some i → i ∉ I

/-- A primitive nontrivial common interval. -/
def IsPrimitiveCI (I : Finset ι) : Prop :=
  T.IsNontrivialCI I ∧ ∃ U, T.FrontForm I U ∧ (U.restrict I).IsPrimitive

end Strip

/-! ## Test graphs -/

/-- The vertices of test graphs. All of them except `z` are indexed by labels. -/
inductive TV (ι : Type) where
  | u (i : ι) : TV ι
  | v (i : ι) : TV ι
  | w (i : ι) : TV ι
  | z : TV ι
  deriving DecidableEq

/-- A test graph with its prescribed bits. `A` is the `A`-path, `E` and `F` are the `B`-paths.
A graph of the first kind has `hasZ = false`, `F = []` and the single `B`-path `E`; a graph of the
second kind has `hasZ = true`. The bits `a, a'`, `e, e'`, `f, f'` belong to the first and the last
end of `A`, `E`, `F`. In the second kind the ends of `A` have no prescribed bits; there `a` and
`a'` are not used by `ends`, and the tests have `a = a' = true`, which are the first and the last
entry of the shortened sequence in Lemma 9.11 (e). -/
structure TestGraph (ι : Type) where
  A : List ι
  E : List ι
  F : List ι
  t : ι → Bool
  hasZ : Bool
  a : Bool
  a' : Bool
  e : Bool
  e' : Bool
  f : Bool
  f' : Bool

/-- The two ends of the path `l` with their bits, each given by the vertex that carries it. -/
def endPair {ι : Type} (mk : ι → TV ι) (l : List ι) (g g' : Bool) : List (TV ι × Bool) :=
  match l.head?, l.getLast? with
  | some i, some i' => [(mk i, g), (mk i', g')]
  | _, _ => []

namespace TestGraph

variable {ι : Type} [DecidableEq ι] (Θ : TestGraph ι)

/-- The vertex set. -/
def verts : Finset (TV ι) :=
  Θ.A.toFinset.image .u ∪ Θ.A.toFinset.image .v ∪
    (Θ.A.toFinset.filter fun i ↦ Θ.t i = true).image .w ∪ (if Θ.hasZ then {.z} else ∅)

/-- `i'` follows `i` in the list `l`. -/
def Consec (l : List ι) (i i' : ι) : Prop := ∃ j, l[j]? = some i ∧ l[j + 1]? = some i'

/-- The weight of the edge between two vertices, in one of the two directions: `1` for the edges
of the paths and the edges at `z`, `2` for the edges of the spoke paths, `0` if there is no
edge or the edge is listed in the other direction. -/
noncomputable def arcW : TV ι → TV ι → ℕ
  | .u i, .u i' => open Classical in if Consec Θ.A i i' then 1 else 0
  | .v i, .v i' => open Classical in if Consec Θ.E i i' ∨ Consec Θ.F i i' then 1 else 0
  | .u i, .v i' => if i = i' ∧ i ∈ Θ.A ∧ Θ.t i = false then 2 else 0
  | .u i, .w i' => if i = i' ∧ i ∈ Θ.A ∧ Θ.t i = true then 2 else 0
  | .w i, .v i' => if i = i' ∧ i ∈ Θ.A ∧ Θ.t i = true then 2 else 0
  | .z, .u i => if Θ.hasZ = true ∧ (Θ.A.head? = some i ∨ Θ.A.getLast? = some i) then 1 else 0
  | _, _ => 0

/-- Adjacency in `Θ`. -/
def Adj (x y : TV ι) : Prop := 0 < Θ.arcW x y ∨ 0 < Θ.arcW y x

/-- The ends with prescribed bits: the vertices that carry them, with the bits. -/
def ends : List (TV ι × Bool) :=
  (if Θ.hasZ then [] else endPair .u Θ.A Θ.a Θ.a') ++ endPair .v Θ.E Θ.e Θ.e' ++
    endPair .v Θ.F Θ.f Θ.f'

/-- The vertices that carry the `1`-ends, with repetitions. -/
def ones : List (TV ι) := (Θ.ends.filter fun x ↦ x.2).map Prod.fst

/-- The set `Q` of the vertices that carry a `1`-end. -/
def Q : Finset (TV ι) := Θ.ones.toFinset

/-- Some vertex carries two `1`-ends. -/
def Conflict : Prop := ¬ Θ.ones.Nodup

/-- `f` is a perfect matching of `Θ - Q`. -/
def IsPM (f : TV ι → TV ι) : Prop :=
  ∀ x ∈ Θ.verts \ Θ.Q, f x ∈ Θ.verts \ Θ.Q ∧ Θ.Adj x (f x) ∧ f (f x) = x

/-- `Θ - Q` has a perfect matching. -/
def HasPM : Prop := ∃ f, Θ.IsPM f

/-- The test succeeds. -/
def Succeeds : Prop := ¬ Θ.Conflict ∧ Θ.HasPM

/-! ### The bits of a matching -/

/-- The bit `c_j`, `0 ≤ j ≤ ℓ`, on a path: `g` and `g'` at the ends, and otherwise `1` if and
only if the edge between the vertices at the positions `j - 1` and `j` is in the matching. (The
values of `f` on `Q` have no meaning, hence the condition `∉ Q`.) -/
def pathBit (f : TV ι → TV ι) (mk : ι → TV ι) (l : List ι) (g g' : Bool) (j : ℕ) : Bool :=
  if j = 0 then g else if j = l.length then g' else
    match l[j - 1]?, l[j]? with
    | some i, some i' => decide (mk i ∉ Θ.Q ∧ f (mk i) = mk i')
    | _, _ => false

/-- The bits on the `A`-path. -/
def bitA (f : TV ι → TV ι) : ℕ → Bool :=
  Θ.pathBit f .u Θ.A
    (if Θ.hasZ then Θ.A.head?.any fun i ↦ decide (f .z = .u i) else Θ.a)
    (if Θ.hasZ then Θ.A.getLast?.any fun i ↦ decide (f .z = .u i) else Θ.a')

/-- The bits on the `B`-path `E`. -/
def bitE (f : TV ι → TV ι) : ℕ → Bool := Θ.pathBit f .v Θ.E Θ.e Θ.e'

/-- The bits on the `B`-path `F`. -/
def bitF (f : TV ι → TV ι) : ℕ → Bool := Θ.pathBit f .v Θ.F Θ.f Θ.f'

/-! ### Conditions satisfied by all tests -/

/-- The shape of a test graph. -/
structure Valid : Prop where
  nodup : Θ.A.Nodup
  perm : (Θ.E ++ Θ.F).Perm Θ.A
  two : 2 ≤ Θ.A.length
  E_ne : Θ.E ≠ []
  F_nil : Θ.hasZ = false → Θ.F = []
  F_ne : Θ.hasZ = true → Θ.F ≠ [] ∧ 3 ≤ Θ.A.length

/-- The parity conditions satisfied by the tests, uniformly for both kinds. -/
structure Good : Prop extends Θ.Valid where
  a_true : Θ.a = true
  oddA : Odd (Θ.A.length + Θ.a.toNat + Θ.a'.toNat)
  evenE : Even (Θ.E.length + Θ.e.toNat + Θ.e'.toNat)
  oddF : Θ.hasZ = true → Odd (Θ.F.length + Θ.f.toNat + Θ.f'.toNat)
  oddT : Odd (Θ.A.toFinset.filter fun i ↦ Θ.t i = true).card
  ones_length : Θ.ones.length = if Θ.hasZ then 2 else 3

/-! ### Weights, costs, components -/

/-- `w(S)`: the weight of the edges with both ends in `S`. -/
noncomputable def wIn (S : Finset (TV ι)) : ℕ := ∑ x ∈ S, ∑ y ∈ S, Θ.arcW x y

/-- The number of ends with a prescribed bit that are carried by vertices of `S`. -/
def endsIn (S : Finset (TV ι)) : ℕ := (Θ.ends.filter fun x ↦ decide (x.1 ∈ S)).length

/-- `a(S)`: the number of `0`-ends carried by vertices of `S`. -/
def zerosIn (S : Finset (TV ι)) : ℕ := (Θ.ends.filter fun x ↦ !x.2 && decide (x.1 ∈ S)).length

/-- The cost `c(K)`: the weight of the boundary of `K` plus the number of ends with a prescribed
bit carried by `K`. -/
noncomputable def cost (K : Finset (TV ι)) : ℕ :=
  ∑ x ∈ K, ∑ y ∈ Θ.verts \ K, (Θ.arcW x y + Θ.arcW y x) + Θ.endsIn K

/-- `K` is (the vertex set of) a component of `Θ - S`. -/
def IsComp (S K : Finset (TV ι)) : Prop :=
  K.Nonempty ∧ K ⊆ Θ.verts \ S ∧ (∀ x ∈ K, ∀ y ∈ Θ.verts \ S, Θ.Adj x y → y ∈ K) ∧
    ∀ L ⊆ K, L.Nonempty → (∀ x ∈ L, ∀ y ∈ K, Θ.Adj x y → y ∈ L) → L = K

/-- The components of `Θ - S`. -/
noncomputable def comps (S : Finset (TV ι)) : Finset (Finset (TV ι)) :=
  open Classical in (Θ.verts \ S).powerset.filter fun K ↦ Θ.IsComp S K

/-- The number of neighbours of `x` in `K`. -/
noncomputable def degIn (K : Finset (TV ι)) (x : TV ι) : ℕ :=
  open Classical in (K.filter fun y ↦ Θ.Adj x y).card

/-- `K` contains the circuit `Z` formed by the `A`-path and `z`. -/
def ContainsZ (K : Finset (TV ι)) : Prop := .z ∈ K ∧ ∀ i ∈ Θ.A, .u i ∈ K

/-! ### Runs -/

/-- The number of runs of `K` on a path: the number of positions where a run begins. -/
def numRuns (mk : ι → TV ι) (l : List ι) (K : Finset (TV ι)) : ℕ :=
  ((Finset.range l.length).filter fun j ↦
    (∃ i ∈ l[j]?, mk i ∈ K) ∧ (j = 0 ∨ ∃ i ∈ l[j - 1]?, mk i ∉ K)).card

/-- The number of `A`-runs of `K`: runs on the `A`-path if `z` is absent, and runs on the circuit
`Z` if `z` is present and `K` does not contain `Z`. (It is `0` if `K` contains `Z`.) -/
def numRunsA (K : Finset (TV ι)) : ℕ :=
  ((Finset.range Θ.A.length).filter fun j ↦
    (∃ i ∈ Θ.A[j]?, TV.u i ∈ K) ∧
      ((j = 0 ∧ TV.z ∉ K) ∨ (j ≠ 0 ∧ ∃ i ∈ Θ.A[j - 1]?, TV.u i ∉ K))).card +
  if TV.z ∈ K ∧ ∃ i ∈ Θ.A.getLast?, TV.u i ∉ K then 1 else 0

/-- The number of edges of spoke paths in the boundary of `K`. -/
def spokeCut (K : Finset (TV ι)) : ℕ :=
  ∑ i ∈ Θ.A.toFinset,
    if Θ.t i then (if (TV.u i ∈ K ↔ TV.w i ∈ K) then 0 else 1) +
        (if (TV.w i ∈ K ↔ TV.v i ∈ K) then 0 else 1)
    else if (TV.u i ∈ K ↔ TV.v i ∈ K) then 0 else 1

/-- `K` has no vertex on the path. -/
def NoRun (mk : ι → TV ι) (l : List ι) (K : Finset (TV ι)) : Prop := ∀ i ∈ l, mk i ∉ K

/-- `K` has exactly one run on the path; it occupies the positions `p, …, p + ℓ - 1`. -/
def OneRun (mk : ι → TV ι) (l : List ι) (K : Finset (TV ι)) (p ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ p + ℓ ≤ l.length ∧ ∀ j i, l[j]? = some i → (mk i ∈ K ↔ p ≤ j ∧ j < p + ℓ)

/-- `K` has exactly two runs on the path; they occupy the positions `p, …, p + ℓ - 1` and
`p', …, p' + ℓ' - 1`, where `p + ℓ < p'`. -/
def TwoRuns (mk : ι → TV ι) (l : List ι) (K : Finset (TV ι)) (p ℓ p' ℓ' : ℕ) : Prop :=
  1 ≤ ℓ ∧ p + ℓ < p' ∧ 1 ≤ ℓ' ∧ p' + ℓ' ≤ l.length ∧
    ∀ j i, l[j]? = some i → (mk i ∈ K ↔ (p ≤ j ∧ j < p + ℓ) ∨ (p' ≤ j ∧ j < p' + ℓ'))

/-- The labels of the runs on the `A`-path are those of the runs on the `B`-paths, and `K`
contains the whole spoke path of each of them. -/
def FullSpokes (K : Finset (TV ι)) : Prop :=
  ∀ i ∈ Θ.A, (TV.u i ∈ K ↔ TV.v i ∈ K) ∧ (Θ.t i = true → (TV.w i ∈ K ↔ TV.u i ∈ K))

/-- The shape of `K` in Lemma 9.12 (a), `z ∈ K`: outside `K` are the positions `p, …, q - 1` of
the `A`-path; the only `B`-run is an even run on `E`. -/
def ShapeZ (K : Finset (TV ι)) (p q k ℓ : ℕ) : Prop :=
  1 ≤ p ∧ p < q ∧ q < Θ.A.length ∧
    (∀ j i, Θ.A[j]? = some i → (TV.u i ∈ K ↔ j < p ∨ q ≤ j)) ∧
    OneRun .v Θ.E K k ℓ ∧ Even ℓ ∧ NoRun .v Θ.F K ∧ Θ.FullSpokes K

/-- Lemma 9.12 (b), two runs: one odd `A`-run, one even `B`-run on `E`; `h` is the only label in
exactly one of the two label sets. -/
def ShapeTwo (K : Finset (TV ι)) (p ℓ k ℓ' : ℕ) (h : ι) : Prop :=
  OneRun .u Θ.A K p ℓ ∧ Odd ℓ ∧ OneRun .v Θ.E K k ℓ' ∧ Even ℓ' ∧ NoRun .v Θ.F K ∧
    h ∈ Θ.A ∧ (TV.u h ∈ K ↔ TV.v h ∉ K) ∧
    (∀ i ∈ Θ.A, i ≠ h → (TV.u i ∈ K ↔ TV.v i ∈ K)) ∧
    ∀ i ∈ Θ.A, Θ.t i = true → TV.u i ∈ K → TV.v i ∈ K → TV.w i ∈ K

/-- Lemma 9.12 (b), three runs with one `A`-run: it is odd, and there are an even `B`-run on `E`
and an odd `B`-run on `E` or on `F`. -/
def ShapeBB (K : Finset (TV ι)) (p ℓ : ℕ) : Prop :=
  OneRun .u Θ.A K p ℓ ∧ Odd ℓ ∧ Θ.FullSpokes K ∧
    ((∃ k m k' m', TwoRuns .v Θ.E K k m k' m' ∧ (Even m ↔ Odd m') ∧ NoRun .v Θ.F K) ∨
      ∃ k m k' m', OneRun .v Θ.E K k m ∧ Even m ∧ OneRun .v Θ.F K k' m' ∧ Odd m')

/-- Lemma 9.12 (b), three runs with two `A`-runs: their sizes have the same parity, and the only
`B`-run is an even run on `E`. -/
def ShapeAA (K : Finset (TV ι)) (p ℓ p' ℓ' k m : ℕ) : Prop :=
  TwoRuns .u Θ.A K p ℓ p' ℓ' ∧ (Even ℓ ↔ Even ℓ') ∧ OneRun .v Θ.E K k m ∧ Even m ∧
    NoRun .v Θ.F K ∧ Θ.FullSpokes K

/-! ### The conclusion of Lemma 9.11 -/

/-- Lemma 9.11 (e) for one path: consecutive entries of the shortened sequence are different,
that is, two consecutive vertices of the path both lie in `K` (and then in the same run), or
exactly one of them lies in `S`; the first and the last entry are `g` and `g'`. -/
def AltPath (mk : ι → TV ι) (l : List ι) (S K : Finset (TV ι)) (g g' : Bool) : Prop :=
  (∀ j i i', l[j]? = some i → l[j + 1]? = some i' →
    (mk i ∈ K ∧ mk i' ∈ K) ∨ (mk i ∈ S ↔ mk i' ∉ S)) ∧
  (∀ i, l.head? = some i → (mk i ∈ S ↔ g = true)) ∧
  ∀ i, l.getLast? = some i → (mk i ∈ S ↔ g' = true)

/-- The properties (a)–(e) of Lemma 9.11 for the set `S` and the component `K` of `Θ - S`. -/
structure Barrier (S K : Finset (TV ι)) : Prop where
  sub : S ⊆ Θ.verts
  Q_sub : Θ.Q ⊆ S
  z_notMem : TV.z ∉ S
  zeros : Θ.zerosIn S = 0
  inner : ∀ x ∈ S, ∀ y ∈ S, ¬ Θ.Adj x y
  comp : Θ.IsComp S K
  big : 1 < K.card
  odd : Odd K.card
  single : ∀ L, Θ.IsComp S L → L ≠ K → L.card = 1
  deg : ∀ x ∈ K, 2 ≤ Θ.degIn K x
  hasU : ∃ i, TV.u i ∈ K
  hasV : ∃ i, TV.v i ∈ K
  notZ : ¬ Θ.ContainsZ K
  cost_z : TV.z ∈ K → Θ.cost K = 4
  cost_noz : TV.z ∉ K → Θ.cost K = 6
  z_comp : Θ.hasZ = true → TV.z ∉ K → Θ.IsComp S {TV.z} ∧
    (∀ i, Θ.A.head? = some i → TV.u i ∈ S) ∧ ∀ i, Θ.A.getLast? = some i → TV.u i ∈ S
  spoke : ∀ i ∈ Θ.A, TV.u i ∉ K → TV.v i ∉ K →
    ((TV.u i ∈ S ↔ TV.v i ∈ S) ↔ Θ.t i = true)
  altE : AltPath .v Θ.E S K Θ.e Θ.e'
  altF : AltPath .v Θ.F S K Θ.f Θ.f'
  altA : TV.z ∉ K → AltPath .u Θ.A S K Θ.a Θ.a'

end TestGraph

/-! ## The tests -/

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- **Definition 9.7.** The test at `r` in the direction `d` of `C_A`. -/
def testR (d : Bool) (r : ι) : TestGraph ι where
  A := labelsAfter (dirRow d T.α) r
  E := labelsAfter T.β r
  F := []
  t := fun i ↦
    decide (Odd ((labelsAfter (dirRow d T.α) r).idxOf i + 1 + (T.bitR i).toNat))
  hasZ := false
  a := true
  a' := false
  e := true
  e' := true
  f := false
  f' := false

/-- The inner labels of the path of `C_B` from `x` to `y` in the direction of `β`. -/
def arcFwd (x y : ι) : List ι := (labelsAfter T.β x).take ((labelsAfter T.β x).idxOf y)

/-- The inner labels of the other path of `C_B` from `x` to `y`, read from `x` to `y`. -/
def arcBwd (x y : ι) : List ι := ((labelsAfter T.β x).drop ((labelsAfter T.β x).idxOf y + 1)).reverse

/-- The path with the inner labels `arcFwd x y` has an odd number of breaks. -/
def fwdOdd (x y : ι) : Bool := decide (Odd (eqCount T.bitR (x :: T.arcFwd x y ++ [y])))

/-- The sequence `E`: the path of `C_B` from `x` to `y` through `E` has an odd number of breaks. -/
def arcE (x y : ι) : List ι := if T.fwdOdd x y then T.arcFwd x y else T.arcBwd x y

/-- The sequence `F`: the inner labels of the other path. -/
def arcF (x y : ι) : List ι := if T.fwdOdd x y then T.arcBwd x y else T.arcFwd x y

/-- **Definition 9.9.** The test at the edge `xy` of `C_A`, where `y` is the label after `x` in
the row `α`. Every edge of `C_A` is given by exactly one label `x`. -/
def testE (x : ι) : TestGraph ι where
  A := (labelsAfter T.α x).tail
  E := T.arcE x (cycNext T.α x)
  F := T.arcF x (cycNext T.α x)
  t := fun i ↦ decide (Odd ((labelsAfter T.α x).tail.idxOf i + 1 + (T.bitR i).toNat +
    if i ∈ T.arcF x (cycNext T.α x) then 1 else 0))
  hasZ := true
  a := true
  a' := true
  e := T.bitR x
  e' := T.bitR (cycNext T.α x)
  f := !T.bitR x
  f' := !T.bitR (cycNext T.α x)

/-- The labels `r` whose two tests are tests of `(G, σ)`. -/
def TestLabel (r : ι) : Prop :=
  r ∈ T.α ∧ T.bitR r = true ∧
    (5 ≤ T.breaks ∨ (T.breaks = 3 ∧ ∃ s, T.BAdj r s ∧ T.bitR s = true))

/-- The tests of `(G, σ)`. -/
def IsTest (Θ : TestGraph ι) : Prop :=
  (∃ d r, T.TestLabel r ∧ Θ = T.testR d r) ∨ ∃ x ∈ T.α, 5 ≤ T.breaks ∧ Θ = T.testE x

end Strip

end SignedPermutationSnarks
end GraphPuzzles
