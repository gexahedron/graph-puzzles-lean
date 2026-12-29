module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# Signed permutation snarks: moving three negative edges (Section 11), definitions

A strip `T` of odd length `n` with the signs `ε_A = 1`, `ε_B = -1` stands for the signed display.
The signed graph `H` of the paper has the label set as its vertex set. Its edges are the pairs
`(b, i) : Bool × ι` with `i` a label: `(false, i)` is the `A`-edge and `(true, i)` the `B`-edge from
`i` to the next label of the row. A signature obtained from `η` by switching is given by the bits
`γ : ι → Bool` of the switching.

* `Strip.S11neg γ e`: the edge `e` is negative after the switching `γ`; `S11marks`, `S11IsState`.
* `Strip.S11bd`, `S11Tight`, `S11Balanced`, `S11Conn`, runs (definitions of Section 10).
* `Strip.S11ShoreR d r X`, `Strip.S11ShoreE x X`: `X` is a shore of the test at `r` in the direction
  `d`, or of the test at the edge of `C_A` from `x` to the next label.
* `Strip.S11Geo`, `Strip.S11Base`: the standing facts of the section.
* `Strip.S11Bad`, `S11Side`: the situation in the proof of Lemma 11.5 (b).
* `Strip.S11Cycle`, `S11TwoStep`, `S11Forced`: the forced display. `S11seq`: the values `x_i`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-! ## The signed graph `H` -/

/-- Every test of `(G, σ)` fails. -/
def S11AllFail : Prop := ∀ Θ, T.IsTest Θ → ¬ Θ.Succeeds

/-- The row of a rim: `false` is `C_A`, `true` is `C_B`. -/
def S11row (b : Bool) : List ι := if b then T.β else T.α

/-- The next label along the rim `b`. -/
def S11nxt (b : Bool) (i : ι) : ι := cycNext (T.S11row b) i

/-- The previous label along the rim `b`. -/
def S11prv (b : Bool) (i : ι) : ι := cycPrev (T.S11row b) i

/-- The edges of `H`: `(b, i)` joins `i` to the next label along the rim `b`. -/
def S11edges : Finset (Bool × ι) := Finset.univ ×ˢ T.labels

/-- The edge `e` is an edge inside `X`. -/
def S11In (X : Finset ι) (e : Bool × ι) : Prop := e.2 ∈ X ∧ T.S11nxt e.1 e.2 ∈ X

instance (X : Finset ι) : DecidablePred (T.S11In X) := fun e ↦
  inferInstanceAs (Decidable (e.2 ∈ X ∧ T.S11nxt e.1 e.2 ∈ X))

/-- The boundary `∂X`. -/
def S11bd (X : Finset ι) : Finset (Bool × ι) :=
  T.S11edges.filter fun e ↦ ¬ (e.2 ∈ X ↔ T.S11nxt e.1 e.2 ∈ X)

/-- Adjacency in `H`. -/
def S11HAdj (i j : ι) : Prop := T.AAdj i j ∨ T.BAdj i j

/-- The neighbours of `v` in `X` along the rim `b`. -/
noncomputable def S11nbrsOn (b : Bool) (X : Finset ι) (v : ι) : Finset ι :=
  open Classical in X.filter fun j ↦ CycAdj (T.S11row b) v j

/-- The neighbours of `v` in `X`. -/
noncomputable def S11nbrs (X : Finset ι) (v : ι) : Finset ι :=
  open Classical in X.filter fun j ↦ T.S11HAdj v j

/-- `X` induces a connected subgraph of `H`. -/
def S11Conn (X : Finset ι) : Prop :=
  ∀ L ⊆ X, L.Nonempty → (∀ i ∈ L, ∀ j ∈ X, T.S11HAdj i j → j ∈ L) → L = X

/-- The number of `A`-runs (`b = false`) or `B`-runs (`b = true`) of a non-empty proper subset `X`
of the label set: the number of labels of `X` whose next label is not in `X`. -/
def S11numRuns (b : Bool) (X : Finset ι) : ℕ := (X.filter fun i ↦ T.S11nxt b i ∉ X).card

/-- The `ℓ` labels at the cyclic positions `s, …, s + ℓ - 1` of the rim `b`. -/
def S11arc (b : Bool) (s ℓ : ℕ) : Finset ι := (((T.S11row b).rotate s).take ℓ).toFinset

/-- The labels at the cyclic positions `s, …, s + ℓ - 1` of the rim `b` form a run of `X`. -/
def S11RunAt (b : Bool) (X : Finset ι) (s ℓ : ℕ) : Prop :=
  s < T.len ∧ 1 ≤ ℓ ∧ ℓ < T.len ∧ T.S11arc b s ℓ ⊆ X ∧
    (∀ i, (T.S11row b)[(s + ℓ) % T.len]? = some i → i ∉ X) ∧
    ∀ i, (T.S11row b)[(s + T.len - 1) % T.len]? = some i → i ∉ X

/-! ## Signatures and states -/

/-- The edge `e` is negative in the signature that arises from `η` by switching at the labels
`i` with `γ i = true`. In `η` the `A`-edges are positive, and a `B`-edge is negative if and only if
its labels have equal bits. -/
def S11neg (γ : ι → Bool) (e : Bool × ι) : Bool :=
  (e.1 && (T.bitR e.2 == T.bitR (T.S11nxt e.1 e.2))) != (γ e.2 != γ (T.S11nxt e.1 e.2))

/-- The negative edges after the switching `γ`. -/
def S11marks (γ : ι → Bool) : Finset (Bool × ι) := T.S11edges.filter fun e ↦ T.S11neg γ e = true

/-- The number of negative edges on the rim `b` after the switching `γ`. -/
def S11numNeg (b : Bool) (γ : ι → Bool) : ℕ := ((T.S11marks γ).filter fun e ↦ e.1 = b).card

/-- A state: exactly three negative edges. -/
def S11IsState (γ : ι → Bool) : Prop := (T.S11marks γ).card = 3

/-- The number of marked edges inside `X`. -/
def S11tIn (γ : ι → Bool) (X : Finset ι) : ℕ := ((T.S11marks γ).filter fun e ↦ T.S11In X e).card

/-- `c` is an end of a marked `A`-edge. -/
def S11AMarkAt (γ : ι → Bool) (c : ι) : Prop :=
  T.S11neg γ (false, c) = true ∨ T.S11neg γ (false, T.S11prv false c) = true

/-! ## Tight and balanced sets, shores (Section 10) -/

/-- A tight set. -/
def S11Tight (X : Finset ι) : Prop :=
  X ⊆ T.labels ∧ 2 ≤ X.card ∧ X.card + 2 ≤ T.len ∧ (T.S11bd X).card = 6

/-- `κ` gives bits for `X`: an edge inside `X` is negative in `η` if and only if its ends have
different values. -/
def S11BitsFor (X : Finset ι) (κ : ι → Bool) : Prop :=
  ∀ e ∈ T.S11edges, T.S11In X e →
    (T.S11neg (fun _ ↦ false) e = true ↔ κ e.2 ≠ κ (T.S11nxt e.1 e.2))

/-- A balanced set. -/
def S11Balanced (X : Finset ι) : Prop := ∃ κ, T.S11BitsFor X κ

/-- Some switching puts all negative edges inside `X`. -/
def S11PutsInside (X : Finset ι) : Prop :=
  ∃ γ : ι → Bool, ∀ e ∈ T.S11edges, T.S11neg γ e = true → T.S11In X e

/-- `X` is a shore of the test at `r` in the direction `d` of `C_A`. (The part of property (i) on
the `A`-run of `r` is not used in Section 11 and is omitted.) In `iii` the number of `r` in the
numbering `1, …, n` that starts at `v` is the position plus `1`. -/
structure S11ShoreR (d : Bool) (r : ι) (X : Finset ι) : Prop where
  tight : T.S11Tight X
  balanced : T.S11Balanced X
  three : 3 ≤ X.card
  mem : r ∈ X
  mem_nxt : T.S11nxt true r ∈ X
  mem_prv : T.S11prv true r ∈ X
  mem_dir : cycNext (dirRow d T.α) r ∈ X
  ii : ¬ T.S11PutsInside X
  iii : ∀ v p, T.BAdj r v → T.bitR v = false → T.S11nbrsOn false X v = {p} →
    (T.S11nbrsOn true X v).card = 1 → ∀ d' : Bool, p = cycNext (dirRow d' T.α) v →
      (Even (((dirRow d' T.α).rotate ((dirRow d' T.α).idxOf v)).idxOf r) ↔ d' = d)

/-- `X` is a shore of the test at the edge of `C_A` from `x` to the next label. In `ii` the last
two clauses say that the two ends of this edge form an `A`-run of `X`. -/
structure S11ShoreE (x : ι) (X : Finset ι) : Prop where
  tight : T.S11Tight X
  balanced : T.S11Balanced X
  three : 3 ≤ X.card
  mem : x ∈ X
  mem_nxt : T.S11nxt false x ∈ X
  ii : T.S11PutsInside X → T.S11numRuns true X = 1 ∧ T.S11numRuns false X = 2 ∧
    T.S11prv false x ∉ X ∧ T.S11nxt false (T.S11nxt false x) ∉ X

/-! ## The standing facts -/

/-- The facts on `H` used in the section: `n ≥ 5` is odd, `D ≥ 5`, `H` is simple, and (S1), (S2),
(S3). -/
structure S11Geo : Prop where
  odd : Odd T.len
  five : 5 ≤ T.len
  breaks : 5 ≤ T.breaks
  simple : T.NoCommonAdj
  S1a : ∀ X ⊆ T.labels, X.Nonempty → X ≠ T.labels → 4 ≤ (T.S11bd X).card
  S1b : ∀ X ⊆ T.labels, 2 ≤ X.card → X.card + 2 ≤ T.len → 6 ≤ (T.S11bd X).card
  S2runs : ∀ X, T.S11Tight X → (T.S11numRuns false X = 1 ∧ T.S11numRuns true X = 2) ∨
    (T.S11numRuns false X = 2 ∧ T.S11numRuns true X = 1)
  S2conn : ∀ X, T.S11Tight X → T.S11Conn X
  S2deg : ∀ X, T.S11Tight X → 3 ≤ X.card → ∀ v ∈ X, 2 ≤ (T.S11nbrs X v).card
  S3 : ∀ X ⊆ T.labels, T.S11Conn X → ∀ κ κ', T.S11BitsFor X κ → T.S11BitsFor X κ' →
    (∀ i ∈ X, κ i = κ' i) ∨ ∀ i ∈ X, κ i ≠ κ' i

/-- The standing facts of the section when every test fails: every test has a shore. -/
structure S11Base : Prop extends T.S11Geo where
  shoreR : ∀ d, ∀ r ∈ T.α, T.bitR r = true → ∃ X, T.S11ShoreR d r X
  shoreE : ∀ x ∈ T.α, ∃ X, T.S11ShoreE x X

/-! ## Maximal sets (Lemma 11.4) -/

/-- A maximal set: a balanced tight set not properly contained in a balanced tight set. -/
def S11Max (M : Finset ι) : Prop :=
  T.S11Tight M ∧ T.S11Balanced M ∧ ∀ N, T.S11Tight N → T.S11Balanced N → M ⊆ N → N = M

/-- The assumption of Case 2. -/
def S11Case2 : Prop :=
  ∀ M N, T.S11Max M → T.S11Max N → M ≠ N → 2 ≤ (T.labels \ (M ∪ N)).card

/-- The number of edges of `H` between the disjoint sets `X` and `Y`. -/
def S11between (X Y : Finset ι) : ℕ :=
  (T.S11edges.filter fun e ↦
    (e.2 ∈ X ∧ T.S11nxt e.1 e.2 ∈ Y) ∨ (e.2 ∈ Y ∧ T.S11nxt e.1 e.2 ∈ X)).card

/-! ## The position of the marks (Lemma 11.5) -/

/-- The conclusion of Lemma 11.5: (a) the marked `A`-edges have no common end; (b) each end of the
marked `B`-edge is an end of a marked `A`-edge. -/
def S11Linked : Prop :=
  ∀ γ, T.S11IsState γ → ∀ i ∈ T.α,
    ¬ (T.S11neg γ (false, i) = true ∧ T.S11neg γ (false, T.S11nxt false i) = true) ∧
    (T.S11neg γ (true, i) = true → T.S11AMarkAt γ i ∧ T.S11AMarkAt γ (T.S11nxt true i))

/-- The situation in which (b) fails: `γ` is a state, `g` and `g'` are the marked `A`-edges from `a`
and from `a'` to the next label, `f = vd` is the marked `B`-edge, and `d` is not an end of a marked
`A`-edge. It is symmetric in `a` and `a'`. -/
structure S11Bad (γ : ι → Bool) (a a' v d : ι) : Prop where
  state : T.S11IsState γ
  a_mem : a ∈ T.α
  a'_mem : a' ∈ T.α
  ne : a ≠ a'
  mark_a : T.S11neg γ (false, a) = true
  mark_a' : T.S11neg γ (false, a') = true
  v_mem : v ∈ T.α
  d_mem : d ∈ T.α
  mark_f : (d = T.S11nxt true v ∧ T.S11neg γ (true, v) = true) ∨
    (v = T.S11nxt true d ∧ T.S11neg γ (true, d) = true)
  free : ¬ T.S11AMarkAt γ d

/-- `c` is an end of the `A`-edge from `a` to the next label. -/
def S11EndOf (a c : ι) : Prop := c = a ∨ c = T.S11nxt false a

/-- The properties of the set `S_g` attached to a shore of the test at `g` with three marked edges
inside: `S` consists of `d` and of the labels that follow `d` along `C_B` in the direction away
from `v`; exactly one end of `g` and one end of `g'` lie in `S`; the end of `g` has no neighbour
along `C_A` in `S`; the end of `g'` is different from `d`, has the same switching bit as `d`, and
has a neighbour along `C_A` in `S`. -/
structure S11Side (γ : ι → Bool) (a a' v d : ι) (S : Finset ι) : Prop where
  arc : ∃ (d' : Bool) (ℓ : ℕ), d = cycNext (dirRow d' T.β) v ∧ 1 ≤ ℓ ∧ ℓ < T.len ∧
    S = (((dirRow d' T.β).rotate ((dirRow d' T.β).idxOf d)).take ℓ).toFinset
  v_notMem : v ∉ S
  one : a ∈ S ↔ T.S11nxt false a ∉ S
  one' : a' ∈ S ↔ T.S11nxt false a' ∉ S
  isolated : ∀ c ∈ S, T.S11EndOf a c → ∀ j ∈ S, ¬ T.AAdj c j
  joined : ∀ c ∈ S, T.S11EndOf a' c → c ≠ d ∧ γ c = γ d ∧ ∃ j ∈ S, T.AAdj c j

/-- The ends of the `A`-edge from `a` to the next label are `v` and `p`. -/
def S11Ends (a v p : ι) : Prop :=
  (a = v ∧ T.S11nxt false a = p) ∨ (a = p ∧ T.S11nxt false a = v)

/-! ## The forced display (Lemma 11.6) -/

/-- The label two places after `i` along `C_B`. -/
def S11two (i : ι) : ι := T.S11nxt true (T.S11nxt true i)

/-- The sequence of states `η_0, η_1, …`; the marked `B`-edge of `γ j` starts at the label of
`β`-rank `j mod n`, and `γ (j + 1)` arises from `γ j` by switching at the other end of it. -/
structure S11Cycle (γ : ℕ → ι → Bool) : Prop where
  state : ∀ j, T.S11IsState (γ j)
  mark : ∀ j i, T.β[j % T.len]? = some i → T.S11neg (γ j) (true, i) = true
  step : ∀ j i, T.β[(j + 1) % T.len]? = some i → γ (j + 1) = Function.update (γ j) i (!γ j i)

/-- The `A`-edges are the pairs `{i, i + 2}` in the numbering along `C_B`. -/
def S11TwoStep : Prop :=
  (∀ i ∈ T.α, T.AAdj i (T.S11two i)) ∧
    ∀ i j, T.AAdj i j → j = T.S11two i ∨ i = T.S11two j

/-- The conclusion of Lemma 11.6. -/
structure S11Forced : Prop where
  two : T.S11TwoStep
  bits : ∀ i ∈ T.α, ∀ j ∈ T.α, T.bitR i = T.bitR j
  breaks : T.breaks = T.len

end Strip

/-! ## The flow -/

/-- The values `x_0, …, x_{n-1}`, `n ≥ 7`: `n mod 3` blocks `1, 2, 3, 4` followed by blocks
`1, 2, 3`. -/
def S11seq (n j : ℕ) : ZMod 5 :=
  if j < 4 * (n % 3) then ((1 + j % 4 : ℕ) : ZMod 5)
  else ((1 + (j - 4 * (n % 3)) % 3 : ℕ) : ZMod 5)

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- `φ_i = x_i`, where `i` is numbered by its `β`-rank. -/
def S11phi (i : ι) : ZMod 5 := S11seq T.len (T.rkB i)

/-- `ψ_i = (-1)^{1 + R_i} (x_i - x_{i-1})`. -/
def S11psi (i : ι) : ZMod 5 :=
  (if T.bitR i then 1 else -1) * (T.S11phi i - T.S11phi (T.S11prv true i))

end Strip

end SignedPermutationSnarks
end GraphPuzzles
