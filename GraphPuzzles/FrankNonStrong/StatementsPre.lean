module

public import GraphPuzzles.FrankNonStrong.Shared

@[expose] public section

/-!
# Frank number of non-strong snarks: the statements of Section 2

Orientations, cuts and colourings (`sec:pre` of *Graph Puzzles IV.10*), the Kempe toolkit, readings
of a circuit, and the transfer of the census. Lemmas 2.1, 2.3, 2.4(i) and 2.9 are the theorems
`deletable`, `cyclicExit`, `forestCut` and `weights` of `FrankPermutation/Main.lean`, Definition 2.2
is `PassesLocal`.

The divergence of a vertex set `S` is the sum of `divergence G h v` over `v ∈ S`, as the paper shows
before Lemma 2.5. The orientation given by `h` is `orientationOf h`.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-! ### Cuts and signed assignments -/

/-- **Lemma 2.4(ii)** (`pre:cuts`). In a snark every cut of a nonempty proper set has size at least
three, with equality only if one shore is a single vertex; the snark is 3-edge-connected, and it
stays connected when an edge is deleted (a 2-colouring constant along all edges but `e` is
constant). -/
def CutsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G →
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      3 ≤ cutCard G S ∧ (cutCard G S = 3 → S.card = 1 ∨ Sᶜ.card = 1)) ∧
    IsThreeEdgeConnected G ∧
    ∀ (e : E) (c : V → Bool), (∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1)) → ∀ a b, c a = c b

/-- **Lemma 2.5** (`pre:strong`). (i) A nowhere-zero circulation on a connected graph gives a strong
orientation. The second part is (i) for the spanning subgraph of the edges with nonzero value, which
is how the paper applies (i) to `G - uv`: if this subgraph is connected, its orientation is strong.
(ii) A nowhere-zero assignment on a snark with `|div(S)| ≤ 2` for all `S` gives a strong
orientation. -/
def StrongStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (h : E → ℤ),
    (G.IsConnected → (∀ e, h e ≠ 0) → (∀ v, divergence G h v = 0) →
      IsStrong G (orientationOf h)) ∧
    ((∀ c : V → Bool, (∀ f, h f ≠ 0 → c (G.endAt f 0) = c (G.endAt f 1)) → ∀ a b, c a = c b) →
      (∀ v, divergence G h v = 0) → ∀ a b, Reaches G (orientationOf h) {e | h e = 0} a b) ∧
    (IsSnark G → (∀ e, h e ≠ 0) → (∀ S : Finset V, |∑ v ∈ S, divergence G h v| ≤ 2) →
      IsStrong G (orientationOf h))

/-- **Lemma 2.6** (`pre:weight`). Let the arc of `e` be the sole exit of `S`. The other edges of the
cut enter `S`, that is, they are exits of the complement; their total weight, the weight
`outWeight G h Sᶜ` leaving the complement, is `w - div(S)`; and `d(S) ≤ 1 + w - div(S)`. -/
def WeightStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (h : E → ℤ), (∀ e, h e ≠ 0) → ∀ (e : E) (S : Finset V),
    IsOnlyExit G (orientationOf h) S e →
      (∀ f, Crosses G S f → f ≠ e → IsExit G (orientationOf h) Sᶜ f) ∧
      outWeight G h Sᶜ = |h e| - ∑ v ∈ S, divergence G h v ∧
      (cutCard G S : ℤ) ≤ 1 + |h e| - ∑ v ∈ S, divergence G h v

/-- **Lemma 2.7** (`pre:unit`). Deletability from a lower bound for the divergences of the sets that
contain the tail and avoid the head. The two cases named "in particular" are `k = 5` with `|h e| =
1` and with `|h e| = 2`. -/
def UnitStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (k : ℕ), IsSnark G → 4 ≤ k → NoCyclicCutBelow G k →
    ∀ h : E → ℤ, (∀ e, h e ≠ 0) → IsStrong G (orientationOf h) →
    ∀ e, PassesLocal G (orientationOf h) e →
      (∀ S : Finset V, tail G (orientationOf h) e ∈ S → head G (orientationOf h) e ∉ S →
        |h e| + 2 - (k : ℤ) ≤ ∑ v ∈ S, divergence G h v) →
      IsDeletable G (orientationOf h) e

/-- **Lemma 2.8** (`pre:zero`). A unit arc of a nowhere-zero assignment on a cubic graph passes the
local test at its tail and at its head, if the divergence there is zero. The same proposition as
`UnitLocalStatement` of IV.9. -/
def ZeroStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (h : E → ℤ), (∀ v, G.degree v = 3) → (∀ e, h e ≠ 0) →
    ∀ e, |h e| = 1 →
      (divergence G h (tail G (orientationOf h) e) = 0 →
        ∃ f, f ≠ e ∧ tail G (orientationOf h) f = tail G (orientationOf h) e) ∧
      (divergence G h (head G (orientationOf h) e) = 0 →
        ∃ f, f ≠ e ∧ head G (orientationOf h) f = head G (orientationOf h) e)

/-! ### Elementary facts on snarks -/

/-- **Elementary facts on snarks**, used without proof in the paper: the order is even and not zero;
there is no bridge; `IsSnark` is equivalent to `IsProperSnark`; the edges at the ends of an edge
`uv` are `uv` and two others at each end; a vertex set that contains a circuit has at least as many
vertices as the girth; a nonempty set `S` without a circuit has at most `d(S) - 2` vertices (Section
5, "Conventions"); a circuit through all vertices but `w` is a rim, and a rim is a central pair. -/
def SnarkBasicStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (IsSnark G ↔ G.IsProperSnark) ∧ (IsSnark G →
    Even (Fintype.card V) ∧ Nonempty V ∧ G.IsBridgeless ∧
    (∀ e u v, G.Joins e u v → ∃ (p q r s : V) (eP eQ eR eS : E),
      EdgeNbhd G e u v p q r s eP eQ eR eS ∧
      (∀ f, AtVertex G f u ↔ f = e ∨ f = eP ∨ f = eQ) ∧
      ∀ f, AtVertex G f v ↔ f = e ∨ f = eR ∨ f = eS) ∧
    (∀ g, GirthAtLeast G g → ∀ S : Finset V, HasCycle G S → g ≤ S.card) ∧
    (∀ S : Finset V, S.Nonempty → ¬ HasCycle G S → S.card + 2 ≤ cutCard G S) ∧
    (∀ w, HasCircuitOn G (Finset.univ.erase w) ↔ ∃ C, IsRim G w C) ∧
    ∀ w C, IsRim G w C → IsCentralPair G w C (Finset.univ.erase w))

/-- **Readings of a circuit** (the words "mark", "reading direction" and "rank" of Sections 4 and
5). Let `R` be the vertex set of a circuit of `Φ`. It has a reading from every vertex in both
directions; a reading takes different values at ranks that are different modulo `R.card`; a shift is
a reading (another mark), and so is the reversal (the other direction); two readings with the same
mark are equal or reversals of each other; and every edge of `Φ` at `r i` leads to `r (i + 1)` or to
`r (i - 1)`. -/
def ReadingStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (Φ : Finset E) (R : Finset V), G.IsSimple → R ∈ comps G Φ →
    (∀ v ∈ R, G.degreeIn Φ v = 2) →
    3 ≤ R.card ∧
    (∀ m ∈ R, ∀ e ∈ Φ, ∀ x, G.Joins e m x → ∃ r, IsReading G Φ R r ∧ r 0 = m ∧ r 1 = x) ∧
    ∀ r, IsReading G Φ R r →
      (∀ i j, r i = r j ↔ i % R.card = j % R.card) ∧
      (∀ s, IsReading G Φ R fun i ↦ r (i + s)) ∧
      IsReading G Φ R (fun i ↦ r (R.card - i % R.card)) ∧
      (∀ r', IsReading G Φ R r' → r' 0 = r 0 →
        r' = r ∨ r' = fun i ↦ r (R.card - i % R.card)) ∧
      ∀ i, ∀ e ∈ Φ, ∀ x, G.Joins e (r i) x → x = r (i + 1) ∨ x = r (i + (R.card - 1))

/-! ### Colourings with terminals and Kempe switches -/

/-- **Text before Lemma 2.10.** For the vertex set `S = V \ W` of a cubic graph: every colouring of
the graph `G[S] = G - W` extends to a colouring with terminals, and conversely a colouring with
terminals restricts to one of the graph. So `G - W` is 3-edge-colourable if and only if it has a
colouring. The set `S` may be empty. -/
def ColourRestrictStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (S : Finset V), (∀ v, G.degree v = 3) → G.IsSimple →
    (∀ c' : {e : E // Inside G S e} → Fin 3, IsEdgeColouring (Conn.sub G S) c' →
      ∃ c, IsShoreColouring G S c ∧ ∀ e, c e.1 = c' e) ∧
    (∀ c, IsShoreColouring G S c → IsEdgeColouring (Conn.sub G S) fun e ↦ c e.1) ∧
    (IsColourable (Conn.sub G S) ↔ ∃ c, IsShoreColouring G S c)

/-- **Lemma 2.10** (`pre:parity`). The terminals of `S` are the edges of `ports G S`. -/
def ParityStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3), (∀ v, G.degree v = 3) → G.IsSimple →
    IsShoreColouring G S c → ∀ a, ((ports G S).filter fun e ↦ c e = a).card % 2 = S.card % 2

/-- **Text after Lemma 2.10: Kempe paths and switches.** For two colours `a ≠ b` of a colouring of
`S`: (1) being on one `ab`-path or `ab`-circuit is symmetric (it is reflexive and transitive by
definition); (2) the path from a terminal of colour `a` or `b` ends at exactly one other terminal;
(3) switching the path or circuit of `e` gives a colouring; (4) the `ab`-paths and `ab`-circuits are
the same after the switch, and switching twice gives the original colouring; (5) if the path of the
terminal `e` ends at `f`, the switch changes the colours of the terminals `e` and `f` and of no
other terminal. A path may consist of one vertex and two terminals. -/
def KempeStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3),
    (∀ v, G.degree v = 3) → G.IsSimple → IsShoreColouring G S c → a ≠ b →
    (∀ e f, SameKempe G S c a b e f → SameKempe G S c a b f e) ∧
    (∀ e ∈ ports G S, (c e = a ∨ c e = b) →
      ∃! f, f ∈ ports G S ∧ f ≠ e ∧ SameKempe G S c a b e f) ∧
    ∀ e, IsShoreColouring G S (switchAt G S c a b e) ∧
      (∀ f g, SameKempe G S (switchAt G S c a b e) a b f g ↔ SameKempe G S c a b f g) ∧
      switchAt G S (switchAt G S c a b e) a b e = c ∧
      ∀ f, e ∈ ports G S → f ∈ ports G S → f ≠ e → SameKempe G S c a b e f →
        switchAt G S c a b e e = Equiv.swap a b (c e) ∧
        switchAt G S c a b e f = Equiv.swap a b (c f) ∧
        ∀ g ∈ ports G S, g ≠ e → g ≠ f → switchAt G S c a b e g = c g

open Classical in
/-- **Directions of paths and circuits of two colours** ("direct the circuits cyclically", "direct
the path from `r` to `s`"). (1) Directions exist, with prescribed directions `s e` of one edge `e`
in each of several different components; (2) one component can be reversed; (3) on a component the
direction is determined by one edge; (4) if a path joins the terminals `e` and `f`, it enters `S` at
one of them and leaves `S` at the other. -/
def KempeDirectStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3),
    (∀ v, G.degree v = 3) → G.IsSimple → IsShoreColouring G S c → a ≠ b →
    (∀ (A : Finset E) (s : E → ℤ), (∀ e ∈ A, Meets G S e ∧ (c e = a ∨ c e = b)) →
      (∀ e ∈ A, ∀ f ∈ A, SameKempe G S c a b e f → e = f) → (∀ e ∈ A, s e = 1 ∨ s e = -1) →
      ∃ U, Directs G S c a b U ∧ ∀ e ∈ A, U e = s e) ∧
    ∀ U, Directs G S c a b U →
      (∀ e, Directs G S c a b fun f ↦ if SameKempe G S c a b e f then -U f else U f) ∧
      (∀ U', Directs G S c a b U' → ∀ e f, SameKempe G S c a b e f → U' e = U e → U' f = U f) ∧
      ∀ e ∈ ports G S, ∀ f ∈ ports G S, e ≠ f → (c e = a ∨ c e = b) → SameKempe G S c a b e f →
        valueAt G U e (innerEnd G S e) = -valueAt G U f (innerEnd G S f)

/-- **Lemma 2.11** (`pre:critical`). For an edge `e = uv` of a snark with the neighbours `p, q` of
`u` and `r, s` of `v`; the four edges to them are the terminals of `S = V \ {u, v}`. Part (i) is
stated for all snarks. For (iii): `A` is the colour of `p` and `q`, `B` is any other colour. In (iv)
`X` and `Y` are any two different colours. -/
def CriticalEdgeStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G →
    ∀ (e : E) (u v p q r s : V) (eP eQ eR eS : E), EdgeNbhd G e u v p q r s eP eQ eR eS →
    ([u, v, p, q, r, s].Nodup ∧ [e, eP, eQ, eR, eS].Nodup ∧
      ports G ({u, v} : Finset V)ᶜ = {eP, eQ, eR, eS}) ∧
    (IsCriticalEdge G e →
      (∀ c, IsShoreColouring G ({u, v} : Finset V)ᶜ c →
        c eP = c eQ ∧ c eR = c eS ∧
        (∀ b, b ≠ c eP → SameKempe G ({u, v} : Finset V)ᶜ c (c eP) b eP eQ) ∧
        ∀ b, b ≠ c eR → SameKempe G ({u, v} : Finset V)ᶜ c (c eR) b eR eS) ∧
      ∀ X Y : Fin 3, X ≠ Y →
        (∃ c, IsShoreColouring G ({u, v} : Finset V)ᶜ c ∧
          c eP = X ∧ c eQ = X ∧ c eR = X ∧ c eS = X) ∧
        ∃ c, IsShoreColouring G ({u, v} : Finset V)ᶜ c ∧
          c eP = X ∧ c eQ = X ∧ c eR = Y ∧ c eS = Y)

/-! ### The census -/

/-- **Transfer of the census** (text before (2)). The hypothesis `GMRCensus` on graphs with vertex
set `Fin n` gives the same for all finite types: a snark with at most 36 vertices other than the
Petersen graph has Frank number two. -/
def CensusTransferStatement : Prop :=
  GMRCensus → ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → Fintype.card V ≤ 36 →
    ¬ Nonempty (EndpointIso G petersen) → FrankNumberEq G 2

/-- **(2)** (`nh:order`): a counterexample to Theorem 5.1 has at least 38 vertices. Its proof takes
`GMRCensus` as a hypothesis. -/
def OrderStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsCounterexample G → 38 ≤ Fintype.card V

end FrankNonStrong
end GraphPuzzles
