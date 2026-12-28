module

public import GraphPuzzles.PfaffianPermutation.Final

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: the results of the paper

*Graph Puzzles IV.8-preview: Pfaffian orientations of cycle permutation graphs*. The definitions
are in `Defs.lean`, the steps of the proof in the files `Statements*.lean`, and the proof is
assembled in `Main.lean` and `Final.lean`. The results are restated here, in the namespace
`GraphPuzzles.PfaffianPermutation.Claims`.

The paper is computer-assisted. Its computations are five closed Boolean terms of the
specification files `SearchSpec.lean` and `WinSpec*.lean`, which import nothing:

* `Search.checkA`, `Search.checkB` — the searches (a) and (b) of Section 4;
* `WinSpec.easy9a`, `WinSpec.easy13` — the windows of Lemma 5.2 for `H_{9a}` and `H_{13}`;
* `WinSpec.records` — the windows, records and rounds of Sections 6 and 9 for `H_{9b}`.

Compiled code evaluates each of them to `true`. That they are `true` is the hypothesis
`Computations`; it is the only hypothesis that is not in the paper's statements. The arguments of
the paper around the computations are proved.

Given `Computations`:

* Theorem 1.1 — `Claims.theorem_1_1`;
* Corollary 1.2 — `Claims.corollary_1_2`;
* Theorem 1.1 for the model graph and for arrangements — `Claims.theorem_1_1_model`,
  `Claims.theorem_1_1_arrangement`.

Given the computations of their sections:

* Proposition 4.1 — `Claims.proposition_4_1` (`Search.checkA`, `Search.checkB`);
* Lemma 5.2 — `Claims.lemma_5_2` (`WinSpec.easy9a`, `WinSpec.easy13`);
* Proposition 6.1 — `Claims.proposition_6_1` (`WinSpec.easy9a`, `WinSpec.easy13`,
  `WinSpec.records`).

Unconditional:

* Lemma 2.1 — `Claims.lemma_2_1`, `Claims.lemma_2_1_converse`, with
  `Claims.supports_are_matchings`;
* Lemma 2.2 — `Claims.lemma_2_2_i`, `Claims.lemma_2_2_ii`, `Claims.lemma_2_2_iii`,
  `Claims.lemma_2_2_iv`;
* Lemma 2.3 — `Claims.lemma_2_3`;
* Lemma 3.1 — `Claims.lemma_3_1`;
* Kotzig's theorem, used in Section 4 — `Claims.kotzig`;
* Lemma 5.1 — `Claims.lemma_5_1`;
* Lemma 7.1 — `Claims.lemma_7_1`;
* Lemma 8.1 — `Claims.lemma_8_1`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Claims

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

universe u v

/-! ### The theorem, given the five computations -/

/-- **Theorem 1.1**, given that the five computations of the paper give `true`. Let `G` be a
loopless cubic graph with a display `D`: two vertex-disjoint induced circuits covering the
vertices. If `G` is Pfaffian, then `G` has a Tait colouring: a colouring of the edges by three
colours in which two distinct edges with a common end have different colours.

`IsPfaffian G` says that for some orientation `o` of the edges and some numbering of the vertices
by `0, …, 2N - 1`, all perfect matchings have the same sign: for every perfect matching, listed as
`τ 0 → τ 1`, `τ 2 → τ 3`, … along the orientation, the permutation `τ` has the same sign. -/
theorem theorem_1_1 (h : Computations) {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hP : IsPfaffian G) :
    ∃ c : E → Fin 3, ∀ e e' : E, e ≠ e' → ∀ i j : Fin 2, G.endAt e i = G.endAt e' j →
      c e ≠ c e' :=
  mainOfComputations h G D h3 hl hP

/-- **Corollary 1.2**, given the five computations: a loopless cubic graph with a display and
without a Tait colouring is not Pfaffian. -/
theorem corollary_1_2 (h : Computations) {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hs : ¬ ∃ c : E → Fin 3, IsTait G c) : ¬ IsPfaffian G :=
  fun hP ↦ hs (mainOfComputations h G D h3 hl hP)

/-- Theorem 1.1 for the model graph `permGraph π` with rims of length `n ≥ 2`. -/
theorem theorem_1_1_model (h : Computations) (n : ℕ) (π : Equiv.Perm (Fin n)) (h2 : 2 ≤ n)
    (hP : IsPfaffian (permGraph π)) : ∃ col, Tait.IsColouring π col :=
  modelOfComputations h n π h2 hP

/-- Theorem 1.1 for arrangements: if `n` is odd and the sign rule holds, the graph of the
arrangement has a Tait colouring. -/
theorem theorem_1_1_arrangement (h : Computations) (n : ℕ) (π : Equiv.Perm (Fin n))
    (hn : n % 2 = 1) (h3 : 3 ≤ n) (hs : SignRule π) : ∃ col, Tait.IsColouring π col :=
  arrangementOfComputations h n π hn h3 hs

/-! ### Section 2 -/

/-- The supports of an arrangement are the sets of spokes of the perfect matchings. -/
theorem supports_are_matchings (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (S : Finset (Fin n)) :
    IsSupport π S ↔ ∃ M : Finset (PEdge n), (permGraph π).IsPerfectMatching M ∧ spokes M = S :=
  supportMatching n π hn h3 S

/-- **Lemma 2.1.** If the graph of an arrangement with rims of odd length is Pfaffian, the two
rims can be directed so that the sign rule holds: it holds for `π`, or after reversing the
direction of the rim `A` (`π * Fin.revPerm`), of the rim `B` (`Fin.revPerm * π`), or of both. -/
theorem lemma_2_1 (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (hP : IsPfaffian (permGraph π)) :
    SignRule π ∨ SignRule (π * Fin.revPerm) ∨ SignRule (Fin.revPerm * π) ∨
      SignRule (Fin.revPerm * π * Fin.revPerm) :=
  sign n π hn h3 hP

/-- **Lemma 2.1**, the last assertion: if the sign rule holds, the orientation that directs every
rim edge forwards and every spoke from `A` to `B` is Pfaffian. -/
theorem lemma_2_1_converse (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (hs : SignRule π) : IsPfaffianOrientation (permGraph π) fun _ ↦ false :=
  signConverse n π hn h3 hs

/-- **Lemma 2.2(i).** For a set `S` of labels of odd size, the number of edges of the agreement
graph on `S` has the parity of `|S| choose 2` plus the number of inversions on `S`. -/
theorem lemma_2_2_i (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (S : Finset (Fin n))
    (hS : S.card % 2 = 1) : agreeCount π S % 2 = (S.card.choose 2 + inv π S) % 2 :=
  agreement n π hn S hS

/-- **Lemma 2.2(ii).** A support satisfies the sign rule if and only if it spans an even number
of edges of the agreement graph. -/
theorem lemma_2_2_ii (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (S : Finset (Fin n))
    (hS : IsSupport π S) :
    inv π S % 2 = (S.card - 1) / 2 % 2 ↔ agreeCount π S % 2 = 0 :=
  agreementSign n π hn S hS

/-- **Lemma 2.2(iii)**, the triple rule: the two rows induce the same cyclic order on three
labels if and only if these labels span an odd number of edges of the agreement graph. -/
theorem lemma_2_2_iii (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (x y z : Fin n)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (off x y < off x z ↔ off (π x) (π y) < off (π x) (π z)) ↔
      agreeCount π {x, y, z} % 2 = 1 :=
  triple n π hn x y z hxy hyz hxz

/-- **Lemma 2.2(iv).** With the sign rule there is no directed triangle of arrows. -/
theorem lemma_2_2_iv (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (hs : SignRule π) :
    ¬ ∃ x y z : Fin n, Arrow π x y ∧ Arrow π y z ∧ Arrow π z x :=
  noDirectedTriangle n π hn hs

/-- **Lemma 2.3.** With the sign rule, a common link or an alternating square gives a Tait
colouring. -/
theorem lemma_2_3 (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (hs : SignRule π) (h : ¬ NoCommonAdjacency π ∨ AltSquare π) :
    ∃ col, Tait.IsColouring π col :=
  square n π hn h3 hs h

/-! ### Section 3 -/

/-- **Lemma 3.1.** An arrangement with at least five labels, an odd number, that has neither a
common link nor an alternating square has a triangle in its agreement graph. -/
theorem lemma_3_1 (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (h5 : 5 ≤ n)
    (hN : NoCommonAdjacency π) (hQ : ¬ AltSquare π) : HasTriangleIn π Finset.univ :=
  triangle n π hn h5 hN hQ

/-! ### Section 4 -/

/-- **Kotzig's theorem**, in the form used in Section 4: in a finite graph with an edge whose
non-isolated vertices have a unique perfect matching, some edge of the matching is a bridge. The
matching is given by the function `μ` that exchanges the two ends of every matching edge and
fixes the isolated vertices. -/
theorem kotzig (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (μ : V → V)
    (hμ : IsMateFunction G μ) (hu : ∀ ν : V → V, IsMateFunction G ν → ν = μ)
    (he : ∃ v w, G.Adj v w) :
    ∃ v, μ v ≠ v ∧ ¬ (G.deleteEdges {s(v, μ v)}).Reachable v (μ v) :=
  Kotzig.kotzigStatement V G μ hμ hu he

/-- **Proposition 4.1**, given the two searches. An arrangement satisfying the sign rule whose
agreement graph has a triangle, and in which no proper support contains a triangle, is equivalent
to `H_{9a}`, `H_{9b}` or `H_{13}`. -/
theorem proposition_4_1 (hA : Search.checkA = true) (hB : Search.checkB = true) (n : ℕ)
    (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (hs : SignRule π)
    (hT : HasTriangleIn π Finset.univ)
    (hmin : ∀ S : Finset (Fin n), IsSupport π S → S ≠ Finset.univ → ¬ HasTriangleIn π S) :
    EquivTo π Finset.univ rowB9a ∨ EquivTo π Finset.univ rowB9b ∨ EquivTo π Finset.univ rowB13 :=
  small hA hB n π hn hs hT hmin

/-! ### Section 5 -/

/-- **Lemma 5.1.** Let the anchors `f 0, …, f m` form a support with at least three labels that
reads `q` on the row `B`, and let `cs`, `cA`, `cB` be a Tait colouring of the cubic graph of the
restriction (spokes, links of `A`, links of `B`). Suppose that the labels are coloured by `d` so
that mates have the same colour and the colour of a label differs from the colours of the two
links whose gaps contain its slots. Then the cubic graph of the arrangement has a Tait
colouring. -/
theorem lemma_5_1 (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) (hn : n % 2 = 1) (hm : 2 ≤ m) (hf : Reads π f q)
    (hS : IsSupport π (Finset.univ.image f)) (cs cA cB : Fin (m + 1) → Fin 3) (d : Fin n → Fin 3)
    (hc : ProperAnchors q cs cA cB) (hA : ∀ x y, MateA f x y → d x = d y)
    (hB : ∀ x y, MateB π f q x y → d x = d y) (hgA : ∀ j x, InGapA f j x → d x ≠ cA j)
    (hgB : ∀ j x, InGapB π f q j x → d x ≠ cB j) : ∃ col, Tait.IsColouring π col :=
  Missing.missingStatement n m π f q hn hm hf hS cs cA cB d hc hA hB hgA hgB

/-- **Lemma 5.2**, given the two window computations, in positive form: if the sign rule holds,
there is neither a common link nor an alternating square, and some support has a restriction
equivalent to `H_{9a}` or `H_{13}`, then there is a Tait colouring. -/
theorem lemma_5_2 (h9a : WinSpec.easy9a = true) (h13 : WinSpec.easy13 = true) (n : ℕ)
    (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (hs : SignRule π) (hN : NoCommonAdjacency π)
    (hQ : ¬ AltSquare π) (S : Finset (Fin n)) (hS : IsSupport π S)
    (hE : EquivTo π S rowB9a ∨ EquivTo π S rowB13) : ∃ col, Tait.IsColouring π col :=
  easy h9a h13 n π hn hs hN hQ S hS hE

/-! ### Sections 6 and 9 -/

/-- **Proposition 6.1**, given the three window computations. In an arrangement that satisfies
the sign rule, has neither a common link nor an alternating square and has no Tait colouring, if
some support has a restriction equivalent to `H_{9b}`, then after reversing or exchanging the
rows (`IsVariant π π' σ`) there is a copy `f` of `H_{9b}` for which one of the three statements
on the occupied gaps holds or every outside label has one of the fifteen types of Table 1. -/
theorem proposition_6_1 (h9a : WinSpec.easy9a = true) (h13 : WinSpec.easy13 = true)
    (hR : WinSpec.records = true) (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1)
    (hs : SignRule π) (hN : NoCommonAdjacency π) (hQ : ¬ AltSquare π)
    (hc : ¬ ∃ col, Tait.IsColouring π col)
    (hS : ∃ S : Finset (Fin n), IsSupport π S ∧ EquivTo π S rowB9b) :
    ∃ π' σ : Equiv.Perm (Fin n), IsVariant π π' σ ∧ ∃ f : Fin 9 → Fin n, Reads π' f rowB9b ∧
      IsSupport π' (Finset.univ.image f) ∧
      (GapStmt π' f [1, 2, 8, 9] [2, 3, 4, 8, 9] ∨ GapStmt π' f [1, 3, 4, 5, 6] [6, 7, 8, 9] ∨
        GapStmt π' f [7, 8, 9] [2, 5, 6] ∨ AllFifteen π' f) :=
  reduction hR (easy h9a h13) n π hn hs hN hQ hc hS

/-! ### Sections 7 and 8 -/

/-- **Lemma 7.1.** Let `f` be a copy of `H_{9b}` in an arrangement with rims of odd length: nine
labels forming a support that read `0 1 2 3 4 5 6 7 8` on the row `A` and `0 6 1 8 3 7 5 2 4` on
the row `B`. If all occupied gaps are among those named by one of the three statements
`1289/23489`, `13456/6789`, `789/256`, the graph has a Tait colouring. -/
theorem lemma_7_1 (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (f : Fin 9 → Fin n)
    (hf : Reads π f rowB9b) (hS : IsSupport π (Finset.univ.image f))
    (h : GapStmt π f [1, 2, 8, 9] [2, 3, 4, 8, 9] ∨ GapStmt π f [1, 3, 4, 5, 6] [6, 7, 8, 9] ∨
      GapStmt π f [7, 8, 9] [2, 5, 6]) : ∃ col, Tait.IsColouring π col :=
  cuts n π hn f hf hS h

/-- **Lemma 8.1.** Let `f` be a copy of `H_{9b}` in an arrangement that satisfies the sign rule.
If every label outside the copy has one of the fifteen types of Table 1, there is no label
outside the copy. -/
theorem lemma_8_1 (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (hs : SignRule π)
    (f : Fin 9 → Fin n) (hf : Reads π f rowB9b) (hS : IsSupport π (Finset.univ.image f))
    (h : AllFifteen π f) (x : Fin n) : x ∈ Set.range f :=
  fifteen n π hn hs f hf hS h x

end Claims
end PfaffianPermutation
end GraphPuzzles
