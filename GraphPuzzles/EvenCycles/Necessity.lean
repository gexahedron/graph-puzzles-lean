module

public import GraphPuzzles.EvenCycles.Main
public import GraphPuzzles.EvenCycles.Bridge4
public import GraphPuzzles.Circuits.OrdinaryCircuit

@[expose] public section

/-!
# The hypotheses "bridgeless" and "connected" are necessary (§1)

Two remarks of the introduction.

* After Theorem 1.1: *the hypothesis that `G` is bridgeless is necessary. A bridge `e` of `G`
  is a cut-vertex of `L(G)`, and every cycle of `L(G)` lies in one of the two subgraphs of
  `L(G)` that meet in `e`. If the values of `σ` sum to `1` on each of these subgraphs, they sum
  to `0` on `L(G)`, and no partition of `E(L(G))` into cycles on which `σ` sums to `0` exists.*
* Before Theorem 1.1: *in Question 1 of Máčajová and Mazák, `G` must be connected: if `G` has
  two components and `σ` takes the value `1` on exactly one edge of the line graph of each of
  them, then the values of `σ` sum to `0`, while every cycle lies in the line graph of one
  component, where they sum to `1`.*

Both are instances of one statement. Let `c : V → Bool` colour the vertices of `G` so that
every edge other than one edge `e₀` has ends of the same colour (`e₀` a bridge, or `G`
disconnected and `e₀` arbitrary). An edge `q` of `L(G)` arises at a vertex `lvert q` of `G`
(the common end of the two half-edges of `q`); its side is the colour of that vertex. Then
every cycle of `L(G)` lies on one side (`circuit_one_side`): at a vertex `a ≠ e₀` of `L(G)` all
edges have the colour of the ends of `a`, so the sides can change only at `e₀`, where a cycle
has two edges; counting the edges of one side at `e₀` modulo `2` shows that they do not change
there either. With `σ` equal to `1` on one edge of each side, no partition exists
(`not_hasSignedECD_of_sides`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E)

/-- The vertex of `G` at which the edge `q` of `L(G)` arises. -/
noncomputable def lvert (q : LEdge G) : V := G.vertex (Quot.out q.1).1

theorem out_mem (q : LEdge G) : (Quot.out q.1).1 ∈ q.1 ∧ (Quot.out q.1).2 ∈ q.1 :=
  ⟨Sym2.out_fst_mem q.1, Sym2.out_snd_mem q.1⟩

/-- Each end `a` of an edge `q` of `L(G)` (an edge of `G`) has an end at `lvert q`. -/
theorem lvert_end (q : LEdge G) (i : Fin 2) :
    ∃ j, G.endAt ((lineGraph G).endAt q i) j = lvert G q := by
  have h2 := q.2.2 _ (out_mem G q).1 _ (out_mem G q).2
  fin_cases i
  · exact ⟨(Quot.out q.1).1.2, by simp [lineGraph, lvert, vertex]⟩
  · refine ⟨(Quot.out q.1).2.2, ?_⟩
    simp only [lineGraph, Fin.isValue, Fin.mk_one, show ((1 : Fin 2) = 0) = False by decide,
      ite_false, lvert]
    exact h2.symm

theorem lvert_eq {q : LEdge G} {v : V} (h : ∀ x ∈ q.1, G.vertex x = v) : lvert G q = v :=
  h _ (out_mem G q).1

/-- A vertex of degree at least `2` is the vertex of an edge of `L(G)`. -/
theorem exists_lEdge_at (v : V) (hv : 2 ≤ G.degree v) : ∃ q : LEdge G, lvert G q = v := by
  have h1 : 1 < Fintype.card (G.halfEdgesAt v) := hv
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h1
  have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have hat : ∀ x ∈ s(a.1, b.1), G.vertex x = v := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact a.2
    · exact b.2
  refine ⟨⟨s(a.1, b.1), ?_, ?_⟩, lvert_eq G hat⟩
  · rw [Sym2.mk_isDiag_iff]; exact hab'
  · intro x hx y hy
    rw [hat x hx, hat y hy]

theorem exists_edge_at (v : V) (hv : 1 ≤ G.degree v) : Nonempty E := by
  have : 0 < Fintype.card (G.halfEdgesAt v) := hv
  obtain ⟨h⟩ := Fintype.card_pos_iff.mp this
  exact ⟨h.1.1⟩

section Sides

variable {G} (c : V → Bool) (e₀ : E) (hc : ∀ f, f ≠ e₀ → c (G.endAt f 0) = c (G.endAt f 1))
include hc

/-- At a vertex `a ≠ e₀` of `L(G)`, every edge of `L(G)` has the colour of the ends of `a`. -/
theorem side_at {q : LEdge G} {i : Fin 2} {a : E} (hq : (lineGraph G).endAt q i = a)
    (ha : a ≠ e₀) : c (lvert G q) = c (G.endAt a 0) := by
  obtain ⟨j, hj⟩ := lvert_end G q i
  rw [hq] at hj
  rw [← hj]
  fin_cases j
  · rfl
  · exact (hc a ha).symm

/-- **Every cycle of `L(G)` lies on one side** of a colouring of `V(G)` whose only bichromatic
edge is `e₀` (a cut vertex of `L(G)`), or that has no bichromatic edge. -/
theorem circuit_one_side (C : (lineGraph G).OrdinaryCircuit) :
    ∀ x ∈ C.edges, ∀ y ∈ C.edges, c (lvert G x) = c (lvert G y) := by
  classical
  -- two adjacent edges of `C` with different sides meet at `e₀`
  have hstep : ∀ x y, x ∈ C.edges → y ∈ C.edges → (lineGraph G).EdgeAdjacent x y →
      c (lvert G x) ≠ c (lvert G y) → False := by
    intro x y hx hy hadj hne
    obtain ⟨i, j, hij⟩ := hadj
    by_cases ha : (lineGraph G).endAt x i = e₀
    swap
    · exact hne ((side_at c e₀ hc rfl ha).trans (side_at c e₀ hc hij.symm ha).symm)
    -- the edges of `C` on the side `true`
    set FT := C.edges.filter fun q ↦ c (lvert G q) = true
    have heven : ∀ a, a ≠ e₀ → ((lineGraph G).degreeIn FT a : F₂) = 0 := by
      intro a ha'
      have h02 : ((lineGraph G).degreeIn C.edges a : F₂) = 0 := by
        by_cases hs : a ∈ (lineGraph G).edgeSupport C.edges
        · rw [C.twoRegular a hs]; rfl
        · have : (lineGraph G).degreeIn C.edges a = 0 := by
            by_contra h0
            exact hs (((lineGraph G).degreeIn_pos_iff_mem_edgeSupport C.edges a).mp (Nat.pos_of_ne_zero h0))
          rw [this]; rfl
      by_cases hca : c (G.endAt a 0) = true
      · have : (lineGraph G).degreeIn FT a = (lineGraph G).degreeIn C.edges a := by
          unfold degreeIn
          congr 1
          ext ⟨q, k⟩
          simp only [FT, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (side_at c e₀ hc h2 ha').trans hca⟩, h2⟩
        rw [this, h02]
      · have : (lineGraph G).degreeIn FT a = 0 := by
          unfold degreeIn
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨q, k⟩ hqk h2
          simp only [FT, Finset.mem_product, Finset.mem_filter] at hqk
          exact hca ((side_at c e₀ hc h2 ha').symm.trans hqk.1.2)
        rw [this]; rfl
    have hsum : (∑ a, ((lineGraph G).degreeIn FT a : F₂)) = 0 := by
      rw [← Nat.cast_sum, (lineGraph G).sum_degreeIn FT]
      push_cast
      rw [show (2 : F₂) = 0 from rfl, zero_mul]
    rw [Finset.sum_eq_single e₀ (fun a _ ha' ↦ heven a ha') (by simp)] at hsum
    -- at `e₀`, `C` has two edge ends, one on each side
    set T := (C.edges ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h ↦ (lineGraph G).endAt h.1 h.2 = e₀
    have hT : T.card = 2 := by
      have hs : e₀ ∈ (lineGraph G).edgeSupport C.edges := by
        rw [(lineGraph G).mem_edgeSupport_iff]; exact ⟨x, hx, i, ha⟩
      exact C.twoRegular e₀ hs
    have hFT : (lineGraph G).degreeIn FT e₀ = (T.filter fun h ↦ c (lvert G h.1) = true).card := by
      unfold degreeIn
      congr 1
      ext ⟨q, k⟩
      simp only [T, FT, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      tauto
    have hsplit := Finset.card_filter_add_card_filter_not (s := T) fun h ↦ c (lvert G h.1) = true
    have hxT : (x, i) ∈ T := by simp [T, hx, ha]
    have hyT : (y, j) ∈ T := by simp [T, hy, ← hij, ha]
    have hone : (T.filter fun h ↦ c (lvert G h.1) = true).card = 1 := by
      have hp : 1 ≤ (T.filter fun h ↦ c (lvert G h.1) = true).card := by
        rcases Bool.eq_false_or_eq_true (c (lvert G x)) with h | h
        · exact Finset.card_pos.mpr ⟨(x, i), Finset.mem_filter.mpr ⟨hxT, h⟩⟩
        · have : c (lvert G y) = true := by
            rcases Bool.eq_false_or_eq_true (c (lvert G y)) with h' | h'
            · exact h'
            · exact absurd (h.trans h'.symm) hne
          exact Finset.card_pos.mpr ⟨(y, j), Finset.mem_filter.mpr ⟨hyT, this⟩⟩
      have hn : 1 ≤ (T.filter fun h ↦ ¬ c (lvert G h.1) = true).card := by
        rcases Bool.eq_false_or_eq_true (c (lvert G x)) with h | h
        · have : c (lvert G y) = false := by
            rcases Bool.eq_false_or_eq_true (c (lvert G y)) with h' | h'
            · exact absurd (h.trans h'.symm) hne
            · exact h'
          exact Finset.card_pos.mpr ⟨(y, j), Finset.mem_filter.mpr ⟨hyT, by simp [this]⟩⟩
        · exact Finset.card_pos.mpr ⟨(x, i), Finset.mem_filter.mpr ⟨hxT, by simp [h]⟩⟩
      omega
    rw [hFT, hone] at hsum
    exact one_ne_zero hsum
  intro x hx y hy
  obtain ⟨root, hroot, hreach⟩ := C.connected
  have key : ∀ z ∈ C.edges, c (lvert G z) = c (lvert G root) := by
    intro z hz
    induction hreach z hz with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨h1, h2, hadj⟩ := hst
      by_contra hne
      exact hstep _ _ h1 h2 hadj (fun h ↦ hne (h.symm.trans (ih h1)))
  rw [key x hx, key y hy]

end Sides

omit [DecidableEq V] in
/-- A sum over all edges is the sum over the cycles of a decomposition. -/
theorem sum_circuits {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]
    {K : LoopMultigraph W X} (D : K.OrdinaryCircuitDecomposition) {M : Type*}
    [AddCommMonoid M] (f : X → M) :
    ∑ x, f x = (D.circuits.map fun C ↦ ∑ x ∈ C.edges, f x).sum := by
  have hu : (D.circuits.map fun C : K.OrdinaryCircuit ↦ C.edges.val).sum =
      (Finset.univ : Finset X).val := by
    ext x
    rw [count_sum_edges, D.coveredOnce x,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)]
  have key : ∀ L : List K.OrdinaryCircuit,
      ((L.map fun C : K.OrdinaryCircuit ↦ C.edges.val).sum.map f).sum =
        (L.map fun C : K.OrdinaryCircuit ↦ ∑ x ∈ C.edges, f x).sum := by
    intro L
    induction L with
    | nil => simp
    | cons C L ih =>
      rw [List.map_cons, List.sum_cons, Multiset.map_add, Multiset.sum_add, ih, List.map_cons,
        List.sum_cons]
      rfl
  rw [← key, hu]
  rfl

/-- The signing that is `1` on the two edges `q₁, q₂` of `L(G)` and `0` elsewhere. -/
noncomputable def twoSigning (q₁ q₂ : LEdge G) (q : LEdge G) : F₂ :=
  if q = q₁ ∨ q = q₂ then 1 else 0

theorem sum_twoSigning {q₁ q₂ : LEdge G} (hne : q₁ ≠ q₂) : ∑ q, twoSigning G q₁ q₂ q = 0 := by
  have : ∀ q, twoSigning G q₁ q₂ q =
      (if q = q₁ then (1 : F₂) else 0) + (if q = q₂ then (1 : F₂) else 0) := by
    intro q
    by_cases h1 : q = q₁
    · subst h1; simp [twoSigning, hne]
    · by_cases h2 : q = q₂ <;> simp [twoSigning, h1, h2, Ne.symm hne]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- **No partition into cycles of parity `0`** when `σ` is `1` on one edge of each side. -/
theorem not_hasSignedECD_of_sides (c : V → Bool) (e₀ : E)
    (hc : ∀ f, f ≠ e₀ → c (G.endAt f 0) = c (G.endAt f 1)) {qT qF : LEdge G}
    (hT : c (lvert G qT) = true) (hF : c (lvert G qF) = false) :
    ¬ HasSignedECD (lineGraph G) (twoSigning G qT qF) := by
  classical
  rintro ⟨D, hD⟩
  have hne : qT ≠ qF := by rintro rfl; rw [hT] at hF; exact Bool.noConfusion hF
  set g : LEdge G → F₂ := fun q ↦ if c (lvert G q) = true then twoSigning G qT qF q else 0
  have h1 : ∑ q, g q = 1 := by
    rw [Finset.sum_eq_single qT]
    · simp [g, hT, twoSigning]
    · intro q _ hq
      simp only [g]
      split_ifs with hcq
      · have : q ≠ qF := by rintro rfl; rw [hF] at hcq; exact Bool.noConfusion hcq
        simp [twoSigning, hq, this]
      · rfl
    · simp
  have h0 : ∑ q, g q = 0 := by
    rw [sum_circuits D g]
    refine List.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hm
    obtain ⟨x, hx⟩ := C.nonempty
    by_cases hcx : c (lvert G x) = true
    · rw [Finset.sum_congr rfl (g := twoSigning G qT qF) fun q hq ↦ by
        simp only [g, ite_eq_left ((circuit_one_side c e₀ hc C q hq x hx).trans hcx)]]
      exact hD C hC
    · exact Finset.sum_eq_zero fun q hq ↦ by
        simp only [g, ite_eq_right (fun h ↦ hcx ((circuit_one_side c e₀ hc C x hx q hq).trans h))]
  rw [h0] at h1
  exact zero_ne_one h1

/-- The general form: a colouring with at most one bichromatic edge and two vertices of degree
at least `2` of different colours gives a signing of sum `0` without a partition into cycles of
parity `0`. -/
theorem exists_bad_signing (c : V → Bool) (e₀ : E)
    (hc : ∀ f, f ≠ e₀ → c (G.endAt f 0) = c (G.endAt f 1)) {u w : V} (huw : c u ≠ c w)
    (hu : 2 ≤ G.degree u) (hw : 2 ≤ G.degree w) :
    ∃ σ : LEdge G → F₂, ∑ q, σ q = 0 ∧ ¬ HasSignedECD (lineGraph G) σ := by
  obtain ⟨qu, hqu⟩ := exists_lEdge_at G u hu
  obtain ⟨qw, hqw⟩ := exists_lEdge_at G w hw
  rcases Bool.eq_false_or_eq_true (c u) with h | h
  · have hw' : c w = false := by
      rcases Bool.eq_false_or_eq_true (c w) with h' | h'
      · exact absurd (h.trans h'.symm) huw
      · exact h'
    have hT : c (lvert G qu) = true := by rw [hqu, h]
    have hF : c (lvert G qw) = false := by rw [hqw, hw']
    exact ⟨_, sum_twoSigning G (fun h' ↦ by rw [h'] at hT; rw [hT] at hF; exact Bool.noConfusion hF),
      not_hasSignedECD_of_sides G c e₀ hc hT hF⟩
  · have hw' : c w = true := by
      rcases Bool.eq_false_or_eq_true (c w) with h' | h'
      · exact h'
      · exact absurd (h.trans h'.symm) huw
    have hT : c (lvert G qw) = true := by rw [hqw, hw']
    have hF : c (lvert G qu) = false := by rw [hqu, h]
    exact ⟨_, sum_twoSigning G (fun h' ↦ by rw [h'] at hT; rw [hT] at hF; exact Bool.noConfusion hF),
      not_hasSignedECD_of_sides G c e₀ hc hT hF⟩

/-- **Bridgelessness is necessary in Theorem 1.1.** If a loopless cubic multigraph `G` has a
bridge, there is a signing `σ` of `L(G)` with `σ(L(G)) = 0` such that `E(L(G))` has no
partition into cycles of parity `0`; so `L(G)` is not strongly even-cycle decomposable. -/
theorem bridge_necessary (hcub : ∀ v, G.degree v = 3) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hbr : ¬ G.IsBridgeless) :
    (∃ σ : LEdge G → F₂, ∑ q, σ q = 0 ∧ ¬ HasSignedECD (lineGraph G) σ) ∧
      ¬ StronglyEvenCycleDecomposable (lineGraph G) := by
  have hσ : ∃ σ : LEdge G → F₂, ∑ q, σ q = 0 ∧ ¬ HasSignedECD (lineGraph G) σ := by
    simp only [IsBridgeless, not_forall] at hbr
    obtain ⟨e, c, hc, hne⟩ := hbr
    exact exists_bad_signing G c e hc hne (by rw [hcub]; omega) (by rw [hcub]; omega)
  refine ⟨hσ, fun hs ↦ ?_⟩
  obtain ⟨σ, h0, hno⟩ := hσ
  exact hno ((obs_2_1 (lineGraph G) (lineGraph_loopless G hloop)).mp hs σ h0)

/-- **Question 1 of Máčajová–Mazák needs connectedness.** If a cubic multigraph `G` is not
connected, there is a signing `σ` of `L(G)` with `σ(L(G)) = 0` (the value `1` on one edge of
`L(G)` in each of two different components) such that `E(L(G))` has no partition into cycles
of parity `0`; for loopless `G`, `L(G)` is not strongly even-cycle decomposable. -/
theorem connected_necessary (hcub : ∀ v, G.degree v = 3) (hcon : ¬ G.IsConnected) :
    (∃ σ : LEdge G → F₂, ∑ q, σ q = 0 ∧ ¬ HasSignedECD (lineGraph G) σ) ∧
      ((∀ e, G.endAt e 0 ≠ G.endAt e 1) → ¬ StronglyEvenCycleDecomposable (lineGraph G)) := by
  have hσ : ∃ σ : LEdge G → F₂, ∑ q, σ q = 0 ∧ ¬ HasSignedECD (lineGraph G) σ := by
    simp only [IsConnected, not_forall] at hcon
    obtain ⟨c, hc, u, w, huw⟩ := hcon
    obtain ⟨e₀⟩ := exists_edge_at G u (by rw [hcub]; omega)
    exact exists_bad_signing G c e₀ (fun f _ ↦ hc f) huw (by rw [hcub]; omega)
      (by rw [hcub]; omega)
  refine ⟨hσ, fun hloop hs ↦ ?_⟩
  obtain ⟨σ, h0, hno⟩ := hσ
  exact hno ((obs_2_1 (lineGraph G) (lineGraph_loopless G hloop)).mp hs σ h0)

end GraphPuzzles.EvenCycles
