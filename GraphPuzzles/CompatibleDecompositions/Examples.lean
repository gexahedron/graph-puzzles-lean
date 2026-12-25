module

public import GraphPuzzles.CompatibleDecompositions.Transitions
public import GraphPuzzles.FlowPolynomial.Petersen

@[expose] public section

/-!
# The examples of the introduction: `K₇`, `2H` and `2P`

* `K₇` is a loopless Eulerian `6`-edge-connected graph without six edge-disjoint spanning trees
  (`21 < 36` edges).
* For a multigraph `H`, `2H = double H` replaces every edge by two parallel edges, and
  `parallelPairs H` pairs the two copies at both of their ends; it is a `2`-transition system on
  `2H` when `H` is loopless.  If `H` is `3`-edge-connected, `2H` is `6`-edge-connected.
* A compatible partition of `2H` into at most four even subgraphs gives four even subgraphs of
  `H` covering every edge exactly twice, and conversely; for a cubic `H` such a family gives a
  proper `3`-edge-colouring (Zhang, *Circuit double cover of graphs*, Theorem 1.3.2, the
  direction used in the paper).  The Petersen graph has no proper `3`-edge-colouring
  (`FlowPolynomial.petersen_not_colourable`), so the parallel pairs of `2P` have no compatible
  partition into fewer than five even subgraphs.
* `2P` is `6`-edge-connected and, by the theorem of Nash-Williams and Tutte, has three
  edge-disjoint spanning trees; so six trees cannot be replaced by three in Theorem 1.1.

The edge-connectivity of `K₇` and of the Petersen graph is a kernel-checked finite computation
over all vertex subsets (`decide +kernel` on the indicator vectors).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Edge counts of disjoint spanning trees -/

/-- `k` edge-disjoint spanning trees have `k (|V| - 1)` edges. -/
theorem card_mul_le_of_hasDisjointSpanningTrees {G : LoopMultigraph V E} {k : ℕ}
    (h : HasDisjointSpanningTrees G k) : k * (Fintype.card V - 1) ≤ Fintype.card E := by
  obtain ⟨T, hT, hdisj⟩ := h
  have h1 : (univ.biUnion T).card = ∑ t, (T t).card :=
    card_biUnion fun s _ t _ hst ↦ hdisj s t hst
  have h2 : ∀ t, (T t).card = Fintype.card V - 1 := fun t ↦ by have := (hT t).2; omega
  calc k * (Fintype.card V - 1) = ∑ t : Fin k, (T t).card := by simp [h2]
    _ = (univ.biUnion T).card := h1.symm
    _ ≤ Fintype.card E := card_le_univ _

/-! ### Edge-connectivity from indicator vectors -/

theorem isKEdgeConnected_of_bool {G : LoopMultigraph V E} {k : ℕ}
    (h : ∀ b : V → Bool, (∃ v, b v = true) → (∃ v, b v = false) →
      k ≤ (univ.filter fun e ↦ b (G.endAt e 0) ≠ b (G.endAt e 1)).card) :
    IsKEdgeConnected G k := by
  intro X hne hnu
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw⟩ : ∃ w, w ∉ X := by
    by_contra hcon
    push Not at hcon
    exact hnu (eq_univ_of_forall hcon)
  have := h (fun x ↦ decide (x ∈ X)) ⟨v, by simpa using hv⟩ ⟨w, by simpa using hw⟩
  convert this using 2
  ext e
  simp [edgeCut]

/-! ### Tree packing from `2k`-edge-connectivity -/

/-- **Nash-Williams–Tutte**, in the form used for `2P`: a loopless `2k`-edge-connected
multigraph has `k` edge-disjoint spanning trees (for a partition into `s ≥ 2` parts, at least
`2ks / 2 = ks` edges join different parts). -/
theorem hasDisjointSpanningTrees_of_edgeConnected [Nonempty V] {G : LoopMultigraph V E}
    (hloop : Loopless G) {k : ℕ} (h : IsKEdgeConnected G (2 * k)) :
    HasDisjointSpanningTrees G k := by
  classical
  have hcond : (toFiniteGraph G hloop).SatisfiesTreePackingCondition k := by
    intro P
    set H := toFiniteGraph G hloop
    by_cases hsub : Subsingleton (Quotient P)
    · have hcard : Nat.card (Quotient P) ≤ 1 := by
        simpa [Nat.card_eq_fintype_card] using
          (Fintype.card_le_one_iff_subsingleton.mpr hsub)
      have : Nat.card (Quotient P) - 1 = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    · let : Nontrivial (Quotient P) := not_subsingleton_iff_nontrivial.mp hsub
      have h2k : ∀ q : Quotient P, 2 * k ≤ (H.cut (CDCLean.FiniteGraph.classFinset P q)).card := by
        intro q
        rw [toFiniteGraph_cut]
        exact h _ (CDCLean.FiniteGraph.classFinset_nonempty P q)
          (CDCLean.FiniteGraph.classFinset_ne_univ P q)
      have hsum : (∑ _q : Quotient P, 2 * k) ≤
          ∑ q : Quotient P, (H.cut (CDCLean.FiniteGraph.classFinset P q)).card :=
        Finset.sum_le_sum fun q _ ↦ h2k q
      have hleft : (∑ _q : Quotient P, 2 * k) = 2 * k * Nat.card (Quotient P) := by
        simp [Nat.card_eq_fintype_card, Nat.mul_comm]
      rw [hleft, H.sum_card_cut_classFinset P] at hsum
      have : k * Nat.card (Quotient P) ≤ (H.crossingEdges P).card := by nlinarith
      calc k * (Nat.card (Quotient P) - 1) ≤ k * Nat.card (Quotient P) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ _ := this
  obtain ⟨Tr, hTr, hdisj⟩ := ((toFiniteGraph G hloop).nashWilliamsTutte k).2 hcond
  exact ⟨Tr, fun t ↦ isSpanningTree_of_cdc hloop (hTr t), hdisj⟩

/-! ### `K₇` -/

/-- The complete graph `K₇`, with its `21` edges `{i, j}`, `i < j`, in lexicographic order. -/
def K7 : LoopMultigraph (Fin 7) (Fin 21) :=
  ⟨![![0, 1], ![0, 2], ![0, 3], ![0, 4], ![0, 5], ![0, 6], ![1, 2], ![1, 3], ![1, 4], ![1, 5],
     ![1, 6], ![2, 3], ![2, 4], ![2, 5], ![2, 6], ![3, 4], ![3, 5], ![3, 6], ![4, 5], ![4, 6],
     ![5, 6]]⟩

/-- `K₇` is the complete graph: any two distinct vertices are joined by exactly one edge. -/
theorem K7_complete : ∀ u v : Fin 7, u ≠ v →
    (univ.filter fun e : Fin 21 ↦ (K7.endAt e 0 = u ∧ K7.endAt e 1 = v) ∨
      (K7.endAt e 0 = v ∧ K7.endAt e 1 = u)).card = 1 := by
  decide

theorem K7_loopless : Loopless K7 := by
  unfold Loopless; decide

theorem K7_degree (v : Fin 7) : K7.degree v = 6 := by
  fin_cases v <;> decide

theorem K7_eulerian : Eulerian K7 := fun v ↦ by rw [K7_degree]; decide

set_option maxRecDepth 100000 in
theorem K7_cut_check : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    let b : Fin 7 → Bool := ![b0, b1, b2, b3, b4, b5, b6]
    (∃ v, b v = true) → (∃ v, b v = false) →
      6 ≤ (univ.filter fun e : Fin 21 ↦ b (K7.endAt e 0) ≠ b (K7.endAt e 1)).card := by
  decide +kernel

/-- `K₇` is `6`-edge-connected. -/
theorem K7_edgeConnected : IsKEdgeConnected K7 6 := by
  refine isKEdgeConnected_of_bool fun b h1 h2 ↦ ?_
  have hb : b = ![b 0, b 1, b 2, b 3, b 4, b 5, b 6] := by
    funext v; fin_cases v <;> rfl
  rw [hb] at h1 h2 ⊢
  exact K7_cut_check _ _ _ _ _ _ _ h1 h2

/-- `K₇` has no six edge-disjoint spanning trees: they would have `36 > 21` edges. -/
theorem K7_not_six_trees : ¬ HasDisjointSpanningTrees K7 6 := fun h ↦ by
  have := card_mul_le_of_hasDisjointSpanningTrees h
  simp at this

/-! ### Doubled multigraphs and the parallel pairs -/

/-- `2H`: every edge `e` of `H` is replaced by two parallel edges `(e, 0)` and `(e, 1)`. -/
def double (H : LoopMultigraph V E) : LoopMultigraph V (E × Fin 2) := ⟨fun p ↦ H.endAt p.1⟩

variable {H : LoopMultigraph V E}

@[simp] theorem double_endAt (p : E × Fin 2) (i : Fin 2) :
    (double H).endAt p i = H.endAt p.1 i := rfl

@[simp] theorem edgeIncidence_double (v : V) (p : E × Fin 2) :
    (double H).edgeIncidence v p = H.edgeIncidence v p.1 := rfl

theorem double_loopless (h : Loopless H) : Loopless (double H) := fun p ↦ h p.1

theorem edgeCut_double (X : Finset V) : edgeCut (double H) X = edgeCut H X ×ˢ univ := by
  ext ⟨e, j⟩; simp [edgeCut]

theorem card_edgeCut_double (X : Finset V) :
    (edgeCut (double H) X).card = 2 * (edgeCut H X).card := by
  rw [edgeCut_double, card_product]; simp [mul_comm]

/-- If `H` is `k`-edge-connected, then `2H` is `2k`-edge-connected; in particular `2H` is
`6`-edge-connected for a `3`-edge-connected `H`. -/
theorem double_edgeConnected {k : ℕ} (h : IsKEdgeConnected H k) :
    IsKEdgeConnected (double H) (2 * k) := fun X h1 h2 ↦ by
  rw [card_edgeCut_double]; have := h X h1 h2; omega

/-- The half-edges of `2H` at `v` are the half-edges of `H` at `v`, each twice. -/
def doubleHalfEdgeEquiv (v : V) :
    (double H).halfEdgesAt v ≃ H.halfEdgesAt v × Fin 2 where
  toFun h := (⟨(h.1.1.1, h.1.2), h.2⟩, h.1.1.2)
  invFun h := ⟨((h.1.1.1, h.2), h.1.1.2), h.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem degree_double (v : V) : (double H).degree v = 2 * H.degree v := by
  rw [degree, degree, Fintype.card_congr (doubleHalfEdgeEquiv v), Fintype.card_prod]
  simp [mul_comm]

/-- `2H` is Eulerian. -/
theorem double_eulerian : Eulerian (double H) := fun v ↦ by
  rw [degree_double]; exact even_two_mul _

/-- **The system of parallel pairs** on `2H`: at every vertex `v`, for every edge `e` of `H` at
`v`, the transition `{(e, 0), (e, 1)}`. -/
def parallelPairs (H : LoopMultigraph V E) : TransitionSystem (double H) where
  trans v := (univ.filter (Incident H v)).image fun e ↦ ({(e, 0), (e, 1)} : Finset (E × Fin 2))
  card_eq_two v t ht := by
    obtain ⟨e, -, rfl⟩ := mem_image.mp ht
    exact card_pair (by simp)
  incident v t ht p hp := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    have he' := (mem_filter.mp he).2
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact he'
  disjoint v t ht t' ht' hne := by
    obtain ⟨e, -, rfl⟩ := mem_image.mp ht
    obtain ⟨e', -, rfl⟩ := mem_image.mp ht'
    have hee : e ≠ e' := fun h ↦ hne (by rw [h])
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [mem_insert, mem_singleton] at hp hp'
    rcases hp with rfl | rfl <;> rcases hp' with h | h <;> exact hee (congrArg Prod.fst h)

theorem pair_mem_parallelPairs (e : E) (i : Fin 2) :
    ({(e, 0), (e, 1)} : Finset (E × Fin 2)) ∈ (parallelPairs H).trans (H.endAt e i) :=
  mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, i, rfl⟩, rfl⟩

/-- The parallel pairs form a `2`-transition system on `2H`. -/
theorem parallelPairs_isFull : (parallelPairs H).IsFull := by
  rintro v ⟨e, j⟩ ⟨i, hi⟩
  refine ⟨{(e, 0), (e, 1)}, ?_, by fin_cases j <;> simp⟩
  rw [← hi]; exact pair_mem_parallelPairs e i

/-- The parity of the colour class `k` of `2H` at `v`. -/
theorem sum_class_double (c : E × Fin 2 → Fin 4) (k : Fin 4) (v : V) :
    ∑ p ∈ univ.filter (fun p ↦ c p = k), (double H).edgeIncidence v p =
      ∑ e, H.edgeIncidence v e *
        ((if c (e, 0) = k then 1 else 0) + (if c (e, 1) = k then 1 else 0)) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [edgeIncidence_double]
  split_ifs <;> ring

/-- The incidence sum at `v` as a sum over the half-edges at `v`. -/
theorem sum_edgeIncidence_mul (v : V) (f : E → F₂) :
    ∑ e, H.edgeIncidence v e * f e = ∑ h : H.halfEdgesAt v, f h.1.1 := by
  have h1 : ∑ h : H.halfEdgesAt v, f h.1.1 =
      ∑ h ∈ univ.filter (fun h : HalfEdge E ↦ H.vertex h = v), f h.1 :=
    (Finset.sum_subtype (univ.filter fun h : HalfEdge E ↦ H.vertex h = v) (fun h ↦ by simp)
      (fun h ↦ f h.1)).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  change ((if H.endAt e 0 = v then (1 : F₂) else 0) +
    (if H.endAt e 1 = v then 1 else 0)) * f e =
    (if H.endAt e 0 = v then f e else 0) + (if H.endAt e 1 = v then f e else 0)
  simp only [add_mul, ite_mul, one_mul, zero_mul]

/-! ### Four even subgraphs covering every edge twice -/

/-- A compatible partition of `2H` into at most four even subgraphs gives four even subgraphs of
`H` covering every edge exactly twice. -/
theorem doubleCover_of_compatible {c : E × Fin 2 → Fin 4}
    (hc : IsCompatibleEvenColouring (double H) (parallelPairs H) c) :
    ∃ S : Fin 4 → Finset E, (∀ k, H.IsEvenEdgeSet (S k)) ∧
      ∀ e, (univ.filter fun k ↦ e ∈ S k).card = 2 := by
  have hdist : ∀ e, c (e, 0) ≠ c (e, 1) := fun e ↦
    hc.2 _ _ (pair_mem_parallelPairs e 0) (e, 0) (by simp) (e, 1) (by simp) (by simp)
  refine ⟨fun k ↦ univ.filter fun e ↦ c (e, 0) = k ∨ c (e, 1) = k, fun k v ↦ ?_, fun e ↦ ?_⟩
  · have h := hc.1 k v
    rw [sum_class_double] at h
    show ∑ e ∈ univ.filter _, H.edgeIncidence v e = 0
    rw [Finset.sum_filter]
    refine Eq.trans (sum_congr rfl fun e _ ↦ ?_) h
    have := hdist e
    by_cases h0 : c (e, 0) = k <;> by_cases h1 : c (e, 1) = k
    · exact absurd (h0.trans h1.symm) this
    all_goals simp [h0, h1]
  · have : (univ.filter fun k ↦ e ∈ univ.filter fun e ↦ c (e, 0) = k ∨ c (e, 1) = k) =
        {c (e, 0), c (e, 1)} := by
      ext k; simp [eq_comm]
    rw [this, card_pair (hdist e)]

/-- Conversely, four even subgraphs of `H` covering every edge exactly twice give a compatible
partition of `2H` into at most four even subgraphs. -/
theorem compatible_of_doubleCover {S : Fin 4 → Finset E} (hS : ∀ k, H.IsEvenEdgeSet (S k))
    (h2 : ∀ e, (univ.filter fun k ↦ e ∈ S k).card = 2) :
    ∃ c : E × Fin 2 → Fin 4, IsCompatibleEvenColouring (double H) (parallelPairs H) c := by
  choose a b hab hpal using fun e ↦ Finset.card_eq_two.mp (h2 e)
  have hmem : ∀ e k, e ∈ S k ↔ (k = a e ∨ k = b e) := by
    intro e k
    have := congrArg (k ∈ ·) (hpal e)
    simpa using this
  refine ⟨fun p ↦ if p.2 = 0 then a p.1 else b p.1, fun k v ↦ ?_, ?_⟩
  · rw [sum_class_double]
    refine Eq.trans ?_ (hS k v)
    rw [show S k = univ.filter (· ∈ S k) by ext; simp, Finset.sum_filter]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    simp only [hmem e k]
    by_cases ha : a e = k <;> by_cases hb : b e = k
    · exact absurd (ha.trans hb.symm) (hab e)
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb, Ne.symm ha, Ne.symm hb]
  · intro v t ht p hp q hq hpq
    obtain ⟨e, -, rfl⟩ := mem_image.mp ht
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · simpa using hab e
    · simpa using (hab e).symm
    · exact absurd rfl hpq

/-! ### Zhang, Theorem 1.3.2 (the direction used): cubic graphs -/

/-- The colours as elements of `F₂²`. -/
def colourVec : Fin 4 → Color := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem colourVec_add_ne_zero : ∀ a b : Fin 4, a ≠ b → colourVec a + colourVec b ≠ 0 := by
  decide

/-- The finite check at a cubic vertex: if the six colours of the doubled edges at `v` occur an
even number of times each, the three pairs have distinct sums. -/
theorem cubic_vertex_check : ∀ a0 b0 a1 b1 a2 b2 : Fin 4, a0 ≠ b0 → a1 ≠ b1 → a2 ≠ b2 →
    (∀ k : Fin 4, ((if a0 = k then 1 else 0) + (if b0 = k then 1 else 0)) +
      ((if a1 = k then 1 else 0) + (if b1 = k then 1 else 0)) +
      ((if a2 = k then 1 else 0) + (if b2 = k then 1 else 0)) = (0 : F₂)) →
    colourVec a0 + colourVec b0 ≠ colourVec a1 + colourVec b1 ∧
      colourVec a0 + colourVec b0 ≠ colourVec a2 + colourVec b2 ∧
      colourVec a1 + colourVec b1 ≠ colourVec a2 + colourVec b2 := by
  decide

/-- A compatible partition of `2H` into at most four even subgraphs, for a cubic `H`, gives a
proper `3`-edge-colouring of `H`: colour `e` by the sum of the colours of its two copies. -/
theorem properOff_of_double_compatible (hc : ∀ v, H.degree v = 3) {c : E × Fin 2 → Fin 4}
    (hcomp : IsCompatibleEvenColouring (double H) (parallelPairs H) c) :
    ∃ g : E → Color, H.ProperOff ∅ g := by
  have hdist : ∀ e, c (e, 0) ≠ c (e, 1) := fun e ↦
    hcomp.2 _ _ (pair_mem_parallelPairs e 0) (e, 0) (by simp) (e, 1) (by simp) (by simp)
  set g : E → Color := fun e ↦ colourVec (c (e, 0)) + colourVec (c (e, 1)) with hg
  refine ⟨g, fun e _ ↦ colourVec_add_ne_zero _ _ (hdist e), ?_⟩
  intro v _ h₁ h₂ _ _ heq
  set en := FlowPolynomial.halfEdgeEnum H hc v
  have hpar : ∀ k : Fin 4,
      (fun e : E ↦ (if c (e, 0) = k then (1 : F₂) else 0) + (if c (e, 1) = k then 1 else 0))
        (en 0).1.1 +
      (fun e : E ↦ (if c (e, 0) = k then (1 : F₂) else 0) + (if c (e, 1) = k then 1 else 0))
        (en 1).1.1 +
      (fun e : E ↦ (if c (e, 0) = k then (1 : F₂) else 0) + (if c (e, 1) = k then 1 else 0))
        (en 2).1.1 = 0 := by
    intro k
    have h := hcomp.1 k v
    rw [sum_class_double, sum_edgeIncidence_mul, ← en.sum_comp, Fin.sum_univ_three] at h
    exact h
  have hne : ∀ l l' : Fin 3, l ≠ l' → g (en l).1.1 ≠ g (en l').1.1 := by
    have key := cubic_vertex_check _ _ _ _ _ _ (hdist (en 0).1.1) (hdist (en 1).1.1)
      (hdist (en 2).1.1) hpar
    intro l l' hll'
    simp only [hg]
    fin_cases l <;> fin_cases l'
    · exact absurd rfl hll'
    · exact key.1
    · exact key.2.1
    · exact fun h ↦ key.1 h.symm
    · exact absurd rfl hll'
    · exact key.2.2
    · exact fun h ↦ key.2.1 h.symm
    · exact fun h ↦ key.2.2 h.symm
    · exact absurd rfl hll'
  have e1 : en (en.symm h₁) = h₁ := en.apply_symm_apply h₁
  have e2 : en (en.symm h₂) = h₂ := en.apply_symm_apply h₂
  by_contra hne'
  have hll : en.symm h₁ ≠ en.symm h₂ := fun h ↦ hne' (by rw [← e1, ← e2, h])
  apply hne _ _ hll
  rw [e1, e2]
  exact heq

/-- **Zhang, Theorem 1.3.2** (direction used in the paper): a cubic multigraph with four even
subgraphs covering each edge exactly twice has a proper `3`-edge-colouring. -/
theorem properOff_of_doubleCover (hc : ∀ v, H.degree v = 3) {S : Fin 4 → Finset E}
    (hS : ∀ k, H.IsEvenEdgeSet (S k)) (h2 : ∀ e, (univ.filter fun k ↦ e ∈ S k).card = 2) :
    ∃ g : E → Color, H.ProperOff ∅ g :=
  let ⟨_, hcomp⟩ := compatible_of_doubleCover hS h2
  properOff_of_double_compatible hc hcomp

/-! ### The Petersen graph -/

theorem petersen_loopless : Loopless petersen := by
  unfold Loopless; decide

set_option maxRecDepth 100000 in
theorem petersen_cut_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let b : Fin 10 → Bool := ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
    (∃ v, b v = true) → (∃ v, b v = false) →
      3 ≤ (univ.filter fun e : Fin 15 ↦ b (petersen.endAt e 0) ≠ b (petersen.endAt e 1)).card := by
  decide +kernel

/-- Every nonempty proper subset of `V(P)` is left by at least three edges of `P`. -/
theorem petersen_edgeConnected : IsKEdgeConnected petersen 3 := by
  refine isKEdgeConnected_of_bool fun b h1 h2 ↦ ?_
  have hb : b = ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9] := by
    funext v; fin_cases v <;> rfl
  rw [hb] at h1 h2 ⊢
  exact petersen_cut_check _ _ _ _ _ _ _ _ _ _ h1 h2

/-- No four even subgraphs of the Petersen graph cover each of its edges exactly twice. -/
theorem petersen_no_four_doubleCover :
    ¬ ∃ S : Fin 4 → Finset (Fin 15), (∀ k, petersen.IsEvenEdgeSet (S k)) ∧
      ∀ e, (univ.filter fun k ↦ e ∈ S k).card = 2 :=
  fun ⟨_, hS, h2⟩ ↦ FlowPolynomial.petersen_not_colourable
    (properOff_of_doubleCover FlowPolynomial.petersen_cubic hS h2)

/-- **`2P`**: the system of parallel pairs on `2P` has no compatible partition into fewer than
five even subgraphs. -/
theorem petersen_double_not_compatible :
    ¬ ∃ c : Fin 15 × Fin 2 → Fin 4,
      IsCompatibleEvenColouring (double petersen) (parallelPairs petersen) c :=
  fun ⟨_, hc⟩ ↦ FlowPolynomial.petersen_not_colourable
    (properOff_of_double_compatible FlowPolynomial.petersen_cubic hc)

/-- `2P` is `6`-edge-connected. -/
theorem petersen_double_edgeConnected : IsKEdgeConnected (double petersen) 6 :=
  double_edgeConnected petersen_edgeConnected

/-- `2P` has three edge-disjoint spanning trees. -/
theorem petersen_double_three_trees : HasDisjointSpanningTrees (double petersen) 3 :=
  hasDisjointSpanningTrees_of_edgeConnected (double_loopless petersen_loopless)
    petersen_double_edgeConnected

/-- **Six trees cannot be replaced by three in Theorem 1.1.** -/
theorem three_trees_not_enough :
    ¬ ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : LoopMultigraph V E), Loopless G → Eulerian G → HasDisjointSpanningTrees G 3 →
        ∀ T : TransitionSystem G, ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  fun h ↦ petersen_double_not_compatible (h _ _ (double petersen)
    (double_loopless petersen_loopless) double_eulerian petersen_double_three_trees _)

end CompatibleDecompositions
end GraphPuzzles
