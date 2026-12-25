module

public import GraphPuzzles.EvenCycles.Main
public import GraphPuzzles.EvenCycles.Cap2

@[expose] public section

/-!
# Observation 2.1 of Liu–Wang–Cui–Yang (Huynh–King–Oum–Verdian-Rizi)

A loopless multigraph `H` is strongly even-cycle decomposable if and only if `(H, σ)` has an
even-cycle decomposition for every signing `σ` with `σ(H) = 0` (paper, §2). The proof is the
one recalled in the paper: a subdivision `H'` determines the signing `σ_{H'}` (lengths modulo
`2`), even cycles of `H'` are even cycles of `(H, σ_{H'})`, and every signing arises from the
subdivision that subdivides the edges of sign `0` once.

* `exists_scycle`: an ordinary circuit (connected `2`-regular set of labelled edges) is
  traversed by a cycle of signed edges (via its Euler tour);
* `hasECD_iff_hasSignedECD`: the two notions of even-cycle decomposition agree;
* `HasECD.unsubdivide`: suppressing a vertex of degree `2` in a decomposed graph;
* `obs_2_1`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

/-! ### Suppressing a vertex of degree two -/

section Unsub

variable {α : Type*} [DecidableEq α]

/-- **Suppressing a vertex of degree two** (Operation I of LWCY21) in a graph with an
even-cycle decomposition: the cycle through `p` passes through both of its edges. -/
theorem HasECD.unsubdivide {H : SGraph α} {a b p : α} {t₁ t₂ : F₂}
    (h : HasECD ((s(a, p), t₁) ::ₘ (s(p, b), t₂) ::ₘ H)) (hp : ¬ VMem p H) (hpa : p ≠ a)
    (hpb : p ≠ b) (hab : a ≠ b) : HasECD ((s(a, b), t₁ + t₂) ::ₘ H) := by
  obtain ⟨cs, hcs⟩ := h
  have hst : star ((s(a, p), t₁) ::ₘ (s(p, b), t₂) ::ₘ H) p = {(s(a, p), t₁), (s(p, b), t₂)} := by
    rw [star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_eq_zero_of_forall (fun e he hpe ↦ hp ⟨e, he, hpe⟩)]
    rfl
  obtain ⟨c, hc, he1⟩ := hcs.1.exists_mem (Multiset.mem_cons_self _ _)
  obtain ⟨he2, hpc, hcst⟩ := hcs.1.deg_two hst hc he1
  have h3 : 3 ≤ c.verts.length := by
    by_contra hlt
    have h2 : 2 ≤ c.verts.length := by simpa [SCycle.verts] using c.two_le
    obtain ⟨x, y, s, t, -, hed, -⟩ := c.edges_of_length_two (by omega)
    rw [hed] at he1 he2
    simp only [digon, Multiset.mem_cons, Prod.mk.injEq, Multiset.notMem_zero, or_false] at he1 he2
    have e1 : s(a, p) = s(x, y) := by rcases he1 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
    have e2 : s(p, b) = s(x, y) := by rcases he2 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
    rw [← e2, Sym2.eq_swap (a := p)] at e1
    exact hab (sym2_eq_of_ne e1 (Ne.symm hpb))
  obtain ⟨y, z, s, s', R, c', hce, hc'e, hpar, -, hR, -⟩ := c.removeVertex hpc h3
  have hcst' : star c.edges p = {(s(y, p), s), (s(p, z), s')} := by
    rw [hce, star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_eq_zero_of_forall hR]
    rfl
  rw [hcst] at hcst'
  obtain ⟨rest, -, hG⟩ := hcs.1.pick hc
  rw [hce] at hG
  have key : s(y, z) = s(a, b) ∧ s + s' = t₁ + t₂ ∧
      H = R + (rest.map SCycle.edges).sum := by
    rcases pair_eq_pair hcst' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, Multiset.cons_add, Multiset.cons_add] at hG
      have hH := Multiset.cons_inj_right _ |>.mp (Multiset.cons_inj_right _ |>.mp hG)
      simp only [Prod.mk.injEq] at h1 h2
      have hy : y = a := sym2_eq_of_ne h1.1.symm hpa.symm
      rw [Sym2.eq_swap (a := p), Sym2.eq_swap (a := p) (b := z)] at h2
      have hz : z = b := sym2_eq_of_ne h2.1.symm hpb.symm
      rw [hy, hz, ← h1.2, ← h2.2]
      exact ⟨rfl, rfl, hH⟩
    · rw [← h1, ← h2, Multiset.cons_add, Multiset.cons_add, Multiset.cons_swap] at hG
      have hH := Multiset.cons_inj_right _ |>.mp (Multiset.cons_inj_right _ |>.mp hG)
      simp only [Prod.mk.injEq] at h1 h2
      rw [Sym2.eq_swap (a := p) (b := z)] at h1
      have hz : z = a := sym2_eq_of_ne h1.1.symm hpa.symm
      rw [Sym2.eq_swap (a := p)] at h2
      have hy : y = b := sym2_eq_of_ne h2.1.symm hpb.symm
      rw [hy, hz, ← h1.2, ← h2.2, Sym2.eq_swap, add_comm]
      exact ⟨rfl, rfl, hH⟩
  have hc0 : c'.parity = 0 := by rw [hpar]; exact hcs.2 c hc
  have := hcs.replace hc rfl (by rw [hce]; exact hG) c' hc0
  rw [hc'e, key.1, key.2.1, Multiset.cons_add, ← key.2.2] at this
  exact this

end Unsub

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]
variable (K : LoopMultigraph W X) (σ : X → F₂)

/-! ### From labelled circuits to cycles of signed edges -/

/-- In the Euler tour of a circuit every vertex occurs once. -/
theorem vertexAt_injective' (C : K.OrdinaryCircuit) (T : C.restricted.EulerTour) :
    Function.Injective T.vertexAt := by
  intro q q' h
  have hw : T.vertexAt q ∈ K.edgeSupport C.edges := by
    rw [K.mem_edgeSupport_iff]
    exact ⟨(T.edge q).1, (T.edge q).2, T.depart q, rfl⟩
  have hc : Fintype.card (T.Occurrence (T.vertexAt q)) = 1 := by
    have := T.degree_eq_two_mul_card_occurrence (T.vertexAt q)
    rw [restricted_degree, C.twoRegular _ hw] at this
    omega
  have := Fintype.card_le_one_iff.mp hc.le ⟨q, rfl⟩ ⟨q', h.symm⟩
  exact congrArg Subtype.val this

theorem endAt_rev_ne (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) (x : X) (d : Fin 2) :
    K.endAt x (Fin.rev d) ≠ K.endAt x d := by
  fin_cases d
  · exact (hloop x).symm
  · exact hloop x

theorem sym2_endAt_rev (x : X) (d : Fin 2) :
    s(K.endAt x d, K.endAt x (Fin.rev d)) = s(K.endAt x 0, K.endAt x 1) := by
  fin_cases d
  · rfl
  · exact Sym2.eq_swap

/-- A circuit of a loopless graph has at least two edges. -/
theorem one_le_n (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) (C : K.OrdinaryCircuit)
    (T : C.restricted.EulerTour) : 1 ≤ T.n := by
  by_contra h
  have hn : T.n = 0 := by omega
  have h0 : T.next 0 = 0 := Fin.ext (by have := (T.next 0).isLt; omega)
  have := T.arrival_eq_vertexAt_next 0
  rw [h0] at this
  exact endAt_rev_ne K hloop _ _ this

/-- **An ordinary circuit is traversed by a cycle of signed edges.** -/
theorem exists_scycle (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) (C : K.OrdinaryCircuit) :
    ∃ c : SCycle W, c.edges = C.edges.val.map (sEdgeOf K σ) := by
  let T := C.eulerTour
  let seg : T.Pos → List (W × F₂) := fun p ↦ [(T.vertexAt p, σ (T.edge p).1)]
  have h1 := one_le_n K hloop C T
  refine ⟨⟨(List.finRange (T.n + 1)).flatMap seg, ?_, ?_⟩, ?_⟩
  · simp [seg]; omega
  · rw [List.map_flatMap]
    have hfm : ∀ l : List T.Pos, l.flatMap (fun a ↦ [T.vertexAt a]) = l.map T.vertexAt := by
      intro l; induction l <;> simp_all
    simp only [seg, List.map_cons, List.map_nil]
    rw [hfm]
    exact (List.nodup_finRange _).map (vertexAt_injective' K C T)
  · show ((cycEdges _ : List (SEdge W)) : SGraph W) = _
    rw [cycEdges_flatMap_finRange T.n seg (fun p ↦ T.vertexAt p) (fun p z ↦ rfl),
      Multiset.map_eq_sum_singleton, ← Finset.sum_eq_multiset_sum, ← Finset.sum_coe_sort C.edges,
      ← Equiv.sum_comp T.edge]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [seg, pathEdges_cons, pathEdges_nil, firstOr_nil]
    rw [show finRotate (T.n + 1) p = T.next p from rfl, ← T.arrival_eq_vertexAt_next p]
    simp only [LoopMultigraph.EulerTour.vertexAt, LoopMultigraph.EulerTour.arrivalAt,
      OrdinaryCircuit.restricted, sEdgeOf]
    rw [sym2_endAt_rev]
    rfl

theorem count_sum_edges (x : X) : ∀ L : List K.OrdinaryCircuit,
    Multiset.count x (L.map fun C ↦ C.edges.val).sum = (L.filter fun C ↦ x ∈ C.edges).length
  | [] => by simp
  | C :: L => by
    rw [List.map_cons, List.sum_cons, Multiset.count_add, count_sum_edges x L, List.filter_cons]
    by_cases hx : x ∈ C.edges
    · rw [Multiset.count_eq_one_of_mem C.edges.nodup hx, ite_eq_left (by simpa using hx),
        List.length_cons]
      omega
    · rw [Multiset.count_eq_zero.mpr hx, ite_eq_right (by simpa using hx), zero_add]

/-- **Bridge, converse direction.** -/
theorem hasECD_of_hasSignedECD (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1)
    (h : HasSignedECD K σ) : HasECD (sgOf K σ) := by
  obtain ⟨D, hD⟩ := h
  choose f hf using fun C : K.OrdinaryCircuit ↦ exists_scycle K σ hloop C
  refine ⟨D.circuits.map f, ?_, ?_⟩
  · unfold IsDecomp
    rw [List.map_map]
    have hL : ∀ L : List K.OrdinaryCircuit, (L.map (SCycle.edges ∘ f)).sum =
        ((L.map fun C : K.OrdinaryCircuit ↦ C.edges.val).sum).map (sEdgeOf K σ) := by
      intro L
      induction L with
      | nil => simp
      | cons C L ih => rw [List.map_cons, List.sum_cons, Function.comp_apply, ih, hf,
          List.map_cons, List.sum_cons, Multiset.map_add]
    rw [hL]
    have hu : (D.circuits.map fun C : K.OrdinaryCircuit ↦ C.edges.val).sum =
        (Finset.univ : Finset X).val := by
      ext x
      rw [count_sum_edges, D.coveredOnce x,
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)]
    rw [hu]
    rfl
  · intro c hc
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
    rw [← SCycle.sgn_edges, hf, sgn_map_sEdgeOf]
    exact hD C hC

/-- The two notions of even-cycle decomposition agree. -/
theorem hasECD_iff_hasSignedECD (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) :
    HasECD (sgOf K σ) ↔ HasSignedECD K σ :=
  ⟨hasSignedECD_of_hasECD K σ hloop, hasECD_of_hasSignedECD K σ hloop⟩

theorem hasECD_of_hasEvenCycleDecomposition (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1)
    (h : HasEvenCycleDecomposition K) : HasECD (sgOf K fun _ ↦ 1) := by
  obtain ⟨D, hD⟩ := h
  refine hasECD_of_hasSignedECD K _ hloop ⟨D, fun C hC ↦ ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_zero_iff_even).mpr (hD C hC)

/-! ### Undoing a subdivision of length at most two -/

variable (ℓ : X → ℕ)

theorem partSub_empty (τ : X → F₂) : partSub K ℓ τ ∅ = (sgOf K τ).map (emap Sum.inl) := by
  rw [partSub, Finset.sum_empty, zero_add, Finset.compl_empty, sgOf,
    Multiset.map_map, Finset.sum_eq_multiset_sum]
  exact (Multiset.map_eq_sum_singleton _ _).symm

theorem partSub_univ (τ : X → F₂) : partSub K ℓ τ Finset.univ = ∑ x, pathMS K ℓ x := by
  rw [partSub, Finset.compl_univ, Finset.sum_empty, add_zero]

theorem hasECD_partSub_rev (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1)
    (hℓ : ∀ x, ℓ x = 1 ∨ ℓ x = 2) :
    ∀ S, HasECD (partSub K ℓ (fun x ↦ (ℓ x : F₂)) S) →
      HasECD (partSub K ℓ (fun x ↦ (ℓ x : F₂)) ∅) := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact id
  | insert x S hx ih =>
    intro h
    apply ih
    rw [partSub_insert K ℓ _ hx] at h
    rw [partSub_eq_cons K ℓ _ hx]
    rcases hℓ x with h1 | h2
    · have e : pathMS K ℓ x =
          {(s(Sum.inl (K.endAt x 0), Sum.inl (K.endAt x 1)), ((ℓ x : ℕ) : F₂))} := by
        have ht : subVert K ℓ x 1 = Sum.inl (K.endAt x 1) := by
          have := subVert_top K ℓ x (by omega); rwa [h1] at this
        have hr : Multiset.range (ℓ x) = {0} := by rw [h1]; rfl
        rw [pathMS, hr, Multiset.map_singleton, zero_add, subVert_zero, ht, h1]
        rfl
      rw [e, Multiset.singleton_add] at h
      exact h
    · have hp : subVert K ℓ x 1 = Sum.inr ⟨x, ⟨0, by omega⟩⟩ :=
        subVert_mid K ℓ x (by omega) (by omega)
      have ht : subVert K ℓ x 2 = Sum.inl (K.endAt x 1) := by
        have := subVert_top K ℓ x (by omega); rwa [h2] at this
      have e : pathMS K ℓ x =
          (s(Sum.inl (K.endAt x 0), subVert K ℓ x 1), (1 : F₂)) ::ₘ
            (s(subVert K ℓ x 1, Sum.inl (K.endAt x 1)), (1 : F₂)) ::ₘ 0 := by
        have hr : Multiset.range (ℓ x) = {0, 1} := by rw [h2]; rfl
        rw [pathMS, hr]
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, zero_add,
          Nat.reduceAdd, subVert_zero, ht]
        rfl
      rw [e, Multiset.cons_add, Multiset.cons_add, zero_add] at h
      have hu := HasECD.unsubdivide h (by rw [hp]; exact not_vmem_restSub K ℓ _ hx _)
        (by rw [hp]; simp) (by rw [hp]; simp) (by simpa using hloop x)
      convert hu using 3
      rw [h2]
      rfl

/-! ### Observation 2.1 -/

/-- **Observation 2.1** (Huynh–King–Oum–Verdian-Rizi; Liu–Wang–Cui–Yang, Observation 2.1).
A loopless multigraph `H` is strongly even-cycle decomposable if and only if `(H, σ)` has an
even-cycle decomposition for every signing `σ` with `σ(H) = 0`. -/
theorem obs_2_1 (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) :
    StronglyEvenCycleDecomposable K ↔ ∀ σ : X → F₂, ∑ x, σ x = 0 → HasSignedECD K σ := by
  constructor
  · intro hK σ hσ
    let ℓ : X → ℕ := fun x ↦ if σ x = 1 then 1 else 2
    have hℓ1 : ∀ x, ℓ x = 1 ∨ ℓ x = 2 := fun x ↦ by
      by_cases h : σ x = 1 <;> simp [ℓ, h]
    have hℓσ : (fun x ↦ ((ℓ x : ℕ) : F₂)) = σ := by
      funext x
      by_cases h : σ x = 1
      · simp [ℓ, h]
      · have h0 : σ x = 0 := by
          have := F₂_eq_add_one_of_ne _ _ h; rw [this]; rfl
        simp only [ℓ, h0]
        rfl
    have hev : Even (∑ x, ℓ x) := by
      apply (ZMod.natCast_eq_zero_iff_even).mp
      rw [Nat.cast_sum]
      calc ∑ x, ((ℓ x : ℕ) : F₂) = ∑ x, σ x := Finset.sum_congr rfl fun x _ ↦ congrFun hℓσ x
        _ = 0 := hσ
    have h1 := hK ℓ (fun x ↦ by rcases hℓ1 x with h | h <;> omega) hev
    have h2 := hasECD_of_hasEvenCycleDecomposition _
      (subdivide_loopless K ℓ hloop (fun x ↦ by rcases hℓ1 x with h | h <;> omega)) h1
    rw [sgOf_subdivide, ← partSub_univ K ℓ (fun x ↦ ((ℓ x : ℕ) : F₂))] at h2
    have h3 := hasECD_partSub_rev K ℓ hloop hℓ1 _ h2
    rw [partSub_empty] at h3
    have h4 := HasECD.of_map Sum.inl_injective h3
    rw [hℓσ] at h4
    exact hasSignedECD_of_hasECD K σ hloop h4
  · intro h ℓ hℓ hev
    apply hasEvenCycleDecomposition_of_hasECD _ (subdivide_loopless K ℓ hloop hℓ)
    apply hasECD_subdivide K ℓ hℓ
    apply hasECD_of_hasSignedECD K _ hloop
    apply h
    rw [← Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff_even).mpr hev

end GraphPuzzles.EvenCycles
