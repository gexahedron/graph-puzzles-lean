module

public import GraphPuzzles.EvenCycles.LineGraph
public import GraphPuzzles.EvenCycles.Transfer
public import GraphPuzzles.EvenCycles.Reroute

@[expose] public section

/-!
# From signed multisets to labelled multigraphs

The proof works with signed multigraphs presented by multisets of signed edges (`SGraph`).
A loopless labelled multigraph `K` with a signing `σ` gives the multiset `sgOf K σ` of its
signed edges. An even-cycle decomposition of `sgOf K σ` gives one of `(K, σ)` in the sense
of `HasSignedECD`: the labels of the edges are distributed among the cycles, and every cycle
of the decomposition becomes a connected `2`-regular set of labelled edges.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

/-- Splitting a multiset along a decomposition of its image. -/
theorem Multiset.exists_split_of_map {α β : Type*} [DecidableEq α] (f : α → β) :
    ∀ (A : Multiset β) (M : Multiset α) (B : Multiset β), M.map f = A + B →
      ∃ M₁ M₂, M = M₁ + M₂ ∧ M₁.map f = A ∧ M₂.map f = B := by
  intro A
  induction A using Multiset.induction_on with
  | empty => intro M B h; exact ⟨0, M, by simp, by simp, by simpa using h⟩
  | cons a A ih =>
    intro M B h
    have ha : a ∈ M.map f := by rw [h]; simp
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp ha
    have hM := Multiset.cons_erase hm
    rw [← hM, Multiset.map_cons, Multiset.cons_add] at h
    obtain ⟨M₁, M₂, h1, h2, h3⟩ := ih _ _ (Multiset.cons_inj_right _ |>.mp h)
    refine ⟨m ::ₘ M₁, M₂, ?_, by simp [h2], h3⟩
    rw [← hM, h1, Multiset.cons_add]

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]

/-- The signed edge of a labelled edge. -/
def sEdgeOf (K : LoopMultigraph W X) (σ : X → F₂) (x : X) : SEdge W :=
  (s(K.endAt x 0, K.endAt x 1), σ x)

/-- The signed multigraph of a labelled multigraph with a signing. -/
def sgOf (K : LoopMultigraph W X) (σ : X → F₂) : SGraph W :=
  (Finset.univ : Finset X).val.map (sEdgeOf K σ)

variable (K : LoopMultigraph W X) (σ : X → F₂)

theorem mem_sEdgeOf {x : X} {v : W} : v ∈ (sEdgeOf K σ x).1 ↔ ∃ i, K.endAt x i = v := by
  simp only [sEdgeOf, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem sgn_map_sEdgeOf (T : Finset X) : sgn (T.val.map (sEdgeOf K σ)) = ∑ x ∈ T, σ x := by
  unfold sgn
  rw [Multiset.map_map]
  rfl

theorem adjacent_of_mem {x y : X} {v : W} (hx : v ∈ (sEdgeOf K σ x).1)
    (hy : v ∈ (sEdgeOf K σ y).1) : K.EdgeAdjacent x y := by
  obtain ⟨i, hi⟩ := (mem_sEdgeOf K σ).mp hx
  obtain ⟨j, hj⟩ := (mem_sEdgeOf K σ).mp hy
  exact ⟨i, j, hi.trans hj.symm⟩

/-- The number of ends of a loopless edge at a vertex. -/
theorem card_ends (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) (x : X) (v : W) :
    ((Finset.univ : Finset (Fin 2)).filter fun i ↦ K.endAt x i = v).card =
      if v ∈ (sEdgeOf K σ x).1 then 1 else 0 := by
  have h01 := hloop x
  by_cases h0 : K.endAt x 0 = v
  · have h1 : K.endAt x 1 ≠ v := fun h ↦ h01 (h0.trans h.symm)
    rw [ite_eq_left ((mem_sEdgeOf K σ).mpr ⟨0, h0⟩)]
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i; fin_cases i <;> simp [h0, h1]
  · by_cases h1 : K.endAt x 1 = v
    · rw [ite_eq_left ((mem_sEdgeOf K σ).mpr ⟨1, h1⟩), Finset.card_eq_one]
      refine ⟨1, ?_⟩
      ext i; fin_cases i <;> simp [h0, h1]
    · rw [ite_eq_right (by rw [mem_sEdgeOf]; rintro ⟨i, hi⟩; fin_cases i <;> simp_all)]
      rw [Finset.card_eq_zero]
      ext i; fin_cases i <;> simp [h0, h1]

theorem degreeIn_eq (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) (T : Finset X) (v : W) :
    K.degreeIn T v = Multiset.card (star (T.val.map (sEdgeOf K σ)) v) := by
  unfold degreeIn star
  rw [Finset.card_filter, Finset.sum_product, Multiset.filter_map, Multiset.card_map]
  have : ∀ x ∈ T, (∑ i : Fin 2, if K.endAt x i = v then 1 else 0) =
      if v ∈ (sEdgeOf K σ x).1 then 1 else 0 := by
    intro x _
    rw [← Finset.card_filter]
    exact card_ends K σ hloop x v
  rw [Finset.sum_congr rfl this, ← Finset.card_filter]
  rfl

/-- The edges of a cycle with labels `T` are connected. -/
theorem edgeConnected_of_path (T : Finset X) (R : X → Prop)
    (hR : ∀ x y, R x → y ∈ T → K.EdgeAdjacent x y → R y) :
    ∀ (l : List (W × F₂)) (z : W), (∀ e ∈ pathEdges l z, ∃ x ∈ T, sEdgeOf K σ x = e) →
      (∀ x ∈ T, (pathEdges l z).head? = some (sEdgeOf K σ x) → R x) →
      ∀ x ∈ T, sEdgeOf K σ x ∈ pathEdges l z → R x
  | [], _, _, _ => by intro x _ h; simp at h
  | p :: rest, z, hex, hfirst => by
    intro x hx hxe
    rw [pathEdges_cons, List.mem_cons] at hxe
    rcases hxe with h | h
    · exact hfirst x hx (by rw [pathEdges_cons, h]; rfl)
    · cases rest with
      | nil => simp at h
      | cons q rest' =>
        refine edgeConnected_of_path T R hR (q :: rest') z
          (fun e he ↦ hex e (by rw [pathEdges_cons]; exact List.mem_cons_of_mem _ he)) ?_ x hx h
        intro y hy hye
        obtain ⟨x₀, hx₀, hx₀e⟩ := hex (s(p.1, q.1), p.2) (by simp)
        have h1 := hfirst x₀ hx₀ (by rw [hx₀e]; simp)
        refine hR x₀ y h1 hy (adjacent_of_mem K σ (v := q.1) ?_ ?_)
        · rw [hx₀e]; exact Sym2.mem_mk_right _ _
        · rw [pathEdges_cons] at hye
          simp only [List.head?_cons, Option.some.injEq] at hye
          rw [← hye]; exact Sym2.mem_mk_left _ _

/-- **A cycle with labelled edges is an ordinary circuit.** -/
theorem exists_circuit (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) (c : SCycle W) (T : Finset X)
    (hT : T.val.map (sEdgeOf K σ) = c.edges) : ∃ C : K.OrdinaryCircuit, C.edges = T := by
  have h2 := c.two_le
  obtain ⟨l, hl2, hnd⟩ := c
  obtain ⟨p, rest, rfl⟩ : ∃ p rest, l = p :: rest := by
    cases l with
    | nil => simp at hl2
    | cons p rest => exact ⟨p, rest, rfl⟩
  have hE : (⟨p :: rest, hl2, hnd⟩ : SCycle W).edges = (pathEdges (p :: rest) p.1 : SGraph W) :=
    rfl
  have hex : ∀ e ∈ pathEdges (p :: rest) p.1, ∃ x ∈ T, sEdgeOf K σ x = e := by
    intro e he
    have : e ∈ T.val.map (sEdgeOf K σ) := by rw [hT, hE]; exact Multiset.mem_coe.mpr he
    simpa using this
  obtain ⟨x₀, hx₀, hx₀e⟩ := hex (s(p.1, firstOr rest p.1), p.2) (by simp)
  refine ⟨⟨T, ⟨x₀, hx₀⟩, ⟨x₀, hx₀, ?_⟩, ?_⟩, rfl⟩
  · intro x hx
    have hxe : sEdgeOf K σ x ∈ pathEdges (p :: rest) p.1 := by
      have : sEdgeOf K σ x ∈ T.val.map (sEdgeOf K σ) := Multiset.mem_map_of_mem _ hx
      rw [hT, hE] at this
      exact Multiset.mem_coe.mp this
    refine edgeConnected_of_path K σ T
      (fun y ↦ Relation.ReflTransGen (fun a b : X ↦ a ∈ T ∧ b ∈ T ∧ K.EdgeAdjacent a b) x₀ y)
      ?_ (p :: rest) p.1 hex ?_ x hx hxe
    · intro a b ha hb hab
      refine ha.tail ⟨?_, hb, hab⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp ha with h | h
      · rw [h]; exact hx₀
      · obtain ⟨w, -, hw⟩ := Relation.TransGen.tail'_iff.mp h; exact hw.2.1
    · intro y hy hye
      rw [pathEdges_cons] at hye
      simp only [List.head?_cons, Option.some.injEq] at hye
      refine Relation.ReflTransGen.single ⟨hx₀, hy, adjacent_of_mem K σ (v := p.1) ?_ ?_⟩
      · rw [hx₀e]; exact Sym2.mem_mk_left _ _
      · rw [← hye]; exact Sym2.mem_mk_left _ _
  · intro v hv
    rw [degreeIn_eq K σ hloop, hT, SCycle.card_star_edges, ite_eq_left]
    obtain ⟨x, hx, i, rfl⟩ := Finset.mem_filter.mp hv |>.2
    have : sEdgeOf K σ x ∈ T.val.map (sEdgeOf K σ) := Multiset.mem_map_of_mem _ hx
    rw [hT] at this
    exact SCycle.verts_mem_of_mem_edges _ this ((mem_sEdgeOf K σ).mpr ⟨i, rfl⟩)

/-- Distributing the labels among the cycles of a decomposition. -/
theorem exists_circuits (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) :
    ∀ (cs : List (SCycle W)) (S : Finset X), (cs.map SCycle.edges).sum = S.val.map (sEdgeOf K σ) →
      (∀ c ∈ cs, c.parity = 0) →
      ∃ L : List K.OrdinaryCircuit, (∀ C ∈ L, ∑ x ∈ C.edges, σ x = 0) ∧
        ∀ x, (L.filter fun C ↦ x ∈ C.edges).length = if x ∈ S then 1 else 0
  | [], S, h, _ => by
    refine ⟨[], by simp, fun x ↦ ?_⟩
    have : S.val = 0 := by
      have h' := h.symm
      simp only [List.map_nil, List.sum_nil, Multiset.map_eq_zero] at h'
      exact h'
    have hS : S = ∅ := Finset.val_eq_zero.mp this
    simp [hS]
  | c :: cs, S, h, hpar => by
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨M₁, M₂, hM, h1, h2⟩ := Multiset.exists_split_of_map (sEdgeOf K σ) _ _ _ h.symm
    have hnd := S.nodup
    rw [hM] at hnd
    let T : Finset X := ⟨M₁, Multiset.nodup_of_le (Multiset.le_add_right _ _) hnd⟩
    let S' : Finset X := ⟨M₂, Multiset.nodup_of_le (Multiset.le_add_left _ _) hnd⟩
    have hdisj : ∀ x, x ∈ T → x ∉ S' := by
      intro x hxT hxS
      have := (Multiset.nodup_add.mp hnd).2.2
      exact Multiset.disjoint_left.mp this hxT hxS
    have hmem : ∀ x, x ∈ S ↔ x ∈ T ∨ x ∈ S' := by
      intro x
      show x ∈ S.val ↔ x ∈ M₁ ∨ x ∈ M₂
      rw [hM, Multiset.mem_add]
    obtain ⟨C, hC⟩ := exists_circuit K σ hloop c T h1
    obtain ⟨L, hL1, hL2⟩ := exists_circuits hloop cs S' h2.symm
      (fun c' hc' ↦ hpar c' (List.mem_cons_of_mem _ hc'))
    refine ⟨C :: L, ?_, ?_⟩
    · intro C' hC'
      rcases List.mem_cons.mp hC' with rfl | hC'
      · rw [hC, ← sgn_map_sEdgeOf K σ T]
        show sgn (M₁.map (sEdgeOf K σ)) = 0
        rw [h1, SCycle.sgn_edges]
        exact hpar c List.mem_cons_self
      · exact hL1 C' hC'
    · intro x
      rw [List.filter_cons]
      by_cases hxT : x ∈ T
      · have hxS : x ∈ S := (hmem x).mpr (Or.inl hxT)
        rw [ite_eq_left (by simpa [hC] using hxT), List.length_cons, hL2 x, ite_eq_right (hdisj x hxT),
          ite_eq_left hxS]
      · rw [ite_eq_right (by simpa [hC] using hxT), hL2 x]
        by_cases hxS' : x ∈ S'
        · rw [ite_eq_left hxS', ite_eq_left ((hmem x).mpr (Or.inr hxS'))]
        · have hxS : x ∉ S := fun h ↦ by rcases (hmem x).mp h with h | h <;> contradiction
          rw [ite_eq_right hxS', ite_eq_right hxS]

/-- **Bridge.** An even-cycle decomposition of the signed multiset of `(K, σ)` gives an
even-cycle decomposition of `(K, σ)`. -/
theorem hasSignedECD_of_hasECD (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1)
    (h : HasECD (sgOf K σ)) : HasSignedECD K σ := by
  obtain ⟨cs, hcs, hpar⟩ := h
  obtain ⟨L, hL1, hL2⟩ := exists_circuits K σ hloop cs Finset.univ hcs hpar
  exact ⟨⟨L, fun x ↦ by simpa using hL2 x⟩, hL1⟩

/-- With all signs `1`, parity `0` is even length. -/
theorem hasEvenCycleDecomposition_of_hasECD (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1)
    (h : HasECD (sgOf K fun _ ↦ 1)) : HasEvenCycleDecomposition K := by
  obtain ⟨D, hD⟩ := hasSignedECD_of_hasECD K _ hloop h
  refine ⟨D, fun C hC ↦ ?_⟩
  have := hD C hC
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).mp this

end GraphPuzzles.EvenCycles
