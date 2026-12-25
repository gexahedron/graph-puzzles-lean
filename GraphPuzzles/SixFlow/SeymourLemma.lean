module

public import GraphPuzzles.SixFlow.Cuts

@[expose] public section

/-!
# Seymour's lemma: the 2-closure of an even subgraph of a 3-edge-connected graph

Seymour (*Nowhere-zero 6-flows*, JCTB 30 (1981), §2) shows that a 3-edge-connected graph contains
disjoint cycles whose 2-closure is the whole graph. The construction is greedy: a growing
connected part `W` together with its closed edge set `T` is extended either by one edge inside `W`
(closed by a path of `T`), or by a new connected piece outside `W` that sends two edges to `W`.
The new piece comes with a cycle (in our version: a connected even subgraph `C`, the support of a
`ℤ₂`-flow) that is added to the even subgraph `S`; the two attaching edges and a path through `C`
and a path through `T` form the closing cycle.

To keep the formalization free of paths, every path is replaced by a `{0,±1}`-valued function with
prescribed divergence (`exists_value_flow`, Menger's theorem from Hoffman's theorem), and the new
piece is obtained from a minimal vertex set `X` outside `W` with at most one edge leaving it inside
the complement of `W`: by 3-edge-connectivity `X` sends two edges to `W`, and by minimality every
cut separating their ends inside `X` has two edges in `X`, which gives a `{0,±1}`-function of value
`2`; its support is the even subgraph.

Main result: `exists_closable_of_threeEdgeConnected` and its consequence
`exists_pairFlow_of_threeEdgeConnected` (a nowhere-zero `ℤ₂ × ℤ₃`-flow).
-/

namespace GraphPuzzles.SixFlow

open scoped BigOperators
open GraphPuzzles.LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The edge `f` joins `x` and `y`. -/
def Joins (G : LoopMultigraph V E) (f : E) (x y : V) : Prop :=
  (G.endAt f 0 = x ∧ G.endAt f 1 = y) ∨ (G.endAt f 0 = y ∧ G.endAt f 1 = x)

omit [Fintype V] in
theorem ite_eq_comm' (v a : V) :
    (if a = v then (1 : ZMod 2) else 0) = if v = a then 1 else 0 := by
  by_cases h : v = a
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

omit [DecidableEq E] in
theorem Joins.edgeIncidence {f : E} {x y : V} (h : Joins G f x y) (v : V) :
    G.edgeIncidence v f = (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  rw [edgeIncidence_eq_ite]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1, ite_eq_comm' v x, ite_eq_comm' v y]
  · rw [h0, h1, ite_eq_comm' v x, ite_eq_comm' v y, add_comm]

omit [DecidableEq V] [DecidableEq E] in
theorem Joins.mem {f : E} {x y : V} (h : Joins G f x y) {Z : Finset V}
    (hZ : G.endAt f 0 ∈ Z ∧ G.endAt f 1 ∈ Z) : x ∈ Z ∧ y ∈ Z := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨h0 ▸ hZ.1, h1 ▸ hZ.2⟩
  · exact ⟨h1 ▸ hZ.2, h0 ▸ hZ.1⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Joins.not_mem {f : E} {x y : V} (h : Joins G f x y) {Z : Finset V}
    (hZ : G.endAt f 0 ∉ Z ∧ G.endAt f 1 ∉ Z) : x ∉ Z ∧ y ∉ Z := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨h0 ▸ hZ.1, h1 ▸ hZ.2⟩
  · exact ⟨h1 ▸ hZ.2, h0 ▸ hZ.1⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Joins.ends {f : E} {x y : V} (h : Joins G f x y) (i : Fin 2) :
    G.endAt f i = x ∨ G.endAt f i = y := by
  fin_cases i <;> rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp_all

omit [DecidableEq E] in
theorem Joins.crosses {f : E} {x y : V} (h : Joins G f x y) {Y : Finset V}
    (hxy : x ∈ Y ↔ y ∉ Y) : Crosses G Y f := by
  rw [crosses_iff_ne]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; exact hxy
  · rw [h0, h1]; tauto

omit [DecidableEq V] [DecidableEq E] in
theorem ConnectedVia.mono {T T' : Finset E} {W : Finset V} (h : ConnectedVia G T W)
    (hT : T ⊆ T') : ConnectedVia G T' W := fun Y h1 h2 ↦ by
  obtain ⟨f, hf, hc⟩ := h Y h1 h2
  exact ⟨f, hT hf, hc⟩

omit [DecidableEq V] [DecidableEq E] in
theorem connectedVia_singleton (T : Finset E) (w : V) : ConnectedVia G T {w} := by
  intro Y ⟨x, hx, hxY⟩ ⟨y, hy, hyY⟩
  rw [Finset.mem_singleton] at hx hy
  subst hx hy
  exact absurd hxY hyY

omit [DecidableEq E] in
theorem boundary_oddSupport_of_div {ψ : E → ℤ} {x y : V}
    (h : ∀ v, div G ψ v = (if v = x then 1 else 0) - (if v = y then 1 else 0)) (v : V) :
    G.boundary (oddSupport ψ) v = (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  rw [boundary_oddSupport, h v]
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  push_cast
  rw [sub_eq_add_neg, hneg]

theorem boundary_pair {e1 e2 : E} (hne : e1 ≠ e2) (v : V) :
    G.boundary {e1, e2} v = G.edgeIncidence v e1 + G.edgeIncidence v e2 := by
  rw [LoopMultigraph.boundary_insert G (by simpa using hne), boundary_singleton']

/-- The invariant of Seymour's greedy construction: `S` is even, `T` is in the 2-closure of `S`,
the edges of `T` lie inside `W`, and `W` is connected through `T`. -/
structure GreedyState (G : LoopMultigraph V E) (S T : Finset E) (W : Finset V) : Prop where
  even : G.IsEvenEdgeSet S
  closable : Closable G S T
  inside : ∀ f ∈ T, G.endAt f 0 ∈ W ∧ G.endAt f 1 ∈ W
  connected : ConnectedVia G T W
  nonempty : W.Nonempty

/-- Step (i): an edge outside `T` with both ends in `W` is closed by a path of `T`. -/
theorem GreedyState.step_inner {S T : Finset E} {W : Finset V} (hst : GreedyState G S T W)
    {e : E} (he : e ∉ T) (h0 : G.endAt e 0 ∈ W) (h1 : G.endAt e 1 ∈ W) :
    ∃ T', GreedyState G S T' W ∧ T ⊂ T' := by
  obtain ⟨ψ, hψ1, hψT, hψdiv⟩ := hst.connected.exists_path_flow h0 h1
  have hsub : oddSupport ψ ⊆ T := oddSupport_subset hψT
  let D := symmDiff (oddSupport ψ) {e}
  have hj : Joins G e (G.endAt e 0) (G.endAt e 1) := Or.inl ⟨rfl, rfl⟩
  have hDeven : G.IsEvenEdgeSet D := by
    intro v
    change G.boundary D v = 0
    rw [boundary_symmDiff, boundary_oddSupport_of_div hψdiv, boundary_singleton',
      hj.edgeIncidence]
    have key : ∀ A B : ZMod 2, A + B + (A + B) = 0 := by decide
    exact key _ _
  have hDT : D \ T ⊆ {e} := by
    intro f hf
    rw [Finset.mem_sdiff] at hf
    rcases Finset.mem_symmDiff.mp hf.1 with h | h
    · exact absurd (hsub h.1) hf.2
    · exact h.1
  have heD : e ∈ D := Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_singleton_self e,
    fun h ↦ he (hsub h)⟩)
  refine ⟨T ∪ D, ⟨hst.even, hst.closable.step hDeven ?_, fun f hf ↦ ?_,
    hst.connected.mono Finset.subset_union_left, hst.nonempty⟩,
    (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr ⟨e, Finset.mem_union_right _ heD, he⟩⟩
  · exact (Finset.card_le_card hDT).trans (by simp)
  · rcases Finset.mem_union.mp hf with h | h
    · exact hst.inside f h
    · by_cases hfT : f ∈ T
      · exact hst.inside f hfT
      · have := hDT (Finset.mem_sdiff.mpr ⟨h, hfT⟩)
        rw [Finset.mem_singleton] at this
        subst this
        exact ⟨h0, h1⟩

/-- Step (ii): attach a connected even subgraph `C` on a vertex set `K` outside `W`, together with
two edges `e₁ = ap`, `e₂ = bq` from `K` to `W`. -/
theorem GreedyState.step_attach {S T C : Finset E} {W K : Finset V} {a b p q : V} {e1 e2 : E}
    (hst : GreedyState G S T W) (hCeven : G.IsEvenEdgeSet C)
    (hCK : ∀ f ∈ C, G.endAt f 0 ∈ K ∧ G.endAt f 1 ∈ K)
    (hCW : ∀ f ∈ C, G.endAt f 0 ∉ W ∧ G.endAt f 1 ∉ W) (hKconn : ConnectedVia G C K)
    (ha : a ∈ K) (hb : b ∈ K) (haW : a ∉ W) (hp : p ∈ W) (hq : q ∈ W)
    (hne : e1 ≠ e2) (he1 : Joins G e1 a p) (he2 : Joins G e2 b q) :
    ∃ S' T', GreedyState G S' T' (W ∪ K) ∧ T ⊂ T' := by
  have hST : S ⊆ T := hst.closable.subset
  have hSC : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro f hfS hfC
    exact (hCW f hfC).1 (hst.inside f (hST hfS)).1
  have hSCeven : G.IsEvenEdgeSet (S ∪ C) := by
    intro v
    rw [Finset.sum_union hSC, hst.even v, hCeven v, add_zero]
  have hcl : Closable G (S ∪ C) (T ∪ C) := hst.closable.union_right C
  obtain ⟨ψC, -, hψC, hψCdiv⟩ := hKconn.exists_path_flow ha hb
  obtain ⟨ψT, -, hψT, hψTdiv⟩ := hst.connected.exists_path_flow hp hq
  have hsubC : oddSupport ψC ⊆ C := oddSupport_subset hψC
  have hsubT : oddSupport ψT ⊆ T := oddSupport_subset hψT
  have hnotT : ∀ {f x y}, Joins G f x y → x ∉ W → f ∉ T := fun hj hx hf ↦
    hx (hj.mem (hst.inside _ hf)).1
  have hnotC : ∀ {f x y}, Joins G f x y → y ∈ W → f ∉ C := fun hj hy hf ↦
    (hj.not_mem (hCW _ hf)).2 hy
  let D := symmDiff (symmDiff (oddSupport ψC) (oddSupport ψT)) {e1, e2}
  have hDeven : G.IsEvenEdgeSet D := by
    intro v
    change G.boundary D v = 0
    rw [boundary_symmDiff, boundary_symmDiff, boundary_oddSupport_of_div hψCdiv,
      boundary_oddSupport_of_div hψTdiv, boundary_pair hne, he1.edgeIncidence,
      he2.edgeIncidence]
    have key : ∀ A B P Q : ZMod 2, A + B + (P + Q) + (A + P + (B + Q)) = 0 := by decide
    exact key _ _ _ _
  have hDsub : ∀ f ∈ D, f ∈ C ∨ f ∈ T ∨ f = e1 ∨ f = e2 := by
    intro f hf
    rcases Finset.mem_symmDiff.mp hf with h | h
    · rcases Finset.mem_symmDiff.mp h.1 with h' | h'
      · exact Or.inl (hsubC h'.1)
      · exact Or.inr (Or.inl (hsubT h'.1))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact Or.inr (Or.inr h.1)
  have hDT : D \ (T ∪ C) ⊆ {e1, e2} := by
    intro f hf
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hf
    rcases hDsub f hf.1 with h | h | h | h
    · exact absurd h hf.2.2
    · exact absurd h hf.2.1
    · simp [h]
    · simp [h]
  have he1D : e1 ∈ D := by
    refine Finset.mem_symmDiff.mpr (Or.inr ⟨by simp, fun h ↦ ?_⟩)
    rcases Finset.mem_symmDiff.mp h with h' | h'
    · exact hnotC he1 hp (hsubC h'.1)
    · exact hnotT he1 haW (hsubT h'.1)
  refine ⟨S ∪ C, T ∪ C ∪ D, ⟨hSCeven, hcl.step hDeven ?_, fun f hf ↦ ?_, ?_,
    hst.nonempty.mono Finset.subset_union_left⟩,
    (Finset.ssubset_iff_of_subset (Finset.subset_union_left.trans Finset.subset_union_left)).mpr
      ⟨e1, Finset.mem_union_right _ he1D, hnotT he1 haW⟩⟩
  · exact (Finset.card_le_card hDT).trans (Finset.card_le_two)
  · have hW' : ∀ x ∈ W, x ∈ W ∪ K := fun x hx ↦ Finset.mem_union_left _ hx
    have hK' : ∀ x ∈ K, x ∈ W ∪ K := fun x hx ↦ Finset.mem_union_right _ hx
    have hT : ∀ f ∈ T, G.endAt f 0 ∈ W ∪ K ∧ G.endAt f 1 ∈ W ∪ K := fun f hf ↦
      ⟨hW' _ (hst.inside f hf).1, hW' _ (hst.inside f hf).2⟩
    have hC : ∀ f ∈ C, G.endAt f 0 ∈ W ∪ K ∧ G.endAt f 1 ∈ W ∪ K := fun f hf ↦
      ⟨hK' _ (hCK f hf).1, hK' _ (hCK f hf).2⟩
    have hJ : ∀ {f x y}, Joins G f x y → x ∈ K → y ∈ W →
        G.endAt f 0 ∈ W ∪ K ∧ G.endAt f 1 ∈ W ∪ K := by
      intro f x y hj hx hy
      constructor <;>
      · rcases hj.ends _ with h | h <;> rw [h]
        · exact hK' _ hx
        · exact hW' _ hy
    rcases Finset.mem_union.mp hf with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hT f h
      · exact hC f h
    · rcases hDsub f h with h | h | h | h
      · exact hC f h
      · exact hT f h
      · subst h; exact hJ he1 ha hp
      · subst h; exact hJ he2 hb hq
  · intro Y ⟨w1, hw1, hw1Y⟩ ⟨w2, hw2, hw2Y⟩
    by_cases hWs : (∃ w ∈ W, w ∈ Y) ∧ (∃ w ∈ W, w ∉ Y)
    · obtain ⟨f, hf, hc⟩ := hst.connected Y hWs.1 hWs.2
      exact ⟨f, Finset.mem_union_left _ (Finset.mem_union_left _ hf), hc⟩
    by_cases hKs : (∃ w ∈ K, w ∈ Y) ∧ (∃ w ∈ K, w ∉ Y)
    · obtain ⟨f, hf, hc⟩ := hKconn Y hKs.1 hKs.2
      exact ⟨f, Finset.mem_union_left _ (Finset.mem_union_right _ hf), hc⟩
    refine ⟨e1, Finset.mem_union_right _ he1D, he1.crosses ?_⟩
    rw [not_and_or] at hWs hKs
    simp only [not_exists, not_and, not_not] at hWs hKs
    rcases hWs with hW0 | hW1 <;> rcases hKs with hK0 | hK1
    · rcases Finset.mem_union.mp hw1 with h | h
      · exact absurd hw1Y (hW0 w1 h)
      · exact absurd hw1Y (hK0 w1 h)
    · exact ⟨fun _ ↦ hW0 p hp, fun _ ↦ hK1 a ha⟩
    · exact ⟨fun h ↦ absurd h (hK0 a ha), fun h ↦ absurd (hW1 p hp) h⟩
    · rcases Finset.mem_union.mp hw2 with h | h
      · exact absurd (hW1 w2 h) hw2Y
      · exact absurd (hK1 w2 h) hw2Y

/-! ### Finding the next piece outside `W` -/

/-- The edges with both ends outside `W` that cross `X`. -/
def outerCut (G : LoopMultigraph V E) (W X : Finset V) : Finset E :=
  (Finset.univ.filter (Crosses G X)).filter fun f ↦ G.endAt f 0 ∉ W ∧ G.endAt f 1 ∉ W

omit [DecidableEq E] in
/-- Splitting `X` along `Y`: `d(X ∩ Y) + d(X \ Y) = d(X) + 2 e(X ∩ Y, X \ Y)`. -/
theorem outerCut_split (W X Y : Finset V) :
    (outerCut G W (X.filter (· ∈ Y))).card + (outerCut G W (X.filter (· ∉ Y))).card =
      (outerCut G W X).card + 2 * ((Finset.univ.filter fun f ↦
        (G.endAt f 0 ∈ X ∧ G.endAt f 1 ∈ X) ∧ Crosses G Y f).filter
          fun f ↦ G.endAt f 0 ∉ W ∧ G.endAt f 1 ∉ W).card := by
  simp only [outerCut, Finset.filter_filter, Finset.card_filter]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Crosses, Finset.mem_filter]
  by_cases h0X : G.endAt f 0 ∈ X <;> by_cases h1X : G.endAt f 1 ∈ X <;>
    by_cases h0Y : G.endAt f 0 ∈ Y <;> by_cases h1Y : G.endAt f 1 ∈ Y <;>
    by_cases h0W : G.endAt f 0 ∈ W <;> by_cases h1W : G.endAt f 1 ∈ W <;>
    simp [h0X, h1X, h0Y, h1Y, h0W, h1W]

/-- **The attachment.** If `∅ ≠ W ≠ V`, there are a vertex set `K` and an even subgraph `C`
on `K` connecting `K`, with all edges of `C` outside `W`, and two
distinct edges `e₁ = ap`, `e₂ = bq` with `a, b ∈ K`, `a ∉ W` and `p, q ∈ W`. -/
theorem exists_attachment (h3 : IsThreeEdgeConnected G) {W : Finset V} (hWne : W.Nonempty)
    (hW : ∃ v, v ∉ W) :
    ∃ (K : Finset V) (C : Finset E) (a b p q : V) (e1 e2 : E),
      G.IsEvenEdgeSet C ∧ (∀ f ∈ C, G.endAt f 0 ∈ K ∧ G.endAt f 1 ∈ K) ∧
      (∀ f ∈ C, G.endAt f 0 ∉ W ∧ G.endAt f 1 ∉ W) ∧ ConnectedVia G C K ∧ a ∈ K ∧ b ∈ K ∧
      a ∉ W ∧ p ∈ W ∧ q ∈ W ∧ e1 ≠ e2 ∧ Joins G e1 a p ∧ Joins G e2 b q := by
  -- A minimal nonempty set `X` outside `W` with at most one edge leaving it outside `W`.
  let cand : Finset (Finset V) := Finset.univ.filter fun X ↦
    X.Nonempty ∧ (∀ x ∈ X, x ∉ W) ∧ (outerCut G W X).card ≤ 1
  obtain ⟨v0, hv0⟩ := hW
  have hR : Finset.univ.filter (· ∉ W) ∈ cand := by
    have hempty : outerCut G W (Finset.univ.filter (· ∉ W)) = ∅ := by
      ext f
      simp only [outerCut, Crosses, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      tauto
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v0, by simp [hv0]⟩,
      fun x hx ↦ by simpa using hx, by simp [hempty]⟩
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image cand Finset.card ⟨_, hR⟩
  obtain ⟨hXne, hXW, hXcut⟩ := (Finset.mem_filter.mp hX).2
  obtain ⟨w0, hw0⟩ := hWne
  have h3X := h3 X hXne ⟨w0, fun h ↦ hXW w0 h hw0⟩
  -- Two edges from `X` to `W`.
  let A := (Finset.univ.filter (Crosses G X)).filter
    fun f ↦ ¬ (G.endAt f 0 ∉ W ∧ G.endAt f 1 ∉ W)
  have hA : 1 < A.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (Crosses G X)) (fun f ↦ G.endAt f 0 ∉ W ∧ G.endAt f 1 ∉ W)
    unfold cutCard at h3X
    change (outerCut G W X).card + A.card = _ at this
    omega
  obtain ⟨e1, he1A, e2, he2A, hne⟩ := Finset.one_lt_card.mp hA
  have hjoin : ∀ f ∈ A, ∃ x ∈ X, ∃ y ∈ W, Joins G f x y := by
    intro f hf
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Crosses] at hf
    obtain ⟨hc, hw⟩ := hf
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : G.endAt f 1 ∈ W := by
        by_contra h
        exact hw ⟨hXW _ h0, h⟩
      exact ⟨_, h0, _, this, Or.inl ⟨rfl, rfl⟩⟩
    · have : G.endAt f 0 ∈ W := by
        by_contra h
        exact hw ⟨h, hXW _ h1⟩
      exact ⟨_, h1, _, this, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨a, haX, p, hp, hj1⟩ := hjoin e1 he1A
  obtain ⟨b, hbX, q, hq, hj2⟩ := hjoin e2 he2A
  by_cases hab : a = b
  · subst hab
    exact ⟨{a}, ∅, a, a, p, q, e1, e2, fun v ↦ by simp, by simp, by simp,
      connectedVia_singleton _ _, by simp, by simp, hXW a haX, hp, hq, hne, hj1, hj2⟩
  -- Menger's condition inside `X`, from the minimality of `X`.
  let EX : Finset E := Finset.univ.filter fun f ↦ G.endAt f 0 ∈ X ∧ G.endAt f 1 ∈ X
  have hmenger : ∀ Y : Finset V, a ∈ Y → b ∉ Y →
      2 ≤ (Finset.univ.filter fun f ↦ f ∈ EX ∧ Crosses G Y f).card := by
    intro Y haY hbY
    by_contra hlt
    rw [not_le] at hlt
    have hsplit := outerCut_split (G := G) W X Y
    have hle : ((Finset.univ.filter fun f ↦ (G.endAt f 0 ∈ X ∧ G.endAt f 1 ∈ X) ∧
        Crosses G Y f).filter fun f ↦ G.endAt f 0 ∉ W ∧ G.endAt f 1 ∉ W).card ≤
        (Finset.univ.filter fun f ↦ f ∈ EX ∧ Crosses G Y f).card := by
      apply Finset.card_le_card
      intro f hf
      simp only [EX, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hf.1
    have hsmall : ∀ X' : Finset V, X' ⊆ X → X'.Nonempty → (∃ x ∈ X, x ∉ X') →
        (outerCut G W X').card ≤ 1 → False := by
      intro X' hsub hne' ⟨x, hx, hx'⟩ hcut
      have hmem : X' ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne', fun y hy ↦ hXW y (hsub hy), hcut⟩
      have := hmin X' hmem
      have hlt : X'.card < X.card := Finset.card_lt_card ⟨hsub, fun h ↦ hx' (h hx)⟩
      omega
    by_cases h1 : (outerCut G W (X.filter (· ∈ Y))).card ≤ 1
    · exact hsmall (X.filter (· ∈ Y)) (Finset.filter_subset _ _) ⟨a, by simp [haX, haY]⟩
        ⟨b, hbX, by simp [hbY]⟩ h1
    · apply hsmall (X.filter (· ∉ Y)) (Finset.filter_subset _ _) ⟨b, by simp [hbX, hbY]⟩
        ⟨a, haX, by simp [haY]⟩
      omega
  -- A `{0,±1}`-function of value 2 from `a` to `b` inside `X`; its support is even.
  obtain ⟨ψ, hψ1, hψEX, hψdiv⟩ := exists_value_flow (G := G) EX a b 2 hmenger
  have hC0EX : oddSupport ψ ⊆ EX := oddSupport_subset hψEX
  have hC0even : G.IsEvenEdgeSet (oddSupport ψ) := by
    intro v
    change G.boundary (oddSupport ψ) v = 0
    rw [boundary_oddSupport, hψdiv v]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  -- The component `K` of `a`: a minimal set containing `a` and crossed by no edge of the support.
  let candK : Finset (Finset V) := Finset.univ.filter fun K ↦
    a ∈ K ∧ ∀ f ∈ oddSupport ψ, ¬ Crosses G K f
  have huniv : Finset.univ ∈ candK := by
    simp [candK, Crosses]
  obtain ⟨K, hK, hKmin⟩ := Finset.exists_min_image candK Finset.card ⟨_, huniv⟩
  have hK' := (Finset.mem_filter.mp hK).2
  obtain ⟨haK, hKC0⟩ := hK'
  let C := (oddSupport ψ).filter fun f ↦ G.endAt f 0 ∈ K
  have hnc : ∀ f ∈ oddSupport ψ, (G.endAt f 0 ∈ K ↔ G.endAt f 1 ∈ K) := by
    intro f hf
    have := hKC0 f hf
    rw [crosses_iff_ne] at this
    tauto
  have hCK : ∀ f ∈ C, G.endAt f 0 ∈ K ∧ G.endAt f 1 ∈ K := by
    intro f hf
    rw [Finset.mem_filter] at hf
    exact ⟨hf.2, (hnc f hf.1).mp hf.2⟩
  have hCW : ∀ f ∈ C, G.endAt f 0 ∉ W ∧ G.endAt f 1 ∉ W := by
    intro f hf
    have := hC0EX (Finset.mem_filter.mp hf).1
    simp only [EX, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨hXW _ this.1, hXW _ this.2⟩
  have hCeven : G.IsEvenEdgeSet C := by
    intro v
    rw [Finset.sum_filter]
    by_cases hv : v ∈ K
    · refine Eq.trans (Finset.sum_congr rfl fun f hf ↦ ?_) (hC0even v)
      split_ifs with h
      · rfl
      · have h1 : G.endAt f 1 ∉ K := fun h' ↦ h ((hnc f hf).mpr h')
        rw [edgeIncidence_eq_ite, ite_eq_right (fun (e : G.endAt f 0 = v) ↦ h (e ▸ hv)),
          ite_eq_right (fun (e : G.endAt f 1 = v) ↦ h1 (e ▸ hv)), add_zero]
    · refine Finset.sum_eq_zero fun f hf ↦ ?_
      split_ifs with h
      · have h1 : G.endAt f 1 ∈ K := (hnc f hf).mp h
        rw [edgeIncidence_eq_ite, ite_eq_right (fun (e : G.endAt f 0 = v) ↦ hv (e ▸ h)),
          ite_eq_right (fun (e : G.endAt f 1 = v) ↦ hv (e ▸ h1)), add_zero]
      · rfl
  have hKconn : ConnectedVia G C K := by
    have hcore : ∀ Z : Finset V, a ∈ Z → (∃ w ∈ K, w ∉ Z) → ∃ f ∈ C, Crosses G Z f := by
      intro Z haZ ⟨w, hwK, hwZ⟩
      by_contra hnone
      simp only [not_exists, not_and] at hnone
      have hK1 : K.filter (· ∈ Z) ∈ candK := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨haK, haZ⟩,
          fun f hf hcr ↦ ?_⟩
        rw [crosses_iff_ne] at hcr
        simp only [Finset.mem_filter] at hcr
        have h := hnc f hf
        by_cases h0 : G.endAt f 0 ∈ K
        · have hfC : f ∈ C := Finset.mem_filter.mpr ⟨hf, h0⟩
          have := hnone f hfC
          rw [crosses_iff_ne] at this
          have h1 := h.mp h0
          tauto
        · have h1 : G.endAt f 1 ∉ K := fun h' ↦ h0 (h.mpr h')
          tauto
      have := hKmin _ hK1
      have hlt : (K.filter (· ∈ Z)).card < K.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _,
          fun h ↦ hwZ (Finset.mem_filter.mp (h hwK)).2⟩
      omega
    intro Y ⟨w1, hw1K, hw1Y⟩ ⟨w2, hw2K, hw2Y⟩
    by_cases haY : a ∈ Y
    · exact hcore Y haY ⟨w2, hw2K, hw2Y⟩
    · obtain ⟨f, hf, hcr⟩ := hcore (Finset.univ.filter (· ∉ Y)) (by simp [haY])
        ⟨w1, hw1K, by simp [hw1Y]⟩
      refine ⟨f, hf, ?_⟩
      rw [crosses_iff_ne] at hcr ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcr
      tauto
  -- `b` lies in the component of `a`: otherwise the value 2 would leave `K` through no edge.
  have hbK : b ∈ K := by
    by_contra hbK
    have hsum := sum_div_eq_cross (G := G) ψ K
    have hzero : ∀ f, (G.endAt f 0 ∈ K ∧ G.endAt f 1 ∉ K) ∨
        (G.endAt f 0 ∉ K ∧ G.endAt f 1 ∈ K) → ψ f = 0 := by
      intro f hcr
      apply eq_zero_of_not_mem_oddSupport hψ1
      intro hf
      exact hKC0 f hf hcr
    have hz1 : (∑ f, if G.endAt f 0 ∈ K ∧ G.endAt f 1 ∉ K then ψ f else 0) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ by
        split_ifs with h
        · exact hzero f (Or.inl h)
        · rfl
    have hz2 : (∑ f, if G.endAt f 0 ∉ K ∧ G.endAt f 1 ∈ K then ψ f else 0) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ by
        split_ifs with h
        · exact hzero f (Or.inr h)
        · rfl
    rw [hz1, hz2, sub_zero,
      Finset.sum_congr rfl (fun v _ ↦ hψdiv v), ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left haK, ite_eq_right hbK] at hsum
    norm_num at hsum
  exact ⟨K, C, a, b, p, q, e1, e2, hCeven, hCK, hCW, hKconn, haK, hbK, hXW a haX, hp, hq, hne,
    hj1, hj2⟩

/-! ### The greedy construction -/

/-- One step of the greedy construction: as long as `T ≠ E`, it can be enlarged. -/
theorem GreedyState.exists_step (h3 : IsThreeEdgeConnected G) {S T : Finset E} {W : Finset V}
    (hst : GreedyState G S T W) (hT : T ≠ Finset.univ) :
    ∃ S' T' W', GreedyState G S' T' W' ∧ T ⊂ T' := by
  by_cases hin : ∃ e, e ∉ T ∧ G.endAt e 0 ∈ W ∧ G.endAt e 1 ∈ W
  · obtain ⟨e, he, h0, h1⟩ := hin
    obtain ⟨T', h, hT'⟩ := hst.step_inner he h0 h1
    exact ⟨S, T', W, h, hT'⟩
  by_cases hW : ∃ v, v ∉ W
  · obtain ⟨K, C, a, b, p, q, e1, e2, hCeven, hCK, hCW, hKconn, haK, hbK, haW, hp, hq, hne,
      hj1, hj2⟩ := exists_attachment h3 hst.nonempty hW
    obtain ⟨S', T', h, hT'⟩ :=
      hst.step_attach hCeven hCK hCW hKconn haK hbK haW hp hq hne hj1 hj2
    exact ⟨S', T', W ∪ K, h, hT'⟩
  exfalso
  apply hT
  rw [Finset.eq_univ_iff_forall]
  intro e
  by_contra he
  exact hin ⟨e, he, by_contra fun h ↦ hW ⟨_, h⟩, by_contra fun h ↦ hW ⟨_, h⟩⟩

/-- **Seymour's lemma.** A 3-edge-connected graph has an even subgraph whose 2-closure is the
whole edge set. -/
theorem exists_closable_of_threeEdgeConnected (h3 : IsThreeEdgeConnected G) :
    ∃ S, G.IsEvenEdgeSet S ∧ Closable G S Finset.univ := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨w⟩⟩
  · have : IsEmpty E := ⟨fun e ↦ hV.false (G.endAt e 0)⟩
    refine ⟨∅, fun v ↦ by simp, ?_⟩
    rw [Finset.univ_eq_empty]
    exact Closable.base
  have key : ∀ n, ∀ S T W, (Finset.univ \ T).card = n → GreedyState G S T W →
      ∃ S', G.IsEvenEdgeSet S' ∧ Closable G S' Finset.univ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S T W hn hst
      by_cases hT : T = Finset.univ
      · subst hT
        exact ⟨S, hst.even, hst.closable⟩
      obtain ⟨S', T', W', h, hlt⟩ := hst.exists_step h3 hT
      refine ih _ ?_ S' T' W' rfl h
      rw [← hn, Finset.card_univ_sdiff, Finset.card_univ_sdiff]
      have := Finset.card_lt_card hlt
      have := Finset.card_le_univ T'
      omega
  exact key _ ∅ ∅ {w} rfl ⟨fun v ↦ by simp, Closable.base, by simp,
    connectedVia_singleton _ _, Finset.singleton_nonempty _⟩

/-- **Seymour's theorem for 3-edge-connected graphs**, group form: a nowhere-zero
`ℤ₂ × ℤ₃`-flow. -/
theorem exists_pairFlow_of_threeEdgeConnected (h3 : IsThreeEdgeConnected G) :
    ∃ F : E → ZMod 2 × ZMod 3, IsFlow G F ∧ ∀ e, F e ≠ 0 := by
  obtain ⟨S, hS, hc⟩ := exists_closable_of_threeEdgeConnected h3
  exact exists_pairFlow_of_closable hS hc

end GraphPuzzles.SixFlow
