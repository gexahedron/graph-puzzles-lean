module

public import GraphPuzzles.EvenCycles.Bridge2
public import GraphPuzzles.EvenCycles.Thm22

@[expose] public section

/-!
# A cubic multigraph as a frame; the line graph as a signed marked line graph

A loopless cubic `G : LoopMultigraph V E` gives the frame `frameOf G` (vertex set `V`, the
three half-edges at `v` numbered by `Fin 3`, no marks) and, for a signing `σ` of `L(G)`,
the presentation `presOf G σ` with node type `E ⊕ ℕ`, whose signed marked line graph is
`L(G)` with `σ` (case `M = ∅` of Definition 2.1, renamed by `Sum.inl`). Connectivity and
bridgelessness of `G` give those of the frame.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

/-- **Pulling back** an even-cycle decomposition along an injective renaming. -/
theorem HasECD.of_map {α β : Type*} {H : SGraph α} {f : α → β} (hf : Function.Injective f)
    (h : HasECD (H.map (emap f))) : HasECD H := by
  by_cases hα : Nonempty α
  · obtain ⟨cs, hcs⟩ := h
    set g := Function.invFun f with hg
    have hgf : ∀ a, g (f a) = a := Function.leftInverse_invFun hf
    have hinj : ∀ c ∈ cs, Set.InjOn g {v | v ∈ c.verts} := by
      intro c hc
      have hrange : ∀ v ∈ c.verts, ∃ a, f a = v := by
        intro v hv
        obtain ⟨e, he, hve⟩ := c.exists_edge_of_mem_verts hv
        have : e ∈ H.map (emap f) := Multiset.mem_of_le (hcs.1.le hc) he
        obtain ⟨e', -, rfl⟩ := Multiset.mem_map.mp this
        obtain ⟨a, -, rfl⟩ := Sym2.mem_map.mp hve
        exact ⟨a, rfl⟩
      intro v hv w hw hvw
      obtain ⟨a, rfl⟩ := hrange v hv
      obtain ⟨b, rfl⟩ := hrange w hw
      rw [hgf, hgf] at hvw
      rw [hvw]
    have := hcs.map g hinj
    rwa [Multiset.map_map, show emap g ∘ emap f = id from funext fun e ↦ by
      simp [emap, Sym2.map_map, hgf], Multiset.map_id] at this
  · have : H = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro e he
      exact hα ⟨e.1.out.1⟩
    rw [this]; exact hasECD_zero

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)

/-- A numbering of the three half-edges at each vertex. -/
noncomputable def hEquiv (v : V) : Fin 3 ≃ G.halfEdgesAt v :=
  (Fintype.equivFinOfCardEq (hcub v)).symm

/-- The half-edge of a dart. -/
noncomputable def halfOf (d : Dart V) : HalfEdge E := (hEquiv G hcub d.1 d.2).1

/-- The dart of a half-edge. -/
noncomputable def dartOf (h : HalfEdge E) : Dart V :=
  (G.vertex h, (hEquiv G hcub (G.vertex h)).symm ⟨h, rfl⟩)

/-- The other half of the edge. -/
def flipH (h : HalfEdge E) : HalfEdge E := (h.1, Fin.rev h.2)

theorem flipH_flipH (h : HalfEdge E) : flipH (flipH h) = h := by simp [flipH]

theorem vertex_halfOf (d : Dart V) : G.vertex (halfOf G hcub d) = d.1 :=
  (hEquiv G hcub d.1 d.2).2

theorem halfOf_dartOf (h : HalfEdge E) : halfOf G hcub (dartOf G hcub h) = h := by
  exact congrArg (fun u : G.halfEdgesAt (G.vertex h) => u.1)
    ((hEquiv G hcub (G.vertex h)).apply_symm_apply ⟨h, rfl⟩)

theorem dartOf_eq {v : V} (u : G.halfEdgesAt v) :
    dartOf G hcub u.1 = (v, (hEquiv G hcub v).symm u) := by
  obtain ⟨h, rfl⟩ := u
  rfl

theorem dartOf_halfOf (d : Dart V) : dartOf G hcub (halfOf G hcub d) = d := by
  rw [halfOf, dartOf_eq]
  simp

theorem halfOf_injective : Function.Injective (halfOf G hcub) := fun d d' h ↦ by
  rw [← dartOf_halfOf G hcub d, h, dartOf_halfOf]

theorem dartOf_fst (h : HalfEdge E) : (dartOf G hcub h).1 = G.vertex h := rfl

variable (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)

include hloop in
theorem vertex_flipH_ne (h : HalfEdge E) : G.vertex (flipH h) ≠ G.vertex h := by
  obtain ⟨e, i⟩ := h
  simp only [vertex, flipH]
  fin_cases i
  · exact (hloop e).symm
  · exact hloop e

/-- **The frame of a loopless cubic multigraph.** -/
noncomputable def frameOf : Frame V where
  vs := Finset.univ
  mate d := dartOf G hcub (flipH (halfOf G hcub d))
  mate_mate d := by simp [halfOf_dartOf, flipH_flipH, dartOf_halfOf]
  mate_vs _ _ := Finset.mem_univ _
  loopless d _ _ := by
    rw [dartOf_fst, ← vertex_halfOf G hcub d]
    exact vertex_flipH_ne G hloop _
  one_dangling v _ i j hi _ := by
    exfalso
    have := congrArg Prod.fst hi
    rw [dartOf_fst] at this
    have h2 := vertex_halfOf G hcub (v, i)
    exact vertex_flipH_ne G hloop _ (this.trans h2.symm)
  mkd _ := false
  mkd_mate _ := rfl
  mkd_dangling _ h := absurd h (by simp)

theorem frameOf_mate (d : Dart V) :
    (frameOf G hcub hloop).mate d = dartOf G hcub (flipH (halfOf G hcub d)) := rfl

theorem frameOf_mate_ne (d : Dart V) : (frameOf G hcub hloop).mate d ≠ d := by
  intro h
  have := congrArg Prod.fst h
  rw [frameOf_mate, dartOf_fst, ← vertex_halfOf G hcub d] at this
  exact vertex_flipH_ne G hloop _ this

theorem frameOf_cubic : (frameOf G hcub hloop).Cubic := fun d _ ↦ frameOf_mate_ne G hcub hloop d

/-- A half-edge from `X` to its complement gives a dart of the cut. -/
theorem dartOf_mem_cut {X : Finset V} {h : HalfEdge E} (h1 : G.vertex h ∈ X)
    (h2 : G.vertex (flipH h) ∉ X) : dartOf G hcub h ∈ (frameOf G hcub hloop).cut X := by
  rw [Frame.mem_cut, frameOf_mate, halfOf_dartOf, dartOf_fst, dartOf_fst]
  exact ⟨h1, frameOf_mate_ne G hcub hloop _ |> fun h' ↦ by rwa [frameOf_mate, halfOf_dartOf] at h',
    h2⟩

theorem frameOf_connected [Nonempty V] (hcon : G.IsConnected) :
    (frameOf G hcub hloop).Connected := by
  refine ⟨Finset.univ_nonempty, fun X _ hX hXu ↦ ?_⟩
  by_contra hcut
  rw [Finset.not_nonempty_iff_eq_empty] at hcut
  obtain ⟨u, hu⟩ := hX
  obtain ⟨w, hw⟩ : ∃ w, w ∉ X := by
    by_contra h; push Not at h; exact hXu (Finset.eq_univ_of_forall h)
  have := hcon (fun v ↦ decide (v ∈ X)) (by
    intro e
    by_contra hne
    by_cases h0 : G.endAt e 0 ∈ X
    · have h1 : G.endAt e 1 ∉ X := fun h ↦ hne (by simp [h0, h])
      have := dartOf_mem_cut G hcub hloop (h := (e, 0)) h0 h1
      rw [hcut] at this; simp at this
    · have h1 : G.endAt e 1 ∈ X := by by_contra h; exact hne (by simp [h0, h])
      have := dartOf_mem_cut G hcub hloop (h := (e, 1)) h1 h0
      rw [hcut] at this; simp at this) u w
  simp [hu, hw] at this

theorem rev_zero2 : Fin.rev (0 : Fin 2) = 1 := rfl
theorem rev_one2 : Fin.rev (1 : Fin 2) = 0 := rfl

theorem frameOf_bridgeless (hbr : G.IsBridgeless) : (frameOf G hcub hloop).Bridgeless := by
  intro X _ hX
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hX
  have hdX : d ∈ (frameOf G hcub hloop).cut X := by rw [hd]; exact Finset.mem_singleton_self d
  rw [Frame.mem_cut, frameOf_mate, dartOf_fst] at hdX
  obtain ⟨hd1, -, hd2⟩ := hdX
  have hv : G.vertex (halfOf G hcub d) = d.1 := vertex_halfOf G hcub d
  rw [← hv] at hd1
  have hcross : ∀ h : HalfEdge E, G.vertex h ∈ X → G.vertex (flipH h) ∉ X →
      h = halfOf G hcub d := by
    intro h h1 h2
    have := dartOf_mem_cut G hcub hloop h1 h2
    rw [hd, Finset.mem_singleton] at this
    rw [← this, halfOf_dartOf]
  generalize halfOf G hcub d = h at hd1 hd2 hcross
  obtain ⟨e, i⟩ := h
  have key := hbr e (fun v ↦ decide (v ∈ X)) (by
    intro f hf
    by_contra hne
    by_cases h0 : G.endAt f 0 ∈ X
    · have h1 : G.endAt f 1 ∉ X := fun h1 ↦ hne (by simp [h0, h1])
      have := hcross (f, 0) h0 (by simpa [flipH, vertex, rev_zero2] using h1)
      exact hf (congrArg Prod.fst this)
    · have h1 : G.endAt f 1 ∈ X := by by_contra h1; exact hne (by simp [h0, h1])
      have := hcross (f, 1) h1 (by simpa [flipH, vertex, rev_one2] using h0)
      exact hf (congrArg Prod.fst this))
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · simp only [vertex, flipH, rev_zero2] at hd1 hd2
    simp [hd1, hd2] at key
  · simp only [vertex, flipH, rev_one2] at hd1 hd2
    simp [hd1, hd2] at key

/-! ### The presentation of `L(G)` -/

/-- The edge of `L(G)` at `v` opposite to the dart `(v, i)`. -/
noncomputable def lEdge (v : V) (i : Fin 3) : LEdge G :=
  ⟨s(halfOf G hcub (v, i + 1), halfOf G hcub (v, i + 2)), by
    refine ⟨?_, ?_⟩
    · rw [Sym2.mk_isDiag_iff]
      intro h
      have := halfOf_injective G hcub h
      simp only [Prod.mk.injEq, true_and] at this
      exact (Pres.fin3_ne i).2.2 this.symm
    · intro a ha b hb
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl <;>
        simp only [vertex_halfOf]⟩

theorem fin3_pair_index : ∀ a b : Fin 3, a ≠ b →
    ∃ i : Fin 3, (a = i + 1 ∧ b = i + 2) ∨ (a = i + 2 ∧ b = i + 1) := by decide

theorem fin3_swap_absurd : ∀ i j : Fin 3, i + 1 = j + 2 → i + 2 ≠ j + 1 := by decide

theorem lEdge_bijective :
    Function.Bijective fun p : V × Fin 3 ↦ lEdge G hcub p.1 p.2 := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have h' := congrArg Subtype.val h
    simp only [lEdge] at h'
    have hvw : v = w := by
      have := vertex_halfOf G hcub (v, i + 1)
      rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        · rw [h1, vertex_halfOf] at this; exact this.symm
    subst hvw
    rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := halfOf_injective G hcub h1
      simp only [Prod.mk.injEq, true_and, add_left_inj] at this
      rw [this]
    · have e1 := halfOf_injective G hcub h1
      have e2 := halfOf_injective G hcub h2
      simp only [Prod.mk.injEq, true_and] at e1 e2
      exact absurd e2 (fin3_swap_absurd i j e1)
  · rintro ⟨q, hq, hv⟩
    induction q using Sym2.ind with
    | mk a b =>
      have hab : a ≠ b := fun h ↦ hq (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hvab := hv a (Sym2.mem_mk_left _ _) b (Sym2.mem_mk_right _ _)
      set v := G.vertex a
      have ha : a = halfOf G hcub (v, (dartOf G hcub a).2) := by
        conv_lhs => rw [← halfOf_dartOf G hcub a]
        rfl
      have hb : b = halfOf G hcub (v, (dartOf G hcub b).2) := by
        conv_lhs => rw [← halfOf_dartOf G hcub b]
        rw [show dartOf G hcub b = (v, (dartOf G hcub b).2) from Prod.ext hvab.symm rfl]
      have hne : (dartOf G hcub a).2 ≠ (dartOf G hcub b).2 := fun h ↦ hab (by rw [ha, hb, h])
      obtain ⟨i, hi⟩ := fin3_pair_index _ _ hne
      refine ⟨(v, i), ?_⟩
      apply Subtype.ext
      simp only [lEdge]
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ha, hb, h1, h2]
      · rw [ha, hb, h1, h2, Sym2.eq_swap]

/-- The presentation of `L(G)` with the signing `σ`. -/
noncomputable def presOf (σ : LEdge G → F₂) : Pres V (E ⊕ ℕ) where
  ν d := Sum.inl (halfOf G hcub d).1
  μ _ := Sum.inr 0
  τ v i := σ (lEdge G hcub v i)
  kp _ := 0
  ε _ := 0

theorem wf_presOf (σ : LEdge G → F₂) : Pres.WF (frameOf G hcub hloop) (presOf G hcub σ) where
  ν_eq d d' _ _ := by
    simp only [presOf, Sum.inl.injEq]
    constructor
    · intro h
      have hfl : halfOf G hcub d' = halfOf G hcub d ∨
          halfOf G hcub d' = flipH (halfOf G hcub d) := by
        generalize halfOf G hcub d = h₁ at h ⊢
        generalize halfOf G hcub d' = h₂ at h ⊢
        obtain ⟨e, i⟩ := h₁
        obtain ⟨e', i'⟩ := h₂
        simp only at h
        subst h
        simp only [flipH, Prod.mk.injEq, true_and]
        fin_cases i <;> fin_cases i' <;> simp
      rcases hfl with hfl | hfl
      · exact Or.inl (halfOf_injective G hcub hfl).symm
      · refine Or.inr ⟨?_, frameOf_mate_ne G hcub hloop d, rfl⟩
        rw [frameOf_mate, ← hfl, dartOf_halfOf]
    · rintro (rfl | ⟨rfl, -, -⟩)
      · rfl
      · rw [frameOf_mate, halfOf_dartOf]; rfl
  kp_mate _ _ h := absurd h (by simp [frameOf])
  μ_mate _ _ h := absurd h (by simp [frameOf])
  μ_eq _ _ _ _ h := absurd h (by simp [frameOf])
  μ_ne_ν _ _ _ _ h := absurd h (by simp [frameOf])
  ε_mate _ _ h := absurd h (by simp [frameOf])

theorem emap_sEdgeOf_lEdge (σ : LEdge G → F₂) (v : V) (i : Fin 3) :
    emap Sum.inl (sEdgeOf (lineGraph G) σ (lEdge G hcub v i)) =
      (s((presOf G hcub σ).ν (v, i + 1), (presOf G hcub σ).ν (v, i + 2)),
        (presOf G hcub σ).τ v i) := by
  simp only [emap, sEdgeOf, lineGraph, presOf]
  congr 1
  have : ∀ q : Sym2 (HalfEdge E),
      s((Quot.out q).1.1, (Quot.out q).2.1) = q.map Prod.fst := by
    intro q
    conv_rhs => rw [← Quot.out_eq q]
    rfl
  simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False by decide, ite_false]
  rw [this, Sym2.map_map]
  rfl

/-- **`L(G)` is the signed marked line graph of `frameOf G` with `M = ∅`.** -/
theorem HH_presOf (σ : LEdge G → F₂) :
    Pres.HH (frameOf G hcub hloop) (presOf G hcub σ) =
      (sgOf (lineGraph G) σ).map (emap Sum.inl) := by
  rw [sgOf, Multiset.map_map, Multiset.map_eq_sum_singleton, ← Finset.sum_eq_multiset_sum,
    ← Fintype.sum_bijective _ (lEdge_bijective G hcub) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  unfold Pres.HH
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Function.comp_apply, emap_sEdgeOf_lEdge]
  rw [Pres.block, Pres.hm_of_not_mk _ rfl, Pres.hm_of_not_mk _ rfl, Pres.hm_of_not_mk _ rfl,
    Pres.tri, Fin.sum_univ_three]
  simp only [add_zero, Fin.isValue]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    Sym2.eq_swap (a := (presOf G hcub σ).ν (v, 2))]
  simp only [← Multiset.singleton_add]
  abel

include hloop in
/-- The line graph of a loopless multigraph is loopless. -/
theorem lineGraph_loopless (q : LEdge G) : (lineGraph G).endAt q 0 ≠ (lineGraph G).endAt q 1 := by
  obtain ⟨q, hq, hv⟩ := q
  simp only [lineGraph, Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False by decide, ite_false]
  have hqe : q = s((Quot.out q).1, (Quot.out q).2) := (Quot.out_eq q).symm
  have hne : (Quot.out q).1 ≠ (Quot.out q).2 := fun h ↦ hq (by rw [hqe, h]; simp)
  have hvv := hv _ (by rw [hqe]; exact Sym2.mem_mk_left _ _) _
    (by rw [hqe]; exact Sym2.mem_mk_right _ _)
  intro he
  generalize Quot.out q = p at he hne hvv
  obtain ⟨⟨e, i⟩, ⟨e', j⟩⟩ := p
  simp only at he hne hvv
  subst he
  have hij : i ≠ j := fun h ↦ hne (by rw [h])
  simp only [vertex] at hvv
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hloop e hvv
  · exact hloop e hvv.symm
  · exact hij rfl

end GraphPuzzles.EvenCycles
