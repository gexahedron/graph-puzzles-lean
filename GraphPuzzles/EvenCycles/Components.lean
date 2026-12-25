module

public import GraphPuzzles.EvenCycles.Necessity

@[expose] public section

/-!
# Corollary 1.2 component by component, and the case `r = 3` of the Diko–Mazák conjecture

The introduction: *Diko and Mazák conjecture more generally that the line graph of every
simple `r`-graph with `r ≥ 3` has an even-cycle decomposition. Here an `r`-graph is an
`r`-regular graph in which every set of vertices of odd size is joined to its complement by at
least `r` edges. The `3`-graphs are the bridgeless cubic graphs, so Corollary 1.2, applied to
each component, proves the case `r = 3` of their conjecture.*

* `Pres.hasECD_of_closed_parts`: Theorem 2.2 over a cubic bridgeless frame that need not be
  connected, when the parity vanishes on every closed set of vertices (a union of components):
  the frame is split into its closed parts (`Frame.restrict`) and Theorem 2.2 is applied to the
  connected ones.
* `cor_markstrom_components`: Corollary 1.2 for bridgeless loopless cubic multigraphs with any
  number of components (each component has an even number of vertices).
* `card_cutEdges_cast`, `isRGraph_three_iff`: the `3`-graphs are the bridgeless cubic graphs.
* `diko_mazak_three`: the line graph of every loopless (in particular every simple) `3`-graph
  has an even-cycle decomposition.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

/-! ### Closed parts of a frame -/

namespace Frame

variable {V : Type*} [DecidableEq V] (F : Frame V)

theorem mem_of_cut_empty {X : Finset V} (hcl : F.cut X = ∅) {d : Dart V} (hd : d.1 ∈ X) :
    (F.mate d).1 ∈ X := by
  by_contra h
  by_cases hm : F.mate d = d
  · exact h (by rw [hm]; exact hd)
  · have : d ∈ F.cut X := F.mem_cut.mpr ⟨hd, hm, h⟩
    rw [hcl] at this
    exact Finset.notMem_empty _ this

/-- The frame on a closed set `X` of active vertices (no edge leaves `X`). -/
def restrict (X : Finset V) (hX : X ⊆ F.vs) (hcl : F.cut X = ∅) : Frame V where
  vs := X
  mate := F.mate
  mate_mate := F.mate_mate
  mate_vs _ hd := F.mem_of_cut_empty hcl hd
  loopless d hd := F.loopless d (hX hd)
  one_dangling v hv := F.one_dangling v (hX hv)
  mkd := F.mkd
  mkd_mate := F.mkd_mate
  mkd_dangling := F.mkd_dangling

theorem cut_vs : F.cut F.vs = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨h1, -, h3⟩ := F.mem_cut.mp hd
  exact h3 (F.mate_vs d h1)

/-- The complement of a closed set is closed. -/
theorem cut_compl_closed {X : Finset V} (hcl : F.cut X = ∅) : F.cut (F.vs \ X) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨h1, -, h3⟩ := F.mem_cut.mp hd
  have hv : (F.mate d).1 ∈ F.vs := F.mate_vs d (Finset.mem_sdiff.mp h1).1
  have hX' : (F.mate d).1 ∈ X := by
    by_contra h
    exact h3 (Finset.mem_sdiff.mpr ⟨hv, h⟩)
  have := F.mem_of_cut_empty hcl hX'
  rw [F.mate_mate] at this
  exact (Finset.mem_sdiff.mp h1).2 this

/-- A closed set of vertices of a cubic frame has even size. -/
theorem card_closed (hcub : F.Cubic) {X : Finset V} (hX : X ⊆ F.vs) (hcl : F.cut X = ∅) :
    (X.card : F₂) = 0 := by
  have h := Finset.sum_involution (s := X ×ˢ (Finset.univ : Finset (Fin 3)))
    (f := fun _ ↦ (1 : F₂)) (fun d _ ↦ F.mate d) (fun _ _ ↦ rfl)
    (fun d hd _ ↦ hcub d (hX (Finset.mem_product.mp hd).1))
    (fun d hd ↦ Finset.mem_product.mpr
      ⟨F.mem_of_cut_empty hcl (Finset.mem_product.mp hd).1, Finset.mem_univ _⟩)
    (fun d _ ↦ F.mate_mate d)
  rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  push_cast at h
  rwa [show (3 : F₂) = 1 from rfl, mul_one] at h

end Frame

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

theorem wf_restrict {F : Frame V} {P : Pres V N} {X : Finset V} (hX : X ⊆ F.vs)
    (hcl : F.cut X = ∅) (hP : WF F P) : WF (F.restrict X hX hcl) P where
  ν_eq d d' hd hd' := hP.ν_eq d d' (hX hd) (hX hd')
  kp_mate d hd := hP.kp_mate d (hX hd)
  μ_mate d hd := hP.μ_mate d (hX hd)
  μ_eq d d' hd hd' := hP.μ_eq d d' (hX hd) (hX hd')
  μ_ne_ν d d' hd hd' := hP.μ_ne_ν d d' (hX hd) (hX hd')
  ε_mate d hd := hP.ε_mate d (hX hd)

/-- **Theorem 2.2 over a frame with several components**: if the parity of the blocks vanishes
on every closed set of vertices, the signed graph has an even-cycle decomposition. -/
theorem hasECD_of_closed_parts [Infinite N] (P : Pres V N) :
    ∀ (n : ℕ) (F : Frame V), F.vs.card ≤ n → F.Cubic → F.Bridgeless → WF F P →
      (∀ X ⊆ F.vs, F.cut X = ∅ → ∑ v ∈ X, sgn (block F P v) = 0) → HasECD (HH F P) := by
  intro n
  induction n with
  | zero =>
    intro F hn _ _ _ _
    have : F.vs = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hn)
    rw [HH, this, Finset.sum_empty]
    exact hasECD_zero
  | succ n ih =>
    intro F hn hcub hbr hP hpar
    by_cases hcon : F.Connected
    · refine thm22 F P hcub hcon hbr hP ?_
      rw [HH, sgn_finset_sum]
      exact hpar F.vs subset_rfl F.cut_vs
    rcases F.vs.eq_empty_or_nonempty with hv | hv
    · rw [HH, hv, Finset.sum_empty]
      exact hasECD_zero
    simp only [Connected, hv, true_and, not_forall] at hcon
    obtain ⟨X, hX, hXne, hXv, hcut⟩ := hcon
    have hcl : F.cut X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcut
    have hY : F.vs \ X ⊆ F.vs := Finset.sdiff_subset
    have hclY := F.cut_compl_closed hcl
    have hXlt : X.card < F.vs.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hX, hXv⟩)
    have hYlt : (F.vs \ X).card < F.vs.card := Finset.card_lt_card
      (Finset.sdiff_ssubset hX hXne)
    have h1 := ih (F.restrict X hX hcl) (by show X.card ≤ n; omega) (fun d hd ↦ hcub d (hX hd))
      (fun Z hZ ↦ hbr Z (hZ.trans hX)) (wf_restrict hX hcl hP)
      (fun Z hZ hcZ ↦ hpar Z (hZ.trans hX) hcZ)
    have h2 := ih (F.restrict _ hY hclY) (by show (F.vs \ X).card ≤ n; omega)
      (fun d hd ↦ hcub d (hY hd)) (fun Z hZ ↦ hbr Z (hZ.trans hY)) (wf_restrict hY hclY hP)
      (fun Z hZ hcZ ↦ hpar Z (hZ.trans hY) hcZ)
    have hsplit : HH F P = HH (F.restrict _ hY hclY) P + HH (F.restrict X hX hcl) P :=
      (Finset.sum_sdiff hX).symm
    rw [hsplit]
    exact h2.add h1

end Pres

/-! ### Corollary 1.2 for every bridgeless loopless cubic multigraph -/

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E)

theorem sgn_block_presOf_one (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (v : V) :
    sgn (Pres.block (frameOf G hcub hloop) (presOf G hcub fun _ ↦ 1) v) = 1 := by
  have h0 : ∀ i : Fin 3, Pres.hm (frameOf G hcub hloop) (presOf G hcub fun _ ↦ 1) (v, i) = 0 :=
    fun i ↦ Pres.hm_of_not_mk _ rfl
  rw [Pres.block, h0, h0, h0, add_zero, add_zero, add_zero, Pres.sgn_tri]
  show (1 : F₂) + 1 + 1 = 1
  decide

/-- **Corollary 1.2 for any number of components.** For every finite bridgeless loopless cubic
multigraph `G`, connected or not, the line graph `L(G)` has an even-cycle decomposition. -/
theorem cor_markstrom_components (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hbr : G.IsBridgeless) :
    HasEvenCycleDecomposition (lineGraph G) := by
  apply hasEvenCycleDecomposition_of_hasECD _ (lineGraph_loopless G hloop)
  have h := Pres.hasECD_of_closed_parts (presOf G hcub fun _ ↦ 1) _ (frameOf G hcub hloop)
    le_rfl (frameOf_cubic G hcub hloop) (frameOf_bridgeless G hcub hloop hbr)
    (wf_presOf G hcub hloop _) fun X hX hcl ↦ by
      rw [Finset.sum_congr rfl fun v _ ↦ sgn_block_presOf_one G hcub hloop v, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      exact (frameOf G hcub hloop).card_closed (frameOf_cubic G hcub hloop) hX hcl
  rw [HH_presOf] at h
  exact HasECD.of_map Sum.inl_injective h

/-! ### `3`-graphs -/

/-- The edges of `G` with exactly one end in `X`: the edges joining `X` to its complement. -/
def cutEdges (X : Finset V) : Finset E :=
  Finset.univ.filter fun f ↦ ¬ (G.endAt f 0 ∈ X ↔ G.endAt f 1 ∈ X)

/-- An **`r`-graph**: an `r`-regular graph in which every set of vertices of odd size is joined
to its complement by at least `r` edges. -/
def IsRGraph (r : ℕ) : Prop :=
  (∀ v, G.degree v = r) ∧ ∀ X : Finset V, Odd X.card → r ≤ (cutEdges G X).card

theorem degree_cast (v : V) :
    (G.degree v : F₂) = ∑ h : HalfEdge E, if G.vertex h = v then (1 : F₂) else 0 := by
  unfold degree halfEdgesAt
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

/-- The handshake identity modulo `2` on a set of vertices. -/
theorem card_cutEdges_cast (X : Finset V) :
    ((cutEdges G X).card : F₂) = ∑ v ∈ X, (G.degree v : F₂) := by
  simp only [degree_cast]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq]
  simp only [Fin.sum_univ_two, vertex]
  rw [cutEdges, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h0 : G.endAt f 0 ∈ X <;> by_cases h1 : G.endAt f 1 ∈ X <;> simp [h0, h1]

/-- **The `3`-graphs are the bridgeless cubic graphs.** -/
theorem isRGraph_three_iff : IsRGraph G 3 ↔ (∀ v, G.degree v = 3) ∧ G.IsBridgeless := by
  have hpar : ∀ (hcub : ∀ v, G.degree v = 3) (X : Finset V),
      ((cutEdges G X).card : F₂) = X.card := by
    intro hcub X
    rw [card_cutEdges_cast, Finset.sum_congr rfl fun v _ ↦ by rw [hcub v], Finset.sum_const,
      nsmul_eq_mul]
    push_cast
    rw [show (3 : F₂) = 1 from rfl, mul_one]
  constructor
  · rintro ⟨hcub, hodd⟩
    refine ⟨hcub, fun e c hc ↦ ?_⟩
    by_contra hne
    set X := Finset.univ.filter fun v ↦ c v = true
    have hcut : cutEdges G X = {e} := by
      ext f
      simp only [cutEdges, X, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hf
        by_contra hfe
        exact hf (by rw [hc f hfe])
      · rintro rfl hiff
        apply hne
        rcases Bool.eq_false_or_eq_true (c (G.endAt f 0)) with h | h
        · rw [h, hiff.mp h]
        · rcases Bool.eq_false_or_eq_true (c (G.endAt f 1)) with h' | h'
          · exact absurd (hiff.mpr h') (by rw [h]; decide)
          · rw [h, h']
    have h1 := hpar hcub X
    rw [hcut, Finset.card_singleton, Nat.cast_one] at h1
    have := hodd X (ZMod.natCast_eq_one_iff_odd.mp h1.symm)
    rw [hcut, Finset.card_singleton] at this
    omega
  · rintro ⟨hcub, hbr⟩
    refine ⟨hcub, fun X hX ↦ ?_⟩
    have h1 := hpar hcub X
    rw [ZMod.natCast_eq_one_iff_odd.mpr hX] at h1
    have hodd := ZMod.natCast_eq_one_iff_odd.mp h1
    have hne : (cutEdges G X).card ≠ 1 := by
      intro h
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
      have hc := hbr e (fun v ↦ decide (v ∈ X)) fun f hf ↦ by
        have : f ∉ cutEdges G X := by rw [he]; simpa using hf
        simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
        simp only [this]
      have : e ∈ cutEdges G X := by rw [he]; exact Finset.mem_singleton_self e
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at this
      apply this
      simpa using hc
    obtain ⟨k, hk⟩ := hodd
    omega

/-- **The case `r = 3` of the Diko–Mazák conjecture**: the line graph of every finite loopless
(in particular every simple) `3`-graph has an even-cycle decomposition. -/
theorem diko_mazak_three (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h : IsRGraph G 3) :
    HasEvenCycleDecomposition (lineGraph G) :=
  cor_markstrom_components G h.1 hloop ((isRGraph_three_iff G).mp h).2

end GraphPuzzles.EvenCycles
