module

public import GraphPuzzles.FlowPolynomial.Projection

@[expose] public section

/-!
# Spanning subgraphs of a loopless cubic multigraph

Edge sets `J ⊆ E(G)` stand for spanning subgraphs.  We record their degrees, the handshake
identity, the `F₂`-flows of `G` supported in `J` (the binary cycle space of the subgraph) with
their number `2^{b₁}`, and the facts about connectivity used in the proofs of Lemma theta and
Lemma mod16:

* `card_Fl_mul`: `#flows(J) · 2^{|V|} = 2^{|J|} · 2^{ℓ(J)}` with `ℓ(J) = 1` iff `J` is connected;
* `exists_flow_one_off`: for a connected `J` there is an `F₂`-flow of `G` equal to `1` off `J`;
* `false_of_even_flow`: if every vertex has degree `2` in `J` and such a flow exists, then `G`
  is `3`-edge-colourable (the complement of a `2`-factor with a suitable flow gives a nowhere-zero
  `F₂²`-flow);
* `nzCount_eq_zero_of_loop`: a cubic multigraph with a loop has no nowhere-zero flow.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Module
open scoped BigOperators

universe u uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edges at a vertex. -/
def inc (G : LoopMultigraph V E) (y : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.endAt e 0 = y ∨ G.endAt e 1 = y

theorem mem_inc {G : LoopMultigraph V E} {y : V} {e : E} :
    e ∈ inc G y ↔ G.endAt e 0 = y ∨ G.endAt e 1 = y := by simp [inc]

/-- The degree of a vertex in an edge set (for loopless multigraphs). -/
def dg (G : LoopMultigraph V E) (J : Finset E) (y : V) : ℕ := (J ∩ inc G y).card

section Loopless

variable (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
include hl

/-- The edges at `y` correspond to the half-edges at `y`. -/
def incEquiv (y : V) : {e // e ∈ inc G y} ≃ G.halfEdgesAt y where
  toFun e := ⟨(e.1, if G.endAt e.1 0 = y then 0 else 1), by
    have := mem_inc.mp e.2
    change G.endAt e.1 (if G.endAt e.1 0 = y then 0 else 1) = y
    split_ifs with h
    · exact h
    · exact this.resolve_left h⟩
  invFun h := ⟨h.1.1, by
    rw [mem_inc]
    obtain ⟨⟨e, i⟩, hi⟩ := h
    change G.endAt e i = y at hi
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi⟩
  left_inv e := rfl
  right_inv h := by
    obtain ⟨⟨e, i⟩, hi⟩ := h
    change G.endAt e i = y at hi
    apply Subtype.ext
    change (e, if G.endAt e 0 = y then (0 : Fin 2) else 1) = (e, i)
    fin_cases i
    · have hi' : G.endAt e 0 = y := hi
      simp [hi']
    · have : G.endAt e 0 ≠ y := fun h ↦ hl e (h.trans hi.symm)
      simp [this]

theorem card_inc (y : V) : (inc G y).card = G.degree y := by
  unfold degree
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (incEquiv G hl y)

/-- In characteristic two the net inflow is the sum over the edges at the vertex. -/
theorem inflow_eq_sum_inc {A : Type u} [AddCommGroup A] (h2 : ∀ a : A, -a = a) (f : E → A)
    (y : V) : inflow G f y = ∑ e ∈ inc G y, f e := by
  unfold inflow inc
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold contrib
  by_cases h0 : G.endAt e 0 = y
  · have h1 : G.endAt e 1 ≠ y := fun h ↦ hl e (h0.trans h.symm)
    simp [h0, h1, h2]
  · by_cases h1 : G.endAt e 1 = y <;> simp [h0, h1]

theorem inflow_F₂ (w : E → F₂) (y : V) : inflow G w y = ∑ e ∈ inc G y, w e :=
  inflow_eq_sum_inc G hl F₂_neg w y

/-- **Handshake lemma** for edge sets of a loopless multigraph. -/
theorem sum_dg (S : Finset E) : ∑ y, dg G S y = 2 * S.card := by
  have h1 : ∀ y, dg G S y = ∑ e ∈ S, if e ∈ inc G y then 1 else 0 := fun y ↦ by
    unfold dg
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ S, (∑ y, if e ∈ inc G y then 1 else 0) = 2 := fun e _ ↦ by
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun y ↦ e ∈ inc G y) = {G.endAt e 0, G.endAt e 1} := by
      ext y; simp [mem_inc, eq_comm]
    rw [this, Finset.card_pair (hl e)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

end Loopless

theorem dg_erase (G : LoopMultigraph V E) {J : Finset E} {e : E} (he : e ∈ J) (y : V) :
    dg G J y = dg G (J.erase e) y + if e ∈ inc G y then 1 else 0 := by
  unfold dg
  rw [Finset.erase_inter]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨he, h⟩)]
    have : 0 < (J ∩ inc G y).card := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (fun h' ↦ h (Finset.mem_inter.mp h').2), add_zero]

theorem dg_le (G : LoopMultigraph V E) (J : Finset E) (y : V) : dg G J y ≤ (inc G y).card :=
  Finset.card_le_card Finset.inter_subset_right

theorem dg_univ (G : LoopMultigraph V E) (y : V) : dg G Finset.univ y = (inc G y).card := by
  simp [dg]

/-! ### Flows supported in an edge set -/

open Classical in
/-- The `F₂`-flows of `G` vanishing off `J`: the binary cycle space of the spanning subgraph. -/
noncomputable def Fl (G : LoopMultigraph V E) (J : Finset E) : Finset (E → F₂) :=
  Finset.univ.filter fun w ↦ IsFlow G w ∧ ∀ e, e ∉ J → w e = 0

theorem mem_Fl {G : LoopMultigraph V E} {J : Finset E} {w : E → F₂} :
    w ∈ Fl G J ↔ IsFlow G w ∧ ∀ e, e ∉ J → w e = 0 := by
  simp [Fl]

theorem zero_mem_Fl (G : LoopMultigraph V E) (J : Finset E) : (0 : E → F₂) ∈ Fl G J :=
  mem_Fl.mpr ⟨isFlow_zero G, fun _ _ ↦ rfl⟩

theorem add_mem_Fl {G : LoopMultigraph V E} {J : Finset E} {w w' : E → F₂} (hw : w ∈ Fl G J)
    (hw' : w' ∈ Fl G J) : w + w' ∈ Fl G J := by
  rw [mem_Fl] at *
  exact ⟨hw.1.add hw'.1, fun e he ↦ by simp [hw.2 e he, hw'.2 e he]⟩

theorem Fl_erase (G : LoopMultigraph V E) (J : Finset E) (e : E) :
    Fl G (J.erase e) = (Fl G J).filter fun w ↦ w e = 0 := by
  ext w
  simp only [Finset.mem_filter, mem_Fl, Finset.mem_erase, not_and]
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨⟨hf, fun e' he' ↦ h e' fun _ h' ↦ absurd h' he'⟩, h e fun h ↦ absurd rfl h⟩
  · rintro ⟨⟨hf, h⟩, h0⟩
    refine ⟨hf, fun e' he' ↦ ?_⟩
    by_cases hee : e' = e
    · rw [hee]; exact h0
    · exact h e' fun h' ↦ absurd (he' hee) (by simpa using h')

/-- The binary cycle rank and the number of components (in dimension form) of `J`. -/
noncomputable def bR (G : LoopMultigraph V E) (J : Finset E) : ℕ :=
  finrank F₂ (flowSpace (restrictTo G J))

noncomputable def lR (G : LoopMultigraph V E) (J : Finset E) : ℕ :=
  finrank F₂ (lcSpace (restrictTo G J))

/-- The spanning subgraph `J` is connected. -/
def Conn (G : LoopMultigraph V E) (J : Finset E) : Prop := (restrictTo G J).IsConnected

theorem card_Fl (G : LoopMultigraph V E) (J : Finset E) : (Fl G J).card = 2 ^ bR G J := by
  rw [bR, ← card_flows_F₂, ← Nat.card_congr (restrictFlowEquiv G J F₂), ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ mem_Fl)

theorem bR_add (G : LoopMultigraph V E) (J : Finset E) :
    bR G J + Fintype.card V = J.card + lR G J := by
  have := finrank_flowSpace_add (restrictTo G J)
  rw [Fintype.card_coe] at this
  exact this

theorem card_Fl_mul (G : LoopMultigraph V E) (J : Finset E) :
    (Fl G J).card * 2 ^ Fintype.card V = 2 ^ J.card * 2 ^ lR G J := by
  rw [card_Fl, ← pow_add, ← pow_add, bR_add]

theorem lR_of_conn (G : LoopMultigraph V E) [Nonempty V] {J : Finset E} (h : Conn G J) :
    lR G J = 1 :=
  finrank_lcSpace_of_connected _ h

theorem two_le_lR (G : LoopMultigraph V E) {J : Finset E} (h : ¬ Conn G J) : 2 ≤ lR G J :=
  two_le_finrank_lcSpace _ h

theorem one_le_lR (G : LoopMultigraph V E) [Nonempty V] (J : Finset E) : 1 ≤ lR G J :=
  one_le_finrank_lcSpace _

/-- Connectivity read off from the number of flows. -/
theorem conn_iff_card (G : LoopMultigraph V E) [Nonempty V] (J : Finset E) :
    Conn G J ↔ (Fl G J).card * 2 ^ Fintype.card V = 2 ^ (J.card + 1) := by
  rw [card_Fl_mul, pow_add]
  constructor
  · intro h; rw [lR_of_conn G h]
  · intro h
    by_contra hn
    have h2 := two_le_lR G hn
    have : 2 ^ lR G J = 2 ^ 1 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have := Nat.pow_right_injective (le_refl 2) this
    omega

/-- Translation by a flow permutes the flows. -/
theorem card_filter_add (G : LoopMultigraph V E) (J : Finset E) {w₀ : E → F₂}
    (hw₀ : w₀ ∈ Fl G J) (P : (E → F₂) → Prop) [DecidablePred P] :
    ((Fl G J).filter fun w ↦ P (w + w₀)).card = ((Fl G J).filter P).card := by
  have hinv : ∀ w : E → F₂, w + w₀ + w₀ = w := fun w ↦ by
    funext e; simp only [Pi.add_apply, add_assoc, F₂_add_self, add_zero]
  refine Finset.card_bij' (fun w _ ↦ w + w₀) (fun w _ ↦ w + w₀) ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨add_mem_Fl hw.1 hw₀, hw.2⟩
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨add_mem_Fl hw.1 hw₀, by rw [hinv]; exact hw.2⟩
  · intro w _; exact hinv w
  · intro w _; exact hinv w

/-- If some flow is `1` at `e`, exactly half of the flows vanish at `e`. -/
theorem card_filter_one_eq (G : LoopMultigraph V E) (J : Finset E) (e : E) {w₀ : E → F₂}
    (hw₀ : w₀ ∈ Fl G J) (h1 : w₀ e = 1) :
    ((Fl G J).filter fun w ↦ w e = 1).card = ((Fl G J).filter fun w ↦ w e = 0).card := by
  rw [← card_filter_add G J hw₀ (fun w ↦ w e = 0)]
  congr 1
  apply Finset.filter_congr
  intro w _
  simp only [Pi.add_apply, h1]
  generalize w e = a
  revert a; decide

theorem card_filter_zero_add_one (G : LoopMultigraph V E) (J : Finset E) (e : E) :
    ((Fl G J).filter fun w ↦ w e = 0).card + ((Fl G J).filter fun w ↦ w e = 1).card =
      (Fl G J).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Fl G J) (fun w : E → F₂ ↦ w e = 0)]
  congr 2
  apply Finset.filter_congr
  intro w _
  exact (F₂_ne_zero_iff _).symm

/-- The edge `e` lies in the support of some flow of `J` (it is not a bridge of `J`). -/
def NB (G : LoopMultigraph V E) (J : Finset E) (e : E) : Prop := ∃ w ∈ Fl G J, w e = 1

theorem card_filter_one_even (G : LoopMultigraph V E) (J : Finset E) (e : E)
    (h4 : (Fl G J).card = 4) : ((Fl G J).filter fun w ↦ w e = 1).card = 0 ∨
      ((Fl G J).filter fun w ↦ w e = 1).card = 2 := by
  by_cases h : NB G J e
  · obtain ⟨w₀, hw₀, h1⟩ := h
    have := card_filter_one_eq G J e hw₀ h1
    have := card_filter_zero_add_one G J e
    omega
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw h1 ↦ h ⟨w, hw, h1⟩

theorem card_filter_zero_of_not_NB (G : LoopMultigraph V E) (J : Finset E) {e : E}
    (h : ¬ NB G J e) : (Fl G J).filter (fun w ↦ w e = 0) = Fl G J := by
  rw [Finset.filter_true_of_mem]
  intro w hw
  by_contra h0
  exact h ⟨w, hw, (F₂_ne_zero_iff _).mp h0⟩

/-- Sum of a flow supported in `J` over the edges at a vertex. -/
theorem sum_inc_inter (G : LoopMultigraph V E) {J : Finset E} {w : E → F₂} (hw : w ∈ Fl G J)
    (y : V) : ∑ e ∈ inc G y, w e = ∑ e ∈ J ∩ inc G y, w e := by
  symm
  apply Finset.sum_subset Finset.inter_subset_right
  intro e he hne
  exact (mem_Fl.mp hw).2 e fun hJ ↦ hne (Finset.mem_inter.mpr ⟨hJ, he⟩)

theorem F₂_sum_eq_card (s : Finset E) (w : E → F₂) :
    ∑ e ∈ s, w e = ((s.filter fun e ↦ w e = 1).card : F₂) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  generalize w e = a
  revert a; decide

/-- At every vertex a flow is `1` on an even number of edges. -/
theorem flow_sum_inc_zero (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    {J : Finset E} {w : E → F₂} (hw : w ∈ Fl G J) (y : V) : ∑ e ∈ J ∩ inc G y, w e = 0 := by
  rw [← sum_inc_inter G hw, ← inflow_F₂ G hl]
  exact (mem_Fl.mp hw).1 y

/-- A flow that is `1` at an edge at `y` is `1` at a second edge at `y`. -/
theorem exists_other_one (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    {J : Finset E} {w : E → F₂} (hw : w ∈ Fl G J) {y : V} {e : E} (he : e ∈ J ∩ inc G y)
    (h1 : w e = 1) : ∃ e' ∈ J ∩ inc G y, e' ≠ e ∧ w e' = 1 := by
  by_contra hno
  push Not at hno
  have hs := flow_sum_inc_zero G hl hw y
  rw [← Finset.add_sum_erase _ _ he, Finset.sum_eq_zero, h1] at hs
  · rw [add_zero] at hs
    exact one_ne_zero hs
  · intro e' he'
    rw [Finset.mem_erase] at he'
    by_contra h
    exact hno e' he'.2 he'.1 ((F₂_ne_zero_iff _).mp h)

/-! ### Existence of flows equal to `1` off a connected subgraph -/

theorem exists_flow_one_off (G : LoopMultigraph V E) [Nonempty V] {J : Finset E} (h : Conn G J) :
    ∃ z : E → F₂, IsFlow G z ∧ ∀ e, e ∉ J → z e = 1 := by
  let ind : E → F₂ := fun e ↦ if e ∈ J then 0 else 1
  let s : V → F₂ := fun y ↦ inflow G ind y
  have hs : ∑ y, s y = 0 := sum_inflow_univ G ind
  obtain ⟨w, hw⟩ := exists_inflow_eq_of_connected (restrictTo G J) h s hs
  refine ⟨extendZero J w + ind, fun y ↦ ?_, fun e he ↦ ?_⟩
  · rw [inflow_add, inflow_extendZero, hw y]
    exact F₂_add_self _
  · simp [extendZero, he, ind]

/-- A `2`-factor whose complement carries a flow equal to `1` gives a nowhere-zero `F₂²`-flow,
hence a proper `3`-edge-colouring. -/
theorem false_of_even_flow (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : ∀ v, G.degree v = 3) (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) {J : Finset E}
    (h2 : ∀ y, dg G J y = 2) {z : E → F₂} (hz : IsFlow G z) (hz1 : ∀ e, e ∉ J → z e = 1) :
    False := by
  let ind : E → F₂ := fun e ↦ if e ∈ J then 1 else 0
  have hind : IsFlow G ind := fun y ↦ by
    rw [inflow_F₂ G hl, F₂_sum_eq_card]
    have : (inc G y).filter (fun e ↦ ind e = 1) = J ∩ inc G y := by
      ext e; by_cases he : e ∈ J <;> simp [ind, he]
    rw [this]
    have := h2 y
    unfold dg at this
    rw [this]; rfl
  let g : E → Color := fun e ↦ (z e, z e + ind e)
  have hg : IsNZFlow G g := by
    refine ⟨(isFlow_prod_iff G g).mpr ⟨hz, hz.add hind⟩, fun e he ↦ ?_⟩
    by_cases hJ : e ∈ J
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [g, ind, hJ, ite_true] at h1 h2
      change z e = 0 at h1
      change z e + 1 = 0 at h2
      rw [h1, zero_add] at h2
      exact one_ne_zero h2
    · have h1 := congrArg Prod.fst he
      change z e = 0 at h1
      rw [hz1 e hJ] at h1
      exact one_ne_zero h1
  exact hnc ⟨g, properOff_of_nzFlow_color G hc hg⟩

/-- A connected spanning subgraph in which every vertex has degree `2` (a Hamiltonian cycle)
gives a proper `3`-edge-colouring. -/
theorem false_of_ham (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : ∀ v, G.degree v = 3) (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) {J : Finset E}
    (hJ : Conn G J) (h2 : ∀ y, dg G J y = 2) : False := by
  have := nonempty_vertex_of_not_colourable G hnc
  obtain ⟨z, hz, hz1⟩ := exists_flow_one_off G hJ
  exact false_of_even_flow G hl hc hnc h2 hz hz1

/-! ### Loops -/

/-- A cubic multigraph with a loop has no nowhere-zero flow: the third half-edge at the loop's
vertex carries zero. -/
theorem nzCount_eq_zero_of_loop (G : LoopMultigraph V E) (hc : ∀ v, G.degree v = 3) {l : E}
    (hloop : G.endAt l 0 = G.endAt l 1) (A : Type u) [AddCommGroup A] : nzCount A G = 0 := by
  unfold nzCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨f, hf⟩
  set y := G.endAt l 0
  let h0 : G.halfEdgesAt y := ⟨(l, 0), rfl⟩
  let h1 : G.halfEdgesAt y := ⟨(l, 1), hloop.symm⟩
  have h01 : h0 ≠ h1 := fun h ↦ by
    have := congrArg (fun h : G.halfEdgesAt y ↦ h.1.2) h
    change (0 : Fin 2) = 1 at this
    exact absurd this (by decide)
  have hcard : ((Finset.univ.erase h0).erase h1).card = 1 := by
    rw [Finset.card_erase_of_mem (by simp [Ne.symm h01]), Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ]
    have := hc y
    unfold degree at this
    omega
  obtain ⟨h2, hh2⟩ := Finset.card_eq_one.mp hcard
  have hsum := hf.1 y
  rw [inflow_eq_sum_halfEdges, ← Finset.add_sum_erase _ _ (Finset.mem_univ h0),
    ← Finset.add_sum_erase _ _ (by simp [Ne.symm h01] : h1 ∈ Finset.univ.erase h0), hh2,
    Finset.sum_singleton] at hsum
  have hv0 : hval f h0.1 = -f l := by simp [hval, h0]
  have hv1 : hval f h1.1 = f l := by simp [hval, h1]
  rw [hv0, hv1, neg_add_cancel_left] at hsum
  exact hval_ne_zero hf.2 h2.1 hsum

end GraphPuzzles.FlowPolynomial
