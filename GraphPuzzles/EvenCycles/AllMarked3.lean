module

public import GraphPuzzles.EvenCycles.AllMarked2

@[expose] public section

/-!
# Lemma 4.1 (`lem:all-marked`), part 3: the edges of a lifted cycle

The lifted cycle of a circuit `C` consists of one path through the mark of every edge of `C`
and, for every vertex `w` of `C`, the edge of `T_w` opposite the dart of `w` whose edge is not
in `C` (`kC`). Every vertex of `C` occurs exactly once in the Euler tour, because it has degree
two in `C`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

theorem fin3_pair_compl :
    ∀ D : Finset (Fin 3), D.card = 2 → ∀ k, (k ∈ D ↔ k ≠ -(∑ i ∈ D, i)) := by decide

theorem fin3_pair_eq {a c : Fin 3} (hac : a ≠ c) {D : Finset (Fin 3)} (hD : D.card = 2)
    (ha : a ∈ D) (hc : c ∈ D) : ∑ i ∈ D, i = a + c := by
  have hsub : ({a, c} : Finset (Fin 3)) ⊆ D := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have : ({a, c} : Finset (Fin 3)) = D :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hD, Finset.card_pair hac])
  rw [← this, Finset.sum_pair hac]

theorem restricted_degree {VV EE : Type*} [Fintype VV] [Fintype EE] [DecidableEq VV]
    [DecidableEq EE] {H : LoopMultigraph VV EE} (C : H.OrdinaryCircuit) (w : VV) :
    C.restricted.degree w = H.degreeIn C.edges w := by
  classical
  unfold LoopMultigraph.degree LoopMultigraph.degreeIn
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun h ↦ ⟨(h.1.1.1, h.1.2), ?_⟩
      invFun := fun x ↦ ⟨(⟨x.1.1, ?_⟩, x.1.2), ?_⟩
      left_inv := fun h ↦ rfl
      right_inv := fun x ↦ rfl }
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨h.1.1.2, h.2⟩
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp x.2).1).1
  · exact (Finset.mem_filter.mp x.2).2

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

open Frame

/-- The dart at `w` whose edge is not in `S` (for `w` of degree two in `S`). -/
noncomputable def kC (S : Finset F.EK) (w : F.VK) : Fin 3 := -(∑ k ∈ dartsIn S w.1 w.2, k)

theorem kC_eq {S : Finset F.EK} {w : F.VK} (hcard : (dartsIn S w.1 w.2).card = 2) {a c : Fin 3}
    (hac : a ≠ c) (ha : (edgeOf (w.1, a) w.2).1 ∈ S) (hc : (edgeOf (w.1, c) w.2).1 ∈ S) :
    kC S w = -(a + c) := by
  unfold kC
  rw [fin3_pair_eq hac hcard (mem_dartsIn.mpr ha) (mem_dartsIn.mpr hc)]

theorem kC_not_mem {S : Finset F.EK} {w : F.VK} (hcard : (dartsIn S w.1 w.2).card = 2) :
    kC S w ∉ dartsIn S w.1 w.2 := by
  intro h
  exact ((fin3_pair_compl _ hcard _).mp h) rfl

theorem mem_dartsIn_of_ne_kC {S : Finset F.EK} {w : F.VK} (hcard : (dartsIn S w.1 w.2).card = 2)
    {k : Fin 3} (hk : k ≠ kC S w) : k ∈ dartsIn S w.1 w.2 :=
  (fin3_pair_compl _ hcard _).mpr hk

variable (hcub : F.Cubic)

include hcub in
theorem card_dartsIn_supp (C : F.toLMG.OrdinaryCircuit) {w : F.VK}
    (hw : w ∈ F.toLMG.edgeSupport C.edges) : (dartsIn C.edges w.1 w.2).card = 2 := by
  rw [card_dartsIn hcub, C.twoRegular w hw]

theorem dartsIn_eq_empty (C : F.toLMG.OrdinaryCircuit) {w : F.VK}
    (hw : w ∉ F.toLMG.edgeSupport C.edges) : dartsIn C.edges w.1 w.2 = ∅ := by
  ext k
  simp only [mem_dartsIn, Finset.notMem_empty, iff_false]
  intro h
  apply hw
  rw [LoopMultigraph.mem_edgeSupport_iff]
  exact ⟨_, h, _, endAt_edgeOf (w.1, k) w.2⟩

variable {C : F.toLMG.OrdinaryCircuit} (T : C.restricted.EulerTour)

theorem eP_mem (p : T.Pos) : eP T p ∈ C.edges := (T.edge p).2

include hcub in
theorem edgeOf_δP (p : T.Pos) : edgeOf (δP T p) (F.ed_vs _ _) = (eP T p, T.depart p) :=
  edgeOf_ed hcub _ _

include hcub in
theorem edgeOf_αP (p : T.Pos) :
    edgeOf (αP T p) (F.ed_vs _ _) = (eP T p, Fin.rev (T.depart p)) :=
  edgeOf_ed hcub _ _

include hcub in
theorem αP_ne_δP_next (p : T.Pos) : αP T p ≠ δP T (T.next p) := by
  intro h
  have h1 := (edgeOf_δP hcub T (T.next p)).symm.trans
    ((edgeOf_congr h (F.ed_vs _ _) (F.ed_vs _ _)).symm.trans (edgeOf_αP hcub T p))
  have hpn : T.next p = p := eP_injective T (congrArg Prod.fst h1)
  have h2 := αP_fst T p
  rw [hpn, αP_eq] at h2
  exact F.loopless _ (F.ed_vs _ _) (hcub _ (F.ed_vs _ _)) h2

theorem vertexAt_mem (q : T.Pos) : T.vertexAt q ∈ F.toLMG.edgeSupport C.edges := by
  rw [LoopMultigraph.mem_edgeSupport_iff]
  exact ⟨eP T q, eP_mem T q, T.depart q, rfl⟩

theorem vertexAt_fst (q : T.Pos) : (T.vertexAt q).1 = (δP T q).1 := rfl

include hcub in
theorem card_occurrence {w : F.VK} (hw : w ∈ F.toLMG.edgeSupport C.edges) :
    Fintype.card (T.Occurrence w) = 1 := by
  have := T.degree_eq_two_mul_card_occurrence w
  rw [restricted_degree, C.twoRegular w hw] at this
  omega

include hcub in
theorem vertexAt_injective {q q' : T.Pos} (h : T.vertexAt q = T.vertexAt q') : q = q' := by
  have hc := card_occurrence hcub T (vertexAt_mem T q)
  have := Fintype.card_le_one_iff.mp hc.le ⟨q, rfl⟩ ⟨q', h.symm⟩
  exact congrArg Subtype.val this

include hcub in
theorem tri_at (p : T.Pos) :
    ((s(P.ν (αP T p), P.ν (δP T (T.next p))), tP (P := P) T p) : SEdge N) =
      P.triE (T.vertexAt (T.next p)).1 (kC C.edges (T.vertexAt (T.next p))) := by
  have hne : (αP T p).2 ≠ (δP T (T.next p)).2 := fun h ↦
    αP_ne_δP_next hcub T p (Prod.ext (αP_fst T p) h)
  have hw : (T.vertexAt (T.next p)).1 = (αP T p).1 := (αP_fst T p).symm
  have hk : kC C.edges (T.vertexAt (T.next p)) = -((αP T p).2 + (δP T (T.next p)).2) := by
    refine kC_eq (card_dartsIn_supp hcub C (vertexAt_mem T _)) hne ?_ ?_
    · have := edgeOf_αP hcub T p
      rw [← edgeOf_congr (Prod.ext hw rfl : ((T.vertexAt (T.next p)).1, (αP T p).2) = αP T p)
        (T.vertexAt (T.next p)).2 (F.ed_vs _ _)] at this
      rw [this]; exact eP_mem T p
    · have := edgeOf_δP hcub T (T.next p)
      rw [← edgeOf_congr (Prod.ext rfl rfl : ((T.vertexAt (T.next p)).1, (δP T (T.next p)).2) =
        δP T (T.next p)) (T.vertexAt (T.next p)).2 (F.ed_vs _ _)] at this
      rw [this]; exact eP_mem T _
  rw [hk, hw, P.triE_third hne]
  have h2 : δP T (T.next p) = ((αP T p).1, (δP T (T.next p)).2) :=
    Prod.ext (αP_fst T p).symm rfl
  rw [← h2]
  rfl

include hcub in
theorem tri_sum :
    ∑ p, ((s(P.ν (αP T p), P.ν (δP T (T.next p))), tP (P := P) T p) ::ₘ 0 : SGraph N) =
      ∑ w ∈ F.toLMG.edgeSupport C.edges, (P.triE w.1 (kC C.edges w) ::ₘ 0) := by
  refine Finset.sum_bij (fun p _ ↦ T.vertexAt (T.next p)) (fun p _ ↦ vertexAt_mem T _)
    (fun p _ q _ h ↦ (finRotate _).injective (vertexAt_injective hcub T h)) ?_
    (fun p _ ↦ by rw [tri_at hcub T p])
  intro w hw
  have hc := card_occurrence hcub T hw
  obtain ⟨⟨q, hq⟩⟩ : Nonempty (T.Occurrence w) := Fintype.card_pos_iff.mp (by omega)
  exact ⟨T.prev q, Finset.mem_univ _, by
    show T.vertexAt (T.next (T.prev q)) = w
    rw [T.next_prev]; exact hq⟩

theorem mark_sum (b r : F.EK → F₂) :
    ∑ p, P.markPart (eP T p) (b (eP T p)) (r (eP T p)) =
      ∑ e ∈ C.edges, P.markPart e (b e) (r e) := by
  rw [← Finset.sum_coe_sort C.edges]
  exact Equiv.sum_comp T.edge (fun e ↦ P.markPart e.1 (b e.1) (r e.1))

variable (hP : WF F P) (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true)

include hcub hP hM in
/-- **The edges of a lifted cycle.** -/
theorem lift_edges' (b r : F.EK → F₂) : (lift hcub hP hM T b r).edges =
    ∑ e ∈ C.edges, P.markPart e (b e) (r e) +
      ∑ w ∈ F.toLMG.edgeSupport C.edges, (P.triE w.1 (kC C.edges w) ::ₘ 0) := by
  rw [lift_edges, Finset.sum_add_distrib, mark_sum, tri_sum hcub]

theorem sgn_markPart (e : F.EK) (b r : F₂) :
    sgn (P.markPart e b r) = if P.kp e.1 = 0 then b + r else P.ε e.1 + b := by
  unfold markPart
  split_ifs <;> simp [sgn]

end Pres

end GraphPuzzles.EvenCycles
