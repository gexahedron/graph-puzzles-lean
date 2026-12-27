module

public import GraphPuzzles.Graph.Boundary
public import GraphPuzzles.RemovableCircuits.WeightedCover

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The weighted statement

A minimal contra pair with weights one and two on a bridgeless cubic graph is connected, its
light edges form either one circuit through all vertices, which gives a faithful cover, or two
induced circuits, which are a display. The theorem on displays leaves the Petersen pair.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Weighted

open LoopMultigraph
open scoped BigOperators

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {w : E → ℕ}

/-- The part of a cover in some components of the graph. -/
theorem filter_part {L : List G.OrdinaryCircuit} {c : V → Bool}
    (hc : ∀ e, c (G.endAt e 0) = c (G.endAt e 1)) (b : Bool) (e : E) :
    ((L.filter fun C ↦ decide (∃ f ∈ C.edges, c (G.endAt f 0) = b)).filter
      fun C ↦ decide (e ∈ C.edges)).length =
      if c (G.endAt e 0) = b then (L.filter fun C ↦ decide (e ∈ C.edges)).length else 0 := by
  rw [List.filter_filter]
  split_ifs with h
  · congr 1
    apply List.filter_congr
    intro C _
    by_cases he : e ∈ C.edges
    · have : ∃ f ∈ C.edges, c (G.endAt f 0) = b := ⟨e, he, h⟩
      simp [he, this]
    · simp [he]
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro C _ hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨he, f, hf, hfb⟩ := hC
    exact h ((circuit_const C c (fun e _ ↦ hc e) (mem_support he 0) (mem_support hf 0)).trans hfb)

/-- A minimal contra pair is connected. -/
theorem isConnected (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) : G.IsConnected := by
  intro c hc x y
  by_contra hxy
  have hend : ∀ e i, c (G.endAt e i) = c (G.endAt e 0) := by
    intro e i
    fin_cases i
    · rfl
    · exact (hc e).symm
  obtain ⟨s, a, hsx, hs⟩ := exists_heavy h3 hb hw hM.admissible.1 x
  obtain ⟨t, b, hty, ht⟩ := exists_heavy h3 hb hw hM.admissible.1 y
  obtain ⟨L₁, h₁⟩ := hM.deletable s hs
  obtain ⟨L₂, h₂⟩ := hM.deletable t ht
  have hs0 : c (G.endAt s 0) = c x := by rw [← hsx, hend s a]
  have ht0 : c (G.endAt t 0) = c y := by rw [← hty, hend t b]
  refine hM.noCover
    ⟨(L₁.filter fun C ↦ decide (∃ f ∈ C.edges, c (G.endAt f 0) = c y)) ++
      (L₂.filter fun C ↦ decide (∃ f ∈ C.edges, c (G.endAt f 0) = c x)), ?_⟩
  intro e
  rw [List.filter_append, List.length_append, filter_part hc, filter_part hc, h₁ e, h₂ e]
  by_cases hex : c (G.endAt e 0) = c x
  · have hey : c (G.endAt e 0) ≠ c y := fun h ↦ hxy (hex.symm.trans h)
    have het : e ≠ t := by rintro rfl; exact hey ht0
    simp [hex, hxy, Function.update_of_ne het]
  · have hey : c (G.endAt e 0) = c y := by
      revert hex hxy
      cases c (G.endAt e 0) <;> cases c x <;> cases c y <;> simp
    have hes : e ≠ s := by rintro rfl; exact hex hs0
    simp [hey, Ne.symm hxy, Function.update_of_ne hes]

/-- The light edges. -/
def light (w : E → ℕ) : Finset E := Finset.univ.filter fun e ↦ w e = 1

theorem mem_light {e : E} : e ∈ light w ↔ w e = 1 := by simp [light]

/-- The light edges form a 2-factor. -/
theorem degreeIn_light (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) (x : V) :
    G.degreeIn (light w) x = 2 := by
  obtain ⟨s, a, hsx, hs⟩ := exists_heavy h3 hb hw hM.admissible.1 x
  have : ((inc G x).filter fun h ↦ h.1 ∈ light w) = (inc G x).erase (s, a) := by
    ext ⟨e, b⟩
    simp only [Finset.mem_filter, Finset.mem_erase, mem_light]
    constructor
    · rintro ⟨he, h1⟩
      refine ⟨?_, he⟩
      rintro h
      have hes : e = s := congrArg Prod.fst h
      rw [hes] at h1
      omega
    · rintro ⟨hne, he⟩
      refine ⟨he, light_of_adjacent h3 hb hw hM hs ?_ ((mem_inc.mp he).trans hsx.symm)⟩
      rintro rfl
      exact hne (congrArg (Prod.mk e) (inc_inj (noLoop h3 hb) he (mem_inc.mpr hsx)))
  rw [degreeIn_eq, this, Finset.card_erase_of_mem (mem_inc.mpr hsx), card_inc, h3]

section TwoFactor

variable (h2 : ∀ x, G.degreeIn (light w) x = 2)
include h2

theorem light_even : G.IsEvenEdgeSet (light w) := by
  rw [G.isEvenEdgeSet_iff_even_degree]
  intro x
  rw [h2 x]
  decide

/-- Every vertex lies on a light circuit. -/
theorem exists_light_circuit (x : V) :
    ∃ C : G.OrdinaryCircuit, C.edges ⊆ light w ∧ x ∈ G.edgeSupport C.edges := by
  obtain ⟨L, hL⟩ := G.decompose_even_edge_set_ordinary _ (light_even h2)
  have hx : x ∈ G.edgeSupport (light w) :=
    (G.degreeIn_pos_iff_mem_edgeSupport _ _).mp (by rw [h2 x]; omega)
  obtain ⟨e, he, i, rfl⟩ := G.mem_edgeSupport_iff.mp hx
  have hpos : 0 < (L.filter fun C ↦ e ∈ C.edges).length := by rw [hL e]; simp [he]
  obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter, decide_eq_true_eq] at hC
  refine ⟨C, fun f hf ↦ ?_, mem_support hC.2 i⟩
  by_contra hfl
  have h0 := hL f
  rw [ite_eq_right hfl, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
  exact h0 C hC.1 (by simpa using hf)

theorem light_closed {C : G.OrdinaryCircuit} (hC : C.edges ⊆ light w) {e : E} {i : Fin 2}
    (he : w e = 1) (hx : G.endAt e i ∈ G.edgeSupport C.edges) : e ∈ C.edges := by
  have h1 := C.twoRegular _ hx
  have h0 := h2 (G.endAt e i)
  rw [degreeIn_eq] at h0 h1
  have hsub : ((inc G (G.endAt e i)).filter fun h ↦ h.1 ∈ C.edges) ⊆
      (inc G (G.endAt e i)).filter fun h ↦ h.1 ∈ light w :=
    Finset.monotone_filter_right _ fun h _ hh ↦ hC hh
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have : (e, i) ∈ (inc G (G.endAt e i)).filter fun h ↦ h.1 ∈ light w :=
    Finset.mem_filter.mpr ⟨mem_inc.mpr rfl, mem_light.mpr he⟩
  rw [← heq] at this
  exact (Finset.mem_filter.mp this).2

/-- No light edge leaves a light circuit. -/
theorem light_not_cut {C : G.OrdinaryCircuit} (hC : C.edges ⊆ light w) {e : E}
    (he : w e = 1) :
    G.endAt e 0 ∈ G.edgeSupport C.edges ↔ G.endAt e 1 ∈ G.edgeSupport C.edges :=
  ⟨fun h ↦ mem_support (light_closed h2 hC he h) 1,
    fun h ↦ mem_support (light_closed h2 hC he h) 0⟩

/-- One light circuit through all vertices: the two alternate matchings on it, together with
the heavy edges, give a faithful cover. -/
theorem cover_of_hamiltonian (h3 : ∀ v, G.degree v = 3) (hw : ∀ e, w e = 1 ∨ w e = 2)
    (C : G.OrdinaryCircuit) (hC : C.edges ⊆ light w) (hV : ∀ x, x ∈ G.edgeSupport C.edges) :
    ∃ L, IsFaithfulCover G w L := by
  have hdeg : ∀ x, G.degreeIn Finset.univ x = 3 := by
    intro x
    rw [degreeIn_eq]
    simp [card_inc, h3]
  have hcard : ((Fintype.card V : ℕ) : F₂) = 0 := by
    rw [ZMod.natCast_eq_zero_iff_even]
    have h := G.sum_degreeIn Finset.univ
    simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    rw [Nat.even_iff]
    omega
  obtain ⟨J, hJ, hbJ⟩ := G.exists_boundary_eq (light w) (fun _ ↦ 1) (by
    intro c hc
    obtain ⟨e, he⟩ := C.nonempty
    have hconst : ∀ x, c x = c (G.endAt e 0) := fun x ↦
      circuit_const C c (fun f hf ↦ hc f (hC hf)) (hV x) (hV _)
    simp [hconst, hcard])
  have hbU : ∀ x, G.boundary Finset.univ x = 1 := by
    intro x
    have h := G.degreeIn_cast Finset.univ x
    rw [hdeg] at h
    unfold LoopMultigraph.boundary
    rw [← h]
    decide
  have hF : ∀ x, G.boundary (light w) x = 0 := light_even h2
  have hbM : ∀ x, G.boundary (Finset.univ \ light w) x = 1 := by
    intro x
    rw [G.boundary_sdiff (Finset.subset_univ _), hbU, hF, add_zero]
  have hdis : ∀ K ⊆ light w, Disjoint K (Finset.univ \ light w) := fun K hK ↦
    Finset.disjoint_of_subset_left hK Finset.disjoint_sdiff
  obtain ⟨L₁, h₁⟩ := G.decompose_even_edge_set_ordinary (J ∪ (Finset.univ \ light w)) (by
    intro x
    exact (G.boundary_union _ _ (hdis J hJ) x).trans (by rw [hbJ, hbM]; decide))
  obtain ⟨L₂, h₂⟩ := G.decompose_even_edge_set_ordinary
    ((light w \ J) ∪ (Finset.univ \ light w)) (by
    intro x
    exact (G.boundary_union _ _ (hdis _ Finset.sdiff_subset) x).trans (by
      rw [G.boundary_sdiff hJ, hF, hbJ, hbM]; decide))
  refine ⟨L₁ ++ L₂, fun e ↦ ?_⟩
  rw [List.filter_append, List.length_append, h₁ e, h₂ e]
  rcases hw e with h | h
  · have he : e ∈ light w := mem_light.mpr h
    by_cases heJ : e ∈ J <;> simp [he, heJ, h]
  · have he : e ∉ light w := by rw [mem_light]; omega
    have heJ : e ∉ J := fun h ↦ he (hJ h)
    simp [he, heJ, h]

end TwoFactor

/-- The light edges of a minimal contra pair are the rim edges of a display. -/
theorem exists_display (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) :
    ∃ D : Display G, ∀ e, e ∈ D.rim ↔ w e = 1 := by
  have h2 := degreeIn_light h3 hb hw hM
  obtain ⟨x₀⟩ : Nonempty V := by
    by_contra hV
    exact hM.noCover ⟨[], fun e ↦ (hV ⟨G.endAt e 0⟩).elim⟩
  have hcut : ∀ C : G.OrdinaryCircuit, C.edges ⊆ light w →
      ∀ e ∈ cutEdges G (G.edgeSupport C.edges), w e = 2 := fun C hC e he ↦
    (hw e).resolve_left fun h ↦ mem_cutEdges.mp he (light_not_cut h2 hC h)
  obtain ⟨A, hA, hxA⟩ := exists_light_circuit h2 x₀
  obtain ⟨s, a, hsx, hs⟩ := exists_heavy h3 hb hw hM.admissible.1 x₀
  by_cases hsA : s ∈ cutEdges G (G.edgeSupport A.edges)
  · have hallA : ∀ t, w t = 2 → t ∈ cutEdges G (G.edgeSupport A.edges) := fun t ht ↦
      heavy_cut_iff h3 hb hw hM hs ht (hcut A hA) hsA
    obtain ⟨y, hyA, hys⟩ : ∃ y, y ∉ G.edgeSupport A.edges ∧ ∃ i, G.endAt s i = y := by
      have := mem_cutEdges.mp hsA
      by_cases h0 : G.endAt s 0 ∈ G.edgeSupport A.edges
      · exact ⟨_, fun h1 ↦ this (iff_of_true h0 h1), 1, rfl⟩
      · exact ⟨_, h0, 0, rfl⟩
    obtain ⟨B, hB, hyB⟩ := exists_light_circuit h2 y
    have hdisj : ∀ x, x ∈ G.edgeSupport A.edges → x ∉ G.edgeSupport B.edges := by
      intro x hx hxB
      have h := circuit_const B (fun z ↦ z ∈ G.edgeSupport A.edges)
        (fun e he ↦ propext (light_not_cut h2 hA (mem_light.mp (hB he)))) hxB hyB
      exact hyA (h.mp hx)
    have hsB : s ∈ cutEdges G (G.edgeSupport B.edges) := by
      rw [mem_cutEdges]
      have h1 := mem_cutEdges.mp hsA
      obtain ⟨i, hi⟩ := hys
      have h0 := hdisj (G.endAt s 0)
      have h1' := hdisj (G.endAt s 1)
      rw [← hi] at hyA hyB
      fin_cases i
      · simp only [Fin.zero_eta] at hyA hyB
        tauto
      · simp only [Fin.mk_one] at hyA hyB
        tauto
    have hallB : ∀ t, w t = 2 → t ∈ cutEdges G (G.edgeSupport B.edges) := fun t ht ↦
      heavy_cut_iff h3 hb hw hM hs ht (hcut B hB) hsB
    have hcover : ∀ x, x ∈ G.edgeSupport A.edges ∨ x ∈ G.edgeSupport B.edges := by
      intro x
      obtain ⟨t, i, hi, ht⟩ := exists_heavy h3 hb hw hM.admissible.1 x
      have a1 := mem_cutEdges.mp (hallA t ht)
      have b1 := mem_cutEdges.mp (hallB t ht)
      have h0 := hdisj (G.endAt t 0)
      have h1 := hdisj (G.endAt t 1)
      rw [← hi]
      fin_cases i
      · change G.endAt t 0 ∈ _ ∨ G.endAt t 0 ∈ _
        tauto
      · change G.endAt t 1 ∈ _ ∨ G.endAt t 1 ∈ _
        tauto
    refine ⟨⟨A, B, hdisj, hcover, ?_, ?_⟩, ?_⟩
    · intro e he
      refine light_closed h2 hA (i := 0) ((hw e).resolve_right fun h ↦ ?_) (he 0)
      exact mem_cutEdges.mp (hallA e h) (iff_of_true (he 0) (he 1))
    · intro e he
      refine light_closed h2 hB (i := 0) ((hw e).resolve_right fun h ↦ ?_) (he 0)
      exact mem_cutEdges.mp (hallB e h) (iff_of_true (he 0) (he 1))
    · intro e
      simp only [Display.rim, Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact mem_light.mp (hA h)
        · exact mem_light.mp (hB h)
      · intro h
        exact (hcover (G.endAt e 0)).imp (light_closed h2 hA h) (light_closed h2 hB h)
  · refine (hM.noCover (cover_of_hamiltonian h2 h3 hw A hA fun x ↦ ?_)).elim
    have h := isConnected h3 hb hw hM (fun z ↦ decide (z ∈ G.edgeSupport A.edges)) (by
      intro e
      rw [decide_eq_decide]
      rcases hw e with h | h
      · exact light_not_cut h2 hA h
      · by_contra hne
        exact hsA (heavy_cut_iff h3 hb hw hM h hs (hcut A hA) (mem_cutEdges.mpr hne))) x x₀
    rw [decide_eq_decide] at h
    exact h.mpr hxA

/-- **The weighted statement**: the theorem on displays implies the theorem on minimal contra
pairs. -/
theorem weightedStatement (hD : DisplayStatement.{u, v}) : WeightedStatement.{u, v} := by
  intro V E _ _ _ _ G w h3 hb hw hM
  obtain ⟨D, hrim⟩ := exists_display h3 hb hw hM
  rcases hD G D h3 (noLoop h3 hb) with ⟨f, hf⟩ | ⟨C, hC⟩
  · refine ⟨f, fun e ↦ ?_⟩
    unfold petersenWeight
    split_ifs with h
    · exact (hrim e).mp ((hf e).mpr h)
    · exact (hw e).resolve_left fun h1 ↦ h ((hf e).mp ((hrim e).mpr h1))
  · refine (hM.noRemovable ⟨C, ?_⟩).elim
    have heq : (C.edges.filter fun e ↦ w e = 1) = C.edges ∩ D.rim := by
      ext e
      simp [hrim]
    rw [heq]
    exact bridgeless_of_twoConnected hC

end Weighted
end RemovableCircuits
end GraphPuzzles
