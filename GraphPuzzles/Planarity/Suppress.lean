module

public import GraphPuzzles.Planarity.Split

@[expose] public section

/-!
# Suppressing a vertex of degree two reflects planarity

If `w` has degree two and `e = wx` is one of its edges, then `G / e` is `G` with `w` suppressed,
and `G` is planar as soon as `G / e` is (subdividing an edge keeps planarity).  At the merged
vertex of a planar rotation of `G / e` the only dart coming from `w` is a run of length one, so
`isPlanar_of_split` applies.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- A third half-edge at a vertex of degree two is one of the other two. -/
theorem eq_of_degree_two {v : V} (hv : G.degree v = 2) {a b c : HalfEdge E}
    (ha : G.vertex a = v) (hb : G.vertex b = v) (hc : G.vertex c = v) (hab : a ≠ b)
    (hca : c ≠ a) : c = b := by
  by_contra hcb
  have h2 : 2 < (Finset.univ : Finset (G.halfEdgesAt v)).card :=
    Finset.two_lt_card.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, ⟨b, hb⟩, Finset.mem_univ _, ⟨c, hc⟩,
      Finset.mem_univ _, fun h ↦ hab (congrArg Subtype.val h),
      fun h ↦ hca (congrArg Subtype.val h).symm, fun h ↦ hcb (congrArg Subtype.val h).symm⟩
  rw [Finset.card_univ] at h2
  unfold LoopMultigraph.degree at hv
  omega

/-- A vertex of degree at least two has a half-edge other than a given one. -/
theorem exists_other_dart {v : V} (hv : 2 ≤ G.degree v) (a : HalfEdge E) (ha : G.vertex a = v) :
    ∃ d, d ≠ a ∧ G.vertex d = v := by
  have : 1 < Fintype.card (G.halfEdgesAt v) := hv
  obtain ⟨⟨d, hd⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card this ⟨a, ha⟩
  exact ⟨d, fun h ↦ hne (Subtype.ext h), hd⟩

/-- **Suppression reflects planarity.** If the end `w = endAt e (rev i)` of the non-loop edge
`e` has degree two and the other end has degree at least two, then `G` is planar when `G / e`
(which is `G` with `w` suppressed) is planar. -/
theorem isPlanar_of_isPlanar_contract_of_degree_two {e : E} {i : Fin 2}
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) (hw : G.degree (G.endAt e (Fin.rev i)) = 2)
    (hq : 2 ≤ G.degree (G.endAt e i)) (hH : IsPlanar (contract G e i he)) : IsPlanar G := by
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hH
  have hmv : ∀ g, mergeVertex he g = mergeVertex he (G.endAt e i) ↔
      g = G.endAt e i ∨ g = G.endAt e (Fin.rev i) := by
    intro g
    rw [mergeVertex_eq_iff]
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
  have hoff : ∀ g g', g ≠ G.endAt e i → g ≠ G.endAt e (Fin.rev i) →
      mergeVertex he g = mergeVertex he g' → g = g' := by
    intro g g' h1 h2 h
    rcases (mergeVertex_eq_iff he g g').mp h with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h1
    · exact absurd h h2
  -- the other dart at `w`
  have hvw : G.vertex (e, Fin.rev i) = G.endAt e (Fin.rev i) := rfl
  obtain ⟨dw, hdw, hdwv⟩ := exists_other_dart (by rw [hw]) _ hvw
  have hdw1 : dw.1 ≠ e := by
    intro h
    obtain ⟨g, k⟩ := dw
    simp only at h
    subst h
    by_cases hk : k = i
    · subst hk; exact he hdwv
    · have : k = Fin.rev i := by
        revert hk; generalize k = k; fin_cases i <;> fin_cases k <;> simp
      subst this; exact hdw rfl
  -- the other dart at `x`
  obtain ⟨dx, hdx, hdxv⟩ := exists_other_dart hq (e, i) rfl
  have hdx1 : dx.1 ≠ e := by
    intro h
    obtain ⟨g, k⟩ := dx
    simp only at h
    subst h
    by_cases hk : k = i
    · subst hk; exact hdx rfl
    · have : k = Fin.rev i := by
        revert hk; generalize k = k; fin_cases i <;> fin_cases k <;> simp
      subst this; exact he hdxv.symm
  set u : HalfEdge {f // f ≠ e} := (⟨dw.1, hdw1⟩, dw.2) with hu
  set ux : HalfEdge {f // f ≠ e} := (⟨dx.1, hdx1⟩, dx.2) with hux
  have hlu : G.vertex (liftDart e u) = G.endAt e (Fin.rev i) := hdwv
  have hlux : G.vertex (liftDart e ux) = G.endAt e i := hdxv
  -- `u` is the only dart of `G / e` coming from `w`
  have huniq : ∀ h, G.vertex (liftDart e h) = G.endAt e (Fin.rev i) → h = u := by
    intro h hh
    have hne : liftDart e h ≠ (e, Fin.rev i) := fun h' ↦ h.1.2 (congrArg Prod.fst h')
    have := eq_of_degree_two hw hvw hdwv hh hdw.symm hne
    obtain ⟨⟨g, hg⟩, k⟩ := h
    simp only [liftDart] at this
    rw [hu]
    subst this
    rfl
  have hmerged : ∀ h, (contract G e i he).vertex h = mergeVertex he (G.endAt e i) →
      G.vertex (liftDart e h) = G.endAt e i ∨ G.vertex (liftDart e h) = G.endAt e (Fin.rev i) :=
    fun h hh ↦ (hmv _).mp hh
  have hvu : (contract G e i he).vertex u = mergeVertex he (G.endAt e i) := by
    rw [contract_vertex, hlu]
    exact ((hmv _).mpr (Or.inr rfl))
  have hvux : (contract G e i he).vertex ux = mergeVertex he (G.endAt e i) := by
    rw [contract_vertex, hlux]
  have hxw : G.endAt e i ≠ G.endAt e (Fin.rev i) := he
  have hrot : ρ.rot u ≠ u := by
    intro hfix
    obtain ⟨k, hk⟩ := ρ.sameCycle u ux (hvu.trans hvux.symm)
    rw [Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hk
    have := congrArg (fun h ↦ G.vertex (liftDart e h)) hk
    rw [hlu, hlux] at this
    exact hxw this.symm
  have hlrot : G.vertex (liftDart e (ρ.rot u)) = G.endAt e i := by
    rcases hmerged _ ((ρ.vertex_rot u).trans hvu) with h | h
    · exact h
    · exact absurd (huniq _ h) hrot
  set w' := ρ.rot⁻¹ u with hw'
  have hrw' : ρ.rot w' = u := by rw [hw']; exact Equiv.apply_symm_apply ρ.rot u
  have hw'u : w' ≠ u := fun h ↦ hrot (h ▸ hrw')
  have hvw' : (contract G e i he).vertex w' = mergeVertex he (G.endAt e i) := by
    rw [← ρ.vertex_rot w', hrw', hvu]
  have hlw' : G.vertex (liftDart e w') = G.endAt e i := by
    rcases hmerged _ hvw' with h | h
    · exact h
    · exact absurd (huniq _ h) hw'u
  refine isPlanar_of_split ρ hρ u w' hlu hlrot hlw' (by rw [hrw', hlu]) ?_
  intro h hhu hhw
  by_cases hv : (contract G e i he).vertex h = mergeVertex he (G.endAt e i)
  · have h1 : G.vertex (liftDart e h) = G.endAt e i := by
      rcases hmerged _ hv with h' | h'
      · exact h'
      · exact absurd (huniq _ h') hhu
    have h2 : G.vertex (liftDart e (ρ.rot h)) = G.endAt e i := by
      rcases hmerged _ ((ρ.vertex_rot h).trans hv) with h' | h'
      · exact h'
      · exfalso
        apply hhw
        rw [hw', ← huniq _ h']
        exact (Equiv.symm_apply_apply ρ.rot h).symm
    rw [h1, h2]
  · have hn1 : G.vertex (liftDart e h) ≠ G.endAt e i := fun h' ↦ hv (by rw [contract_vertex, h'])
    have hn2 : G.vertex (liftDart e h) ≠ G.endAt e (Fin.rev i) := fun h' ↦
      hv (by rw [contract_vertex, h']; exact (hmv _).mpr (Or.inr rfl))
    exact (hoff _ _ hn1 hn2 ((ρ.vertex_rot h).symm)).symm

end GraphPuzzles.Planarity
