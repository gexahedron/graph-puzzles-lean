module

public import GraphPuzzles.PrimitiveSnark.JunctionIso
public import GraphPuzzles.PrimitiveSnark.IsoMain

@[expose] public section

/-!
# Primitive snarks: junctions, reductions and bicritical snarks

The junction lane of the formalization of *Graph Puzzles IV.5* (Section 2 of the paper).

* The junction `M * N` of two `k`-poles is a cubic graph with `|V(M)| + |V(N)|` vertices, and
  its colourings are the pairs of colourings of `M` and `N` agreeing on matched free ends.
* For a cubic graph `G` and `X ⊆ V(G)`, `M_X` is a `|δ(X)|`-pole without isolated edges, and
  `G = M_X * M_Y` for the natural bijection of free ends.
* The explicit junction `attachPole` agrees with the junction; an isomorphism of the left
  multipole induces an isomorphism of junctions; isomorphic multipoles are `k`-poles together.
* The `k`-pole of a `k`-reduction has `k mod 2` vertices.
* **A snark is irreducible if and only if it is bicritical** (with the definitions of
  Karabáš–Máčajová–Nedela; Nedela–Škoviera, Theorem 4.4(c) and Corollary 4.6).
* Decompositions at an edge cut transport along isomorphisms.
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph

section junction
variable {M N P M' G G' : FinGraph} {k : ℕ}

theorem junction_isCubicGraph (hM : IsKPole M k) (hN : IsKPole N k) (σ : freeEnds M ≃ freeEnds N) :
    IsCubicGraph (junction M N σ) :=
  ⟨JunctionAux.junction_isClosed, JunctionAux.junction_isCubic hM.1 hN.1⟩

theorem junction_card (hM : IsKPole M k) (hN : IsKPole N k) (σ : freeEnds M ≃ freeEnds N) :
    (junction M N σ).Vs.card = M.Vs.card + N.Vs.card := by
  have _ := hM
  have _ := hN
  exact JunctionAux.junction_card

theorem junction_colourable_iff (hM : IsKPole M k) (hN : IsKPole N k) (σ : freeEnds M ≃ freeEnds N) :
    (junction M N σ).Colourable ↔ ∃ c₁ c₂ : ℕ → Color, M.IsColouring c₁ ∧ N.IsColouring c₂ ∧
      ∀ h : freeEnds M, c₁ h.1.1 = c₂ (σ h).1.1 := by
  have _ := hM
  have _ := hN
  exact JunctionAux.junction_colourable_iff'

theorem pole_isKPole (hG : IsCubicGraph G) {X : Finset ℕ} (hX : X ⊆ G.Vs) :
    IsKPole (G.pole X) (G.bd X).card := by
  refine ⟨pole_isCubic hG.2 hX, ?_⟩
  apply card_bij (fun h _ ↦ h.1)
  · intro h hh
    exact (JunctionAux.mem_freeEnds_pole.mp hh).1
  · intro h hh h' hh' heq
    have hb := (JunctionAux.mem_freeEnds_pole.mp hh)
    have hb' := (JunctionAux.mem_freeEnds_pole.mp hh')
    refine Prod.ext heq ?_
    rcases JunctionAux.fin2_eq_or_rev h.2 h'.2 with h2 | h2
    · exact h2.symm
    · exfalso
      have := (JunctionAux.bd_ends_iff hb.1 h.2).mp hb.2
      rw [← h2, heq] at this
      exact hb'.2 this
  · intro e he
    obtain ⟨i, hi, hi'⟩ := bd_side he
    exact ⟨(e, Fin.rev i), JunctionAux.mem_freeEnds_pole.mpr ⟨he, hi'⟩, rfl⟩

theorem pole_isPoleLike (hG : G.IsClosed) {X : Finset ℕ} (hX : X ⊆ G.Vs) :
    IsPoleLike (G.pole X) := by
  have _ := hG
  have _ := hX
  intro h hh
  have hb := JunctionAux.mem_freeEnds_pole.mp hh
  exact (JunctionAux.bd_ends_iff hb.1 h.2).mp hb.2

theorem exists_iso_junction_pole (hG : IsCubicGraph G) {X : Finset ℕ} (hX : X ⊆ G.Vs) :
    ∃ σ : freeEnds (G.pole X) ≃ freeEnds (G.pole (G.Vs \ X)),
      Nonempty (Iso G (junction (G.pole X) (G.pole (G.Vs \ X)) σ)) :=
  ⟨JunctionAux.natEquiv G hG.1 X, JunctionAux.exists_iso_junction_pole' hG.1 hX⟩

theorem attachPole_iso (hP : IsKPole P k) (hpl : IsPoleLike P) (hM' : IsKPole M' k)
    (σ : freeEnds P ≃ freeEnds M') : Nonempty (Iso (attachPole P M' σ) (junction P M' σ)) := by
  have _ := hP
  have _ := hM'
  exact JunctionAux.attachPole_iso' hpl

namespace JunctionAux

/-- Free ends and ends at vertices: `2 |E|` ends in all. -/
theorem card_freeEnds_add (Γ : FinGraph) :
    (freeEnds Γ).card + (Γ.halfEdges.filter fun h ↦ Γ.ends h.1 h.2 ∈ Γ.Vs).card = 2 * Γ.Es.card := by
  unfold freeEnds
  rw [add_comm, card_filter_add_card_filter_not]
  simp [halfEdges, card_product, mul_comm]

theorem reductionPole_odd {k : ℕ} (hk : k % 2 = 1) (hk1 : k ≠ 1) :
    reductionPole k = ⟨{0}, range ((k - 3) / 2 + 3),
      fun e i ↦ if e < 3 then (if i = 0 then 0 else 1) else 1⟩ := by
  unfold reductionPole
  rw [ite_eq_right hk1, ite_eq_left hk]

theorem reductionPole_even {k : ℕ} (hk : k % 2 = 0) :
    reductionPole k = ⟨∅, range (k / 2), fun _ _ ↦ 1⟩ := by
  unfold reductionPole
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The three ends at the vertex of the odd reduction pole. -/
theorem odd_ends_filter (m : ℕ) (Vs : Finset ℕ) (hV : Vs = {0}) :
    ((range (m + 3) ×ˢ (univ : Finset (Fin 2))).filter fun h : ℕ × Fin 2 ↦
      (if h.1 < 3 then (if h.2 = 0 then 0 else 1) else 1) ∈ Vs) = {(0, 0), (1, 0), (2, 0)} := by
  subst hV
  ext ⟨e, i⟩
  simp only [mem_filter, mem_product, mem_range, mem_univ, and_true, mem_singleton, mem_insert,
    Prod.mk.injEq]
  rcases fin2_cases i with rfl | rfl <;> by_cases he : e < 3 <;> simp [he] <;> omega

end JunctionAux

theorem reductionPole_isKPole (k : ℕ) : IsKPole (reductionPole k) k := by
  by_cases hk1 : k = 1
  · subst hk1
    unfold IsKPole IsCubic deg degIn halfEdgesIn freeEnds halfEdges
    decide
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [JunctionAux.reductionPole_even hk]
    refine ⟨fun v hv ↦ absurd hv (notMem_empty v), ?_⟩
    have h := JunctionAux.card_freeEnds_add (⟨∅, range (k / 2), fun _ _ ↦ 1⟩ : FinGraph)
    have h0 : ((⟨∅, range (k / 2), fun _ _ ↦ 1⟩ : FinGraph).halfEdges.filter fun h ↦
        (⟨∅, range (k / 2), fun _ _ ↦ 1⟩ : FinGraph).ends h.1 h.2 ∈
          (⟨∅, range (k / 2), fun _ _ ↦ 1⟩ : FinGraph).Vs) = ∅ := by
      simp
    rw [h0, card_empty, add_zero, card_range] at h
    omega
  · rw [JunctionAux.reductionPole_odd hk hk1]
    set m := (k - 3) / 2 with hm
    have hk3 : 3 ≤ k := by omega
    have hfil := JunctionAux.odd_ends_filter m {0} rfl
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [mem_singleton] at hv
      subst hv
      unfold deg degIn halfEdgesIn
      have : ((range (m + 3) ×ˢ (univ : Finset (Fin 2))).filter fun h : ℕ × Fin 2 ↦
          (if h.1 < 3 then (if h.2 = 0 then 0 else 1) else 1) = 0) =
          ((range (m + 3) ×ˢ (univ : Finset (Fin 2))).filter fun h : ℕ × Fin 2 ↦
          (if h.1 < 3 then (if h.2 = 0 then 0 else 1) else 1) ∈ ({0} : Finset ℕ)) := by
        simp only [mem_singleton]
      simp only
      rw [this, hfil]
      decide
    · have h := JunctionAux.card_freeEnds_add (⟨{0}, range (m + 3),
        fun e i ↦ if e < 3 then (if i = 0 then 0 else 1) else 1⟩ : FinGraph)
      have h' : (⟨{0}, range (m + 3),
          fun e i ↦ if e < 3 then (if i = 0 then 0 else 1) else 1⟩ : FinGraph).halfEdges.filter
          (fun h ↦ (⟨{0}, range (m + 3),
            fun e i ↦ if e < 3 then (if i = 0 then 0 else 1) else 1⟩ : FinGraph).ends h.1 h.2 ∈
          (⟨{0}, range (m + 3),
            fun e i ↦ if e < 3 then (if i = 0 then 0 else 1) else 1⟩ : FinGraph).Vs) =
          {(0, 0), (1, 0), (2, 0)} := hfil
      rw [h'] at h
      simp only [card_range] at h
      have h3 : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × Fin 2)).card = 3 := by decide
      rw [h3] at h
      omega

theorem reductionPole_card (k : ℕ) : (reductionPole k).Vs.card = k % 2 := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [JunctionAux.reductionPole_even hk, hk]; rfl
  · rw [JunctionAux.reductionPole_odd hk hk1, hk]; rfl

theorem Iso.isKPole_iff (f : Iso M N) : IsKPole M k ↔ IsKPole N k := by
  have hfe : freeEnds N = (freeEnds M).image f.fh := by
    ext h
    rw [mem_image]
    constructor
    · intro hh
      refine ⟨f.symm.fh h, JunctionAux.fh_mem_freeEnds f.symm hh, ?_⟩
      exact JunctionAux.fh_symm_fh f (JunctionAux.mem_freeEnds.mp hh).1
    · rintro ⟨h', hh', rfl⟩
      exact JunctionAux.fh_mem_freeEnds f hh'
  have hcard : (freeEnds N).card = (freeEnds M).card := by
    rw [hfe]
    apply card_image_of_injOn
    intro h hh h' hh' heq
    exact f.fh_inj (JunctionAux.mem_freeEnds.mp hh).1 (JunctionAux.mem_freeEnds.mp hh').1 heq
  constructor
  · rintro ⟨hc, hk⟩
    exact ⟨f.isCubic hc, hcard.trans hk⟩
  · rintro ⟨hc, hk⟩
    exact ⟨f.symm.isCubic hc, hcard.symm.trans hk⟩

theorem junction_iso_left (φ : Iso P N) (hP : IsKPole P k) (hN : IsKPole N k) (hM' : IsKPole M' k)
    (σ : freeEnds P ≃ freeEnds M') :
    ∃ σ' : freeEnds N ≃ freeEnds M', Nonempty (Iso (junction P M' σ) (junction N M' σ')) := by
  have _ := hP
  have _ := hN
  have _ := hM'
  exact ⟨JunctionAux.leftEquiv φ σ, JunctionAux.junction_iso_left' φ σ⟩

theorem irreducible_iff_bicritical (hG : IsSnark G) : Irreducible G ↔ G.IsBicritical := by
  constructor
  · intro hirr x hx y hy hxy
    by_contra hnc
    set X := G.Vs \ {x, y} with hXdef
    have hXV : X ⊆ G.Vs := sdiff_subset
    have hM := pole_isKPole hG.1 hXV
    have hN : IsKPole (G.pole (G.Vs \ X)) (G.bd X).card := by
      have := pole_isKPole hG.1 (sdiff_subset : G.Vs \ X ⊆ G.Vs)
      rwa [bd_compl hG.1.1] at this
    have hcard : Fintype.card (freeEnds (G.pole X)) =
        Fintype.card (freeEnds (reductionPole (G.bd X).card)) := by
      rw [Fintype.card_coe, Fintype.card_coe, hM.2, (reductionPole_isKPole _).2]
    let σ' := Fintype.equivOfCardEq hcard
    have hred : IsReduction G (junction (G.pole X) (reductionPole (G.bd X).card) σ') :=
      ⟨_, _, _, hM, hN, exists_iso_junction_pole hG.1 hXV, hnc, σ', rfl⟩
    have hle := hirr _ hred
    rw [junction_card hM (reductionPole_isKPole _), reductionPole_card, pole_Vs] at hle
    have hxy2 : ({x, y} : Finset ℕ) ⊆ G.Vs := by
      intro v hv
      rw [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hx
      · exact hy
    have hcX : X.card = G.Vs.card - 2 := by
      rw [hXdef, card_sdiff_of_subset hxy2, card_pair hxy]
    have h2 : 2 ≤ G.Vs.card := by
      have := card_le_card hxy2
      rw [card_pair hxy] at this
      exact this
    have := Nat.mod_lt (G.bd X).card two_pos
    omega
  · rintro hb R ⟨k, M, N, hM, hN, ⟨σ, ⟨f⟩⟩, hMc, σ', rfl⟩
    rw [junction_card hM (reductionPole_isKPole k), reductionPole_card, Iso.card_Vs f,
      junction_card hM hN]
    have hpar := card_Vs_mod_two hN
    by_contra hlt
    have h2 : 1 < N.Vs.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp h2
    set J := junction M N σ
    have hxJ : tagR u ∈ J.Vs := by
      rw [JunctionAux.junction_Vs]; exact mem_union_right _ (mem_image_of_mem _ hu)
    have hyJ : tagR v ∈ J.Vs := by
      rw [JunctionAux.junction_Vs]; exact mem_union_right _ (mem_image_of_mem _ hv)
    have hne : f.gv (tagR u) ≠ f.gv (tagR v) := by
      intro h
      apply huv
      apply JunctionAux.tagR_inj
      rw [← f.fv_gv _ hxJ, ← f.fv_gv _ hyJ, h]
    have hcol := hb _ (f.gv_mem _ hxJ) _ (f.gv_mem _ hyJ) hne
    have hpair : ({f.gv (tagR u), f.gv (tagR v)} : Finset ℕ) ⊆ G.Vs := by
      intro w hw
      rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact f.gv_mem _ hxJ
      · exact f.gv_mem _ hyJ
    have hcolJ := (f.pole (sdiff_subset : G.Vs \ {f.gv (tagR u), f.gv (tagR v)} ⊆ G.Vs)).colourable hcol
    rw [← f.sdiff_image hpair, IsoAux.image_pair f hxJ hyJ] at hcolJ
    obtain ⟨c, hc⟩ := hcolJ
    set X := J.Vs \ {tagR u, tagR v} with hXdef
    have hLX : ∀ w ∈ M.Vs, tagL w ∈ X := by
      intro w hw
      rw [hXdef, mem_sdiff, mem_insert, mem_singleton]
      refine ⟨?_, ?_⟩
      · rw [JunctionAux.junction_Vs]; exact mem_union_left _ (mem_image_of_mem _ hw)
      · rintro (h | h) <;> exact JunctionAux.tagL_ne_tagR _ _ h
    have hpoleE : ∀ w ∈ M.Vs, ∀ h ∈ J.halfEdgesIn J.Es (tagL w), h ∈ (J.pole X).halfEdgesIn (J.pole X).Es (tagL w) := by
      intro w hw h hh
      rw [mem_halfEdgesIn] at hh ⊢
      refine ⟨JunctionAux.mem_pole_Es_of_end hh.1 (i := h.2) ?_, hh.2⟩
      rw [hh.2]
      exact hLX w hw
    apply hMc
    refine ⟨fun e ↦ JunctionAux.pull σ c (tagL e), fun e _ ↦ JunctionAux.pull_ne_zero c _,
      fun w hw ↦ JunctionAux.pull_left_inj c hw ?_ ?_⟩
    · intro h hh
      exact hc.1 _ (mem_halfEdgesIn.mp (hpoleE w hw h hh)).1
    · intro h₁ hh₁ h₂ hh₂ heq
      exact hc.2 _ (hLX w hw) h₁ (hpoleE w hw h₁ hh₁) h₂ (hpoleE w hw h₂ hh₂) heq

theorem Decomposition.transportAt (hG : IsCubicGraph G) (f : Iso G G') (D : Decomposition G)
    {X : Finset ℕ} (hX : X ⊆ G.Vs) (hD : D.IsAt X) :
    ∃ D' : Decomposition G', D'.IsAt (X.image f.fv) ∧ D'.M' = D.M' ∧ D'.N' = D.N' ∧
      Nonempty (Iso D'.factor₁ D.factor₁) ∧ Nonempty (Iso D'.factor₂ D.factor₂) := by
  have hG' : IsCubicGraph G' := IsoAux.isCubicGraph f hG
  have hX' : X.image f.fv ⊆ G'.Vs := IsoAux.image_fv_subset f hX
  have φ₁ : Iso D.M (G'.pole (X.image f.fv)) := by
    rw [hD.1]; exact f.pole hX
  have φ₂ : Iso D.N (G'.pole (G'.Vs \ X.image f.fv)) := by
    rw [hD.2, f.sdiff_image hX]; exact f.pole sdiff_subset
  obtain ⟨i₁⟩ := JunctionAux.junction_iso_left' φ₁ D.σ₁
  obtain ⟨i₂⟩ := JunctionAux.junction_iso_left' φ₂ D.σ₂
  obtain ⟨g⟩ := JunctionAux.exists_iso_junction_pole' hG'.1 hX'
  have hcardG : G.Vs.card = G'.Vs.card := Iso.card_Vs f
  refine ⟨{
    k := D.k
    M := G'.pole (X.image f.fv)
    N := G'.pole (G'.Vs \ X.image f.fv)
    M' := D.M'
    N' := D.N'
    σ := JunctionAux.natEquiv G' hG'.1 (X.image f.fv)
    σ₁ := JunctionAux.leftEquiv φ₁ D.σ₁
    σ₂ := JunctionAux.leftEquiv φ₂ D.σ₂
    pole_M := (Iso.isKPole_iff φ₁).mp D.pole_M
    pole_N := (Iso.isKPole_iff φ₂).mp D.pole_N
    pole_M' := D.pole_M'
    pole_N' := D.pole_N'
    iso := ⟨g⟩
    col_M := φ₁.colourable D.col_M
    col_N := φ₂.colourable D.col_N
    col_M' := D.col_M'
    col_N' := D.col_N'
    snark₁ := (Iso.isSnark_iff i₁).mp D.snark₁
    snark₂ := (Iso.isSnark_iff i₂).mp D.snark₂
    card₁ := by rw [← Iso.card_Vs i₁, ← hcardG]; exact D.card₁
    card₂ := by rw [← Iso.card_Vs i₂, ← hcardG]; exact D.card₂ }, ⟨rfl, rfl⟩, rfl, rfl,
    ⟨i₁.symm⟩, ⟨i₂.symm⟩⟩

end junction

end PrimitiveSnark
end GraphPuzzles
