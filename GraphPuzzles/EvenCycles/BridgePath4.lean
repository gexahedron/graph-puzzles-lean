module

public import GraphPuzzles.EvenCycles.BridgePath3

@[expose] public section

/-!
# Lemma 5.1 (`lem:bridge-path`), part 4: the proof

`IsSide O X`: `X ⊆ O` is one side of a bridge of `G[O]`. The leaves of the bridge-block tree
are the minimal sides. The bridge-block tree of `G[O]` is a path if and only if there are no
three pairwise disjoint sides.

The proof follows the paper: an admissible set `B` (connected, bridgeless, with a cycle in
`G - V(B)`) with `|V(B)|` maximum; an induced cycle `C` outside `B` with connected complement,
of minimum length (Thomassen–Toft); if the bridge-block tree of `O = G - V(C)` has three
leaves, then `|V(C)| ≥ 6`, at least two leaves avoid `B`, a leaf avoiding `B` has at least two
vertices (else the shorter arc gives a shorter cycle `C'`), and so contains a cycle; and then
`G - ℓ` is a larger admissible set.

DEVIATION (recorded in the README): the paper deletes from `O` the pendant path `Π(ℓ*)` of a
leaf `ℓ*`; here the leaf `ℓ*` alone is deleted, `B' = G - V(ℓ*)`. That `B'` is connected and
bridgeless is shown with cuts: an edge set separating `B'` either cuts the cycle `C` in two
edges, or is, together with the bridge of `ℓ*`, an edge cut of `G` (so has at least `3 - 1`
edges by `3`-edge-connectivity).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

variable (F) in
/-- `X` is one side of a bridge of `G[O]`. -/
def IsSide (O X : Finset V) : Prop := X ⊆ O ∧ X.Nonempty ∧ (F.drt X (O \ X)).card = 1

theorem IsSide.compl {O X : Finset V} (h : F.IsSide O X) : F.IsSide O (O \ X) := by
  refine ⟨Finset.sdiff_subset, ?_, (card_drt_compl h.1).trans h.2.2⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h2 := h.2.2
  rw [hne] at h2
  simp [drt] at h2

theorem exists_leaf {O X : Finset V} (hX : F.IsSide O X) :
    ∃ ℓ ⊆ X, F.IsSide O ℓ ∧ ∀ Y ⊆ ℓ, F.IsSide O Y → Y = ℓ := by
  classical
  set S := X.powerset.filter fun Y ↦ F.IsSide O Y
  obtain ⟨ℓ, hℓm, hmin⟩ := Finset.exists_min_image S Finset.card
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X, hX⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hℓm
  exact ⟨ℓ, hℓm.1, hℓm.2, fun Y hY hYs ↦ Finset.eq_of_subset_of_card_le hY
    (hmin Y (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hY.trans hℓm.1), hYs⟩))⟩

/-- A leaf of the bridge-block tree is connected and bridgeless. -/
theorem leaf_tec {O ℓ : Finset V} (hO : F.RConn O) (hℓ : F.IsSide O ℓ)
    (hmin : ∀ Y ⊆ ℓ, F.IsSide O Y → Y = ℓ) : F.TEC ℓ := by
  intro Y hY hne hYℓ
  have hℓO := hℓ.1
  have hℓc : F.RConn ℓ := by
    have := hO.sdiff_side Finset.sdiff_subset ((card_drt_compl hℓO).trans hℓ.2.2)
    rwa [Finset.sdiff_sdiff_eq_self hℓO] at this
  by_contra hlt
  push Not at hlt
  have h1 : (F.drt Y (ℓ \ Y)).card = 1 := by
    have := (hℓc Y hY hne hYℓ).card_pos; omega
  have hsplit : (F.drt Y (O \ ℓ)).card + (F.drt (ℓ \ Y) (O \ ℓ)).card = 1 := by
    rw [← drt_union_left Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hY]
    exact hℓ.2.2
  have hdisY : Disjoint (ℓ \ Y) (O \ ℓ) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
  have hdisY' : Disjoint Y (O \ ℓ) := Finset.disjoint_of_subset_left hY Finset.disjoint_sdiff
  have eY : O \ Y = (ℓ \ Y) ∪ (O \ ℓ) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hxY⟩
      by_cases hxℓ : x ∈ ℓ
      · exact Or.inl ⟨hxℓ, hxY⟩
      · exact Or.inr ⟨hx, hxℓ⟩
    · rintro (⟨hxℓ, hxY⟩ | ⟨hx, hxℓ⟩)
      · exact ⟨hℓO hxℓ, hxY⟩
      · exact ⟨hx, fun h ↦ hxℓ (hY h)⟩
  have eY' : O \ (ℓ \ Y) = Y ∪ (O \ ℓ) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hxY⟩
      by_cases hxℓ : x ∈ ℓ
      · left; by_contra h; exact hxY ⟨hxℓ, h⟩
      · exact Or.inr ⟨hx, hxℓ⟩
    · rintro (hxY | ⟨hx, hxℓ⟩)
      · exact ⟨hℓO (hY hxY), fun h ↦ h.2 hxY⟩
      · exact ⟨hx, fun h ↦ hxℓ h.1⟩
  rcases (by omega : (F.drt Y (O \ ℓ)).card = 0 ∨ (F.drt (ℓ \ Y) (O \ ℓ)).card = 0) with h | h
  · refine hYℓ (hmin Y hY ⟨hY.trans hℓO, hne, ?_⟩)
    rw [eY, drt_union_right _ hdisY, h1, h]
  · have hne' : (ℓ \ Y).Nonempty := by
      by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h'
      exact hYℓ (Finset.Subset.antisymm hY h')
    have h' := hmin (ℓ \ Y) Finset.sdiff_subset ⟨Finset.sdiff_subset.trans hℓO, hne', by
      rw [eY', drt_union_right _ hdisY', card_drt_comm, h1, h]⟩
    obtain ⟨y, hy⟩ := hne
    have : y ∈ ℓ \ Y := h'.symm ▸ hY hy
    exact (Finset.mem_sdiff.mp this).2 hy

/-- A connected bridgeless subset of `O` lies on one side of every bridge of `O`. -/
theorem tec_side {A O X : Finset V} (hA : F.TEC A) (hX : F.IsSide O X) (hAO : A ⊆ O) :
    A ⊆ X ∨ Disjoint A X := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.mp hc
  have hne : (A ∩ X).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp h2
  have hne' : A ∩ X ≠ A := fun h ↦ h1 (h ▸ Finset.inter_subset_right)
  have h3 := hA (A ∩ X) Finset.inter_subset_left hne hne'
  have h4 : (F.drt (A ∩ X) (A \ (A ∩ X))).card ≤ (F.drt X (O \ X)).card :=
    drt_mono Finset.inter_subset_right fun y hy ↦ by
      obtain ⟨hyA, hy'⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨hAO hyA, fun h ↦ hy' (Finset.mem_inter.mpr ⟨hyA, h⟩)⟩
  have := hX.2.2
  omega

/-- A side of a bridge of `O = G - Z` sends at least two edges to `Z`. -/
theorem side_to_Z (hcub : F.Cubic) (h3 : F.ThreeEC) {Z : Finset V} (hZv : Z ⊆ F.vs)
    (hZne : Z.Nonempty) {X : Finset V} (hX : F.IsSide (F.vs \ Z) X) : 2 ≤ (F.drt X Z).card := by
  have hXv : X ⊆ F.vs := hX.1.trans Finset.sdiff_subset
  have hXZ : Disjoint X Z := Finset.disjoint_of_subset_left hX.1 Finset.sdiff_disjoint
  have hne : X ≠ F.vs := by
    obtain ⟨z, hz⟩ := hZne
    intro h
    exact Finset.disjoint_right.mp hXZ hz (h ▸ hZv hz)
  have := three_le_drt hcub h3 hXv hX.2.1 hne
  have e : F.vs \ X = ((F.vs \ Z) \ X) ∪ Z := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hxX⟩
      by_cases hxZ : x ∈ Z
      · exact Or.inr hxZ
      · exact Or.inl ⟨⟨hx, hxZ⟩, hxX⟩
    · rintro (⟨⟨hx, _⟩, hxX⟩ | hxZ)
      · exact ⟨hx, hxX⟩
      · exact ⟨hZv hxZ, fun h ↦ Finset.disjoint_left.mp hXZ h hxZ⟩
  rw [e, drt_union_right _ (Finset.disjoint_of_subset_left Finset.sdiff_subset
    Finset.sdiff_disjoint), hX.2.2] at this
  omega

/-- The darts entering a `2`-regular set `Z` from outside end at distinct vertices of `Z`. -/
theorem out_inj {Z : Finset V} (hZv : Z ⊆ F.vs)
    (hreg : ∀ z ∈ Z, F.dg Z z = 2) {d d' : Dart V} (hd : d.1 ∉ Z) (hd' : d'.1 ∉ Z)
    (hz : (F.mate d).1 ∈ Z) (h : (F.mate d).1 = (F.mate d').1) : d = d' := by
  have hzv := hZv hz
  have h1 : F.dg (F.vs \ Z) (F.mate d).1 = 1 := by
    have := dg_compl hZv hzv; have := hreg _ hz; omega
  have e1 : F.mate ((F.mate d).1, (F.mate d).2) = d := by rw [Prod.mk.eta, F.mate_mate]
  have e2 : F.mate ((F.mate d).1, (F.mate d').2) = d' := by rw [h, Prod.mk.eta, F.mate_mate]
  have := out_unique hzv h1 (i := (F.mate d).2) (j := (F.mate d').2) (by rw [e1]; exact hd)
    (by rw [e2]; exact hd')
  rw [← e1, ← e2, this]

/-- **Lemma 5.1** (`lem:bridge-path`). A simple `3`-edge-connected cubic graph has an induced
cycle `C` such that `O = G - V(C)` is nonempty and connected and the bridge-block tree of `O`
is a path, i.e. `O` has no three pairwise disjoint sides of bridges. -/
theorem lemma_5_1 (hcub : F.Cubic) (h3 : F.ThreeEC) (hs : F.Simple) (hn : 2 ≤ F.vs.card) :
    ∃ Z ⊆ F.vs, F.ICyc Z ∧ (F.vs \ Z).Nonempty ∧ F.RConn (F.vs \ Z) ∧
      ∀ X₁ X₂ X₃, F.IsSide (F.vs \ Z) X₁ → F.IsSide (F.vs \ Z) X₂ → F.IsSide (F.vs \ Z) X₃ →
        Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False := by
  classical
  -- an admissible set of maximum size
  set AD := F.vs.powerset.filter fun W ↦ W.Nonempty ∧ F.TEC W ∧ ∃ Z ⊆ F.vs \ W, F.MD2 Z
    with hAD
  have hADne : AD.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < F.vs.card)
    refine ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hx), ⟨x, Finset.mem_singleton_self x⟩,
      tec_singleton x, F.vs \ {x}, subset_rfl, ?_, fun y hy ↦ ?_⟩⟩
    · rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx),
        Finset.card_singleton]
      omega
    · have hyv := (Finset.mem_sdiff.mp hy).1
      have := dg_compl (Finset.singleton_subset_iff.mpr hx) hyv
      have := dg_singleton_le hs (u := x) hyv
      omega
  obtain ⟨W, hWm, hWmax⟩ := Finset.exists_max_image AD Finset.card hADne
  obtain ⟨hWv, hWne, hWt, hWc⟩ := by
    simpa only [hAD, Finset.mem_filter, Finset.mem_powerset] using hWm
  have hWmax' : ∀ W' ⊆ F.vs, W'.Nonempty → F.TEC W' → (∃ Z ⊆ F.vs \ W', F.MD2 Z) →
      W'.card ≤ W.card := fun W' h1 h2 h3 h4 ↦
    hWmax W' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2, h3, h4⟩)
  -- Thomassen–Toft, and a shortest such cycle
  obtain ⟨Z₁, hZ₁W, hZ₁c, hZ₁o⟩ := thomassen_toft hcub h3 hWv hWne hWt.rconn hWc
  set CC := F.vs.powerset.filter fun Z ↦ Z ⊆ F.vs \ W ∧ F.ICyc Z ∧ F.RConn (F.vs \ Z)
    with hCC
  obtain ⟨Z, hZm, hZmin⟩ := Finset.exists_min_image CC Finset.card
    ⟨Z₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hZ₁W.trans Finset.sdiff_subset),
      hZ₁W, hZ₁c, hZ₁o⟩⟩
  obtain ⟨hZv, hZW, hZc, hOc⟩ := by
    simpa only [hCC, Finset.mem_filter, Finset.mem_powerset] using hZm
  have hZmin' : ∀ Z' ⊆ F.vs \ W, F.ICyc Z' → F.RConn (F.vs \ Z') → Z.card ≤ Z'.card :=
    fun Z' h1 h2 h3 ↦ hZmin Z' (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (h1.trans Finset.sdiff_subset), h1, h2, h3⟩)
  set O := F.vs \ Z with hO
  have hWO : W ⊆ O := fun x hx ↦ Finset.mem_sdiff.mpr ⟨hWv hx, fun h ↦
    (Finset.mem_sdiff.mp (hZW h)).2 hx⟩
  have hZO : Disjoint Z O := Finset.disjoint_sdiff
  have hZt := hZc.tec hcub hZv
  have hVZ : F.vs \ O = Z := Finset.sdiff_sdiff_eq_self hZv
  refine ⟨Z, hZv, hZc, hWne.mono hWO, hOc, ?_⟩
  intro X₁ X₂ X₃ h1 h2 h3' d12 d13 d23
  obtain ⟨ℓ₁, hℓ₁X, hℓ₁, hℓ₁m⟩ := exists_leaf h1
  obtain ⟨ℓ₂, hℓ₂X, hℓ₂, hℓ₂m⟩ := exists_leaf h2
  obtain ⟨ℓ₃, hℓ₃X, hℓ₃, hℓ₃m⟩ := exists_leaf h3'
  have e12 : Disjoint ℓ₁ ℓ₂ := Finset.disjoint_of_subset_left hℓ₁X
    (Finset.disjoint_of_subset_right hℓ₂X d12)
  have e13 : Disjoint ℓ₁ ℓ₃ := Finset.disjoint_of_subset_left hℓ₁X
    (Finset.disjoint_of_subset_right hℓ₃X d13)
  have e23 : Disjoint ℓ₂ ℓ₃ := Finset.disjoint_of_subset_left hℓ₂X
    (Finset.disjoint_of_subset_right hℓ₃X d23)
  -- `|V(C)| ≥ 6`
  have hZ6 : 6 ≤ Z.card := by
    have hc1 := side_to_Z hcub h3 hZv hZc.1 hℓ₁
    have hc2 := side_to_Z hcub h3 hZv hZc.1 hℓ₂
    have hc3 := side_to_Z hcub h3 hZv hZc.1 hℓ₃
    have hsum : (F.drt (ℓ₁ ∪ ℓ₂ ∪ ℓ₃) Z).card = (F.drt ℓ₁ Z).card + (F.drt ℓ₂ Z).card +
        (F.drt ℓ₃ Z).card := by
      rw [drt_union_left (Finset.disjoint_union_left.mpr ⟨e13, e23⟩), drt_union_left e12]
    have hinj : (F.drt (ℓ₁ ∪ ℓ₂ ∪ ℓ₃) Z).card ≤ Z.card := by
      refine Finset.card_le_card_of_injOn (fun d ↦ (F.mate d).1) (fun d hd ↦ ?_)
        (fun d hd d' hd' h ↦ ?_)
      · exact (mem_drt.mp hd).2
      · have hU : ℓ₁ ∪ ℓ₂ ∪ ℓ₃ ⊆ O :=
          Finset.union_subset (Finset.union_subset hℓ₁.1 hℓ₂.1) hℓ₃.1
        have hdZ : d.1 ∉ Z := Finset.disjoint_right.mp hZO (hU (mem_drt.mp hd).1)
        have hdZ' : d'.1 ∉ Z := Finset.disjoint_right.mp hZO (hU (mem_drt.mp hd').1)
        exact out_inj hZv hZc.2.2 hdZ hdZ' (mem_drt.mp hd).2 h
    omega
  -- a leaf `ℓ` disjoint from `B = W`
  obtain ⟨ℓ, hℓ, hℓm, hℓW⟩ : ∃ ℓ, F.IsSide O ℓ ∧ (∀ Y ⊆ ℓ, F.IsSide O Y → Y = ℓ) ∧
      Disjoint W ℓ := by
    rcases tec_side hWt hℓ₁ hWO with hW1 | hW1
    · rcases tec_side hWt hℓ₂ hWO with hW2 | hW2
      · obtain ⟨w, hw⟩ := hWne
        exact absurd (hW2 hw) (Finset.disjoint_left.mp e12 (hW1 hw))
      · exact ⟨ℓ₂, hℓ₂, hℓ₂m, hW2⟩
    · exact ⟨ℓ₁, hℓ₁, hℓ₁m, hW1⟩
  have hℓO := hℓ.1
  have hℓv : ℓ ⊆ F.vs := hℓO.trans Finset.sdiff_subset
  have hℓZ : Disjoint ℓ Z := Finset.disjoint_of_subset_left hℓO hZO.symm
  rcases Nat.lt_or_ge ℓ.card 2 with hsmall | hbig
  · -- the claim: `ℓ = {x}` gives a shorter cycle
    obtain ⟨x, hx⟩ := hℓ.2.1
    have hℓx : ℓ = {x} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y hy ↦ Finset.card_le_one.mp (by omega) y hy x hx⟩
    subst hℓx
    have hxO : x ∈ O := hℓO (Finset.mem_singleton_self x)
    have hxv : x ∈ F.vs := (Finset.mem_sdiff.mp hxO).1
    have hxZ : x ∉ Z := (Finset.mem_sdiff.mp hxO).2
    have hxW : x ∉ W := fun h ↦ Finset.disjoint_left.mp hℓW h (Finset.mem_singleton_self x)
    have hdO : F.dg (O \ {x}) x = 1 := by rw [← card_drt_singleton]; exact hℓ.2.2
    have hdO' : F.dg O x = 1 := by
      have := dg_union (F := F) (Finset.disjoint_sdiff (s := {x}) (t := O)) x
      rw [Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxO),
        dg_self hcub hxv] at this
      omega
    have hdZ : F.dg Z x = 2 := by
      have := dg_compl (Z := O) Finset.sdiff_subset hxv
      rw [hVZ] at this
      omega
    obtain ⟨i, j, hij, hi, hj, hij'⟩ := two_nbrs hdZ
    have huv : (F.mate (x, i)).1 ≠ (F.mate (x, j)).1 := hs x hxv i j hij
    obtain ⟨P, hPZ, huP, hvP, hPcard, hQc, hQP, hQu, hQv⟩ := arc hcub hs hZv hZc hi hj huv
    set u := (F.mate (x, i)).1 with hu
    set v := (F.mate (x, j)).1 with hv
    set Q := insert u (insert v P) with hQ
    have hQZ : Q ⊆ Z := Finset.insert_subset hi (Finset.insert_subset hj hPZ)
    have hxQ : x ∉ Q := fun h ↦ hxZ (hQZ h)
    have hadj : ∀ z ∈ Z, 0 < F.dg {x} z → z = u ∨ z = v := by
      intro z hz hpos
      obtain ⟨m, hm⟩ := dg_pos.mp hpos
      rw [Finset.mem_singleton] at hm
      have e : F.mate (x, (F.mate (z, m)).2) = (z, m) := by
        rw [← hm, Prod.mk.eta, F.mate_mate]
      have hzZ : (F.mate (x, (F.mate (z, m)).2)).1 ∈ Z := by rw [e]; exact hz
      rcases hij' _ hzZ with h | h
      · left; rw [hu, ← h, e]
      · right; rw [hv, ← h, e]
    have hxu : F.dg {x} u = 1 := le_antisymm (dg_singleton_le hs (hZv hi))
      (dg_pos_of_mate (d := (x, i)) (Finset.mem_singleton_self x))
    have hxv' : F.dg {x} v = 1 := le_antisymm (dg_singleton_le hs (hZv hj))
      (dg_pos_of_mate (d := (x, j)) (Finset.mem_singleton_self x))
    have hxp : ∀ p ∈ P, F.dg {x} p = 0 := by
      intro p hp
      by_contra h
      rcases hadj p (hPZ hp) (Nat.pos_of_ne_zero h) with h' | h'
      · exact huP (h' ▸ hp)
      · exact hvP (h' ▸ hp)
    have hQx : F.dg Q x = 2 := by
      refine le_antisymm ((dg_mono hQZ x).trans hdZ.le) ?_
      have hsub : ({i, j} : Finset (Fin 3)) ⊆
          ((Finset.univ : Finset (Fin 3)).filter fun t ↦ (F.mate (x, t)).1 ∈ Q) := by
        intro t ht
        rw [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [Finset.mem_filter]
        rcases ht with h | h
        · rw [h]; exact ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
        · rw [h]; exact ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hij] at this
    set C' := insert x Q with hC'
    have hdgC' : ∀ y, F.dg C' y = F.dg {x} y + F.dg Q y := fun y ↦ by
      rw [hC', Finset.insert_eq, dg_union (Finset.disjoint_singleton_left.mpr hxQ)]
    have hC'c : F.ICyc C' := by
      refine ⟨Finset.insert_nonempty _ _, hQc.insert (by rw [hQx]; norm_num), fun y hy ↦ ?_⟩
      rw [hdgC']
      rcases Finset.mem_insert.mp hy with h | hy
      · rw [h, dg_self hcub hxv, hQx]
      · rcases Finset.mem_insert.mp hy with h | hy
        · rw [h, hxu, hQu]
        · rcases Finset.mem_insert.mp hy with h | hy
          · rw [h, hxv', hQv]
          · rw [hxp y hy, hQP y hy]
    have hC'W : C' ⊆ F.vs \ W :=
      Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hxv, hxW⟩) (hQZ.trans hZW)
    have hC'o : F.RConn (F.vs \ C') := by
      have hOx : F.RConn (O \ {x}) :=
        hOc.sdiff_side (Finset.singleton_subset_iff.mpr hxO) hℓ.2.2
      have e : F.vs \ C' = (O \ {x}) ∪ (Z \ Q) := by
        ext y
        simp only [hC', hO, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hy, hyx, hyQ⟩
          by_cases hyZ : y ∈ Z
          · exact Or.inr ⟨hyZ, hyQ⟩
          · exact Or.inl ⟨⟨hy, hyZ⟩, hyx⟩
        · rintro (⟨⟨hy, hyZ⟩, hyx⟩ | ⟨hyZ, hyQ⟩)
          · exact ⟨hy, hyx, fun h ↦ hyZ (hQZ h)⟩
          · exact ⟨hZv hyZ, fun h ↦ hxZ (h ▸ hyZ), hyQ⟩
      rw [e]
      refine hOx.union fun b hb ↦ ?_
      obtain ⟨hbZ, hbQ⟩ := Finset.mem_sdiff.mp hb
      have hbv := hZv hbZ
      have h1 : 0 < F.dg (F.vs \ Z) b := by
        have := dg_compl hZv hbv; have := hZc.2.2 b hbZ; omega
      obtain ⟨m, hm⟩ := dg_pos.mp h1
      refine dg_pos.mpr ⟨m, Finset.mem_sdiff.mpr ⟨hm, fun h ↦ ?_⟩⟩
      rw [Finset.mem_singleton] at h
      have : 0 < F.dg {x} b := dg_pos.mpr ⟨m, by rw [h]; exact Finset.mem_singleton_self x⟩
      rcases hadj b hbZ this with h' | h'
      · exact hbQ (h' ▸ Finset.mem_insert_self _ _)
      · exact hbQ (h' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have := hZmin' C' hC'W hC'c hC'o
    have hcC' : C'.card = P.card + 3 := by
      rw [hC', Finset.card_insert_of_notMem hxQ, hQ,
        Finset.card_insert_of_notMem (by simp [huv, huP]), Finset.card_insert_of_notMem hvP]
    omega
  · have hℓt := leaf_tec hOc hℓ hℓm
    set B' := F.vs \ ℓ with hB'
    have hVB : F.vs \ B' = ℓ := Finset.sdiff_sdiff_eq_self hℓv
    have hWB : W ⊆ B' := fun w hw ↦
      Finset.mem_sdiff.mpr ⟨hWv hw, fun h ↦ Finset.disjoint_left.mp hℓW hw h⟩
    have hZB : Z ⊆ B' := fun z hz ↦
      Finset.mem_sdiff.mpr ⟨hZv hz, fun h ↦ Finset.disjoint_left.mp hℓZ h hz⟩
    have hmd : F.MD2 ℓ := by
      refine ⟨hℓ.2.1, fun y hy ↦ ?_⟩
      have hne : ({y} : Finset V) ≠ ℓ := by
        intro h; rw [← h, Finset.card_singleton] at hbig; omega
      have := hℓt {y} (Finset.singleton_subset_iff.mpr hy) ⟨y, Finset.mem_singleton_self y⟩ hne
      rw [card_drt_singleton] at this
      exact this.trans (dg_mono Finset.sdiff_subset y)
    set O' := O \ ℓ with hO'
    have hO'ℓ : (F.drt O' ℓ).card = 1 := by
      rw [card_drt_comm]; exact hℓ.2.2
    have key : ∀ Y ⊆ O', Y.Nonempty → 2 ≤ (F.drt Y (B' \ Y)).card := by
      intro Y hY hYne
      have hYO : Y ⊆ O := hY.trans Finset.sdiff_subset
      have hYv : Y ⊆ F.vs := hYO.trans Finset.sdiff_subset
      have hYZ : Disjoint Y Z := Finset.disjoint_of_subset_left hYO hZO.symm
      have hYℓ : Disjoint Y ℓ := Finset.disjoint_of_subset_left hY Finset.sdiff_disjoint
      have hYne' : Y ≠ F.vs := by
        obtain ⟨z, hz⟩ := hZc.1
        intro h; exact Finset.disjoint_right.mp hYZ hz (h ▸ hZv hz)
      have h3Y := three_le_drt hcub h3 hYv hYne hYne'
      have e : F.vs \ Y = (B' \ Y) ∪ ℓ := by
        ext y
        simp only [hB', Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hy, hyY⟩
          by_cases hyℓ : y ∈ ℓ
          · exact Or.inr hyℓ
          · exact Or.inl ⟨⟨hy, hyℓ⟩, hyY⟩
        · rintro (⟨⟨hy, _⟩, hyY⟩ | hyℓ)
          · exact ⟨hy, hyY⟩
          · exact ⟨hℓv hyℓ, fun h ↦ Finset.disjoint_left.mp hYℓ h hyℓ⟩
      have hdis : Disjoint (B' \ Y) ℓ :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
      rw [e, drt_union_right _ hdis] at h3Y
      have : (F.drt Y ℓ).card ≤ (F.drt O' ℓ).card := drt_mono hY subset_rfl
      omega
    have hinO' : ∀ y ∈ B', y ∉ Z → y ∈ O' := fun y hy hyZ ↦ by
      obtain ⟨hyv, hyℓ⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyv, hyZ⟩, hyℓ⟩
    have hB't : F.TEC B' := by
      intro Y hY hYne hYB
      by_cases h1 : (Y ∩ Z).Nonempty ∧ Y ∩ Z ≠ Z
      · have := hZt (Y ∩ Z) Finset.inter_subset_right h1.1 h1.2
        refine this.trans (drt_mono Finset.inter_subset_left fun z hz ↦ ?_)
        obtain ⟨hzZ, hz'⟩ := Finset.mem_sdiff.mp hz
        exact Finset.mem_sdiff.mpr ⟨hZB hzZ, fun h ↦ hz' (Finset.mem_inter.mpr ⟨h, hzZ⟩)⟩
      · rcases not_and_or.mp h1 with h | h
        · rw [Finset.not_nonempty_iff_eq_empty] at h
          refine key Y (fun y hy ↦ hinO' y (hY hy) fun hyZ ↦ ?_) hYne
          have : y ∈ Y ∩ Z := Finset.mem_inter.mpr ⟨hy, hyZ⟩
          rw [h] at this; simp at this
        · push Not at h
          have hZY : Z ⊆ Y := h ▸ Finset.inter_subset_left
          rw [← card_drt_compl hY]
          refine key (B' \ Y) (fun y hy ↦ hinO' y (Finset.mem_sdiff.mp hy).1
            fun hyZ ↦ (Finset.mem_sdiff.mp hy).2 (hZY hyZ)) ?_
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
          exact hYB (Finset.Subset.antisymm hY hne)
    have hlt := hWmax' B' Finset.sdiff_subset (hWne.mono hWB) hB't ⟨ℓ, by rw [hVB], hmd⟩
    have hWZ : (W ∪ Z).card ≤ B'.card := Finset.card_le_card (Finset.union_subset hWB hZB)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hWO hZO.symm)] at hWZ
    have := hZc.1.card_pos
    omega

end Frame

end GraphPuzzles.EvenCycles
