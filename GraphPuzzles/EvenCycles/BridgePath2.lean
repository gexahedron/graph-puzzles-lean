module

public import GraphPuzzles.EvenCycles.BridgePath1

@[expose] public section

/-!
# Lemma 5.1 (`lem:bridge-path`), part 2: the lemma of Thomassen and Toft

The form of Lyngsie and Merker (their Lemma 4.1) for a cubic `3`-edge-connected graph: if `W`
is a nonempty connected set of vertices and `G - W` contains a cycle, then `G - W` contains an
induced cycle `C` of `G` with `G - V(C)` connected.

The proof is the one of the paper (§5): among the cycles `C₀` of `G - W`, choose one for which
the component `R` of `G - V(C₀)` containing `W` is as large as possible; then `C₀` is induced
and `G - V(C₀) = R`. Cycles are represented by vertex sets of minimum degree `2` (`MD2`), and `R`
by a connected set containing `W` and disjoint from `C₀` (it is a component by maximality). The
two exchange steps of the paper (a chord of `C₀`, a second component `R'` of `G - V(C₀)`) both
produce a cycle avoiding a vertex `w` of `C₀` with a neighbour in `R`, so that `R + w` is a
larger choice; here the cycle avoiding `w` is found by counting edges (`forest_bound`,
`conn_bound`) instead of being drawn from the chord or from a path through `R'`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- **Thomassen–Toft** (Lyngsie–Merker, Lemma 4.1), for cubic `3`-edge-connected graphs. -/
theorem thomassen_toft (hcub : F.Cubic) (h3 : F.ThreeEC) {W : Finset V} (hW : W ⊆ F.vs)
    (hWne : W.Nonempty) (hWc : F.RConn W) (hcyc : ∃ Z ⊆ F.vs \ W, F.MD2 Z) :
    ∃ Z ⊆ F.vs \ W, F.ICyc Z ∧ F.RConn (F.vs \ Z) := by
  classical
  -- the choice of `(C₀, R)`
  set PP := (F.vs.powerset ×ˢ F.vs.powerset).filter fun p : Finset V × Finset V ↦
    Disjoint p.1 p.2 ∧ W ⊆ p.2 ∧ F.RConn p.2 ∧ F.MD2 p.1 with hPP
  have memPP : ∀ Z R : Finset V, (Z, R) ∈ PP ↔ Z ⊆ F.vs ∧ R ⊆ F.vs ∧ Disjoint Z R ∧ W ⊆ R ∧
      F.RConn R ∧ F.MD2 Z := by
    intro Z R
    simp only [hPP, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    tauto
  obtain ⟨Z₀, hZ₀, hZ₀c⟩ := hcyc
  have hne : PP.Nonempty := ⟨(Z₀, W), (memPP _ _).mpr ⟨hZ₀.trans Finset.sdiff_subset, hW,
    Finset.disjoint_of_subset_left hZ₀ Finset.sdiff_disjoint, subset_rfl, hWc, hZ₀c⟩⟩
  obtain ⟨⟨Z, R⟩, hp, hmax⟩ := Finset.exists_max_image PP (fun p ↦ p.2.card) hne
  obtain ⟨hZv, hRv, hZR, hWR, hRc, hZc⟩ := (memPP Z R).mp hp
  have hmax' : ∀ Z' R', Z' ⊆ F.vs → R' ⊆ F.vs → Disjoint Z' R' → W ⊆ R' → F.RConn R' →
      F.MD2 Z' → R'.card ≤ R.card := fun Z' R' h1 h2 h3 h4 h5 h6 ↦
    hmax (Z', R') ((memPP _ _).mpr ⟨h1, h2, h3, h4, h5, h6⟩)
  have hRne : R.Nonempty := hWne.mono hWR
  -- (1) `R` is a component of `G - Z`
  have hclos : ∀ d : Dart V, d.1 ∈ R → (F.mate d).1 ∈ Z ∨ (F.mate d).1 ∈ R := by
    intro d hd
    by_contra hc
    push Not at hc
    have h := hmax' Z (insert (F.mate d).1 R) hZv
      (Finset.insert_subset (F.mate_vs d (hRv hd)) hRv)
      (Finset.disjoint_insert_right.mpr ⟨hc.1, hZR⟩)
      (hWR.trans (Finset.subset_insert _ _)) (hRc.insert (dg_pos_of_mate hd)) hZc
    rw [Finset.card_insert_of_notMem hc.2] at h
    omega
  -- (3) no cycle of `Z - w` for `w` with a neighbour in `R`
  have hnoc : ∀ w ∈ Z, 0 < F.dg R w → ∀ Z' ⊆ Z.erase w, ¬ F.MD2 Z' := by
    intro w hw hwR Z' hZ' hZ'c
    have hwR' : w ∉ R := Finset.disjoint_left.mp hZR hw
    have h := hmax' Z' (insert w R) (hZ'.trans ((Finset.erase_subset _ _).trans hZv))
      (Finset.insert_subset (hZv hw) hRv)
      (Finset.disjoint_insert_right.mpr ⟨fun h ↦ Finset.notMem_erase w Z (hZ' h),
        Finset.disjoint_of_subset_left (hZ'.trans (Finset.erase_subset _ _)) hZR⟩)
      (hWR.trans (Finset.subset_insert _ _)) (hRc.insert hwR) hZ'c
    rw [Finset.card_insert_of_notMem hwR'] at h
    omega
  -- (4) a vertex `w` of `Z` with a neighbour in `R`
  obtain ⟨w, hwZ, hwR⟩ : ∃ w ∈ Z, 0 < F.dg R w := by
    obtain ⟨z, hz⟩ := hZc.1
    have hRvs : R ≠ F.vs := fun h ↦ Finset.disjoint_left.mp hZR hz (h ▸ hZv hz)
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num)
      (three_le_drt hcub h3 hRv hRne hRvs))
    obtain ⟨hd1, hd2⟩ := mem_drt.mp hd
    rcases hclos d hd1 with h | h
    · exact ⟨_, h, dg_pos_of_mate hd1⟩
    · exact absurd h (Finset.mem_sdiff.mp hd2).2
  have hwv : w ∈ F.vs := hZv hwZ
  have hwout : 1 ≤ F.dg (F.vs \ Z) w :=
    (dg_mono (Finset.subset_sdiff.mpr ⟨hRv, hZR.symm⟩) w).trans' hwR
  have hdgw : F.dg Z w = 2 := by
    have := hZc.2 w hwZ; have := dg_compl hZv hwv; omega
  -- (5) `Z` is `2`-regular
  have hZe : (Z.erase w).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hZw : Z = {w} := by rw [← Finset.insert_erase hwZ, h]; rfl
    rw [hZw, dg_self hcub hwv] at hdgw
    exact absurd hdgw (by norm_num)
  have hfb := forest_bound hcub ((Finset.erase_subset _ _).trans hZv) (hnoc w hwZ hwR) hZe
  have hdgw' : F.dg (Z.erase w) w = 2 := by
    have := dg_union (F := F) (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase w Z)) w
    rw [← Finset.insert_eq, Finset.insert_erase hwZ, dg_self hcub hwv] at this
    omega
  have hein := ein_insert hcub hwv (Finset.notMem_erase w Z)
  rw [Finset.insert_erase hwZ, hdgw'] at hein
  have hcardw := Finset.card_erase_of_mem hwZ
  have hreg : ∀ z ∈ Z, F.dg Z z = 2 := by
    have hle : ∀ z ∈ Z, 2 ≤ F.dg Z z := hZc.2
    have hsum : ∑ z ∈ Z, 2 = ∑ z ∈ Z, F.dg Z z := by
      refine le_antisymm (Finset.sum_le_sum hle) ?_
      rw [← ein_eq_sum, Finset.sum_const, smul_eq_mul]
      have := hZc.1.card_pos
      omega
    exact fun z hz ↦ ((Finset.sum_eq_sum_iff_of_le hle).mp hsum z hz).symm
  -- (6) `Z` is connected
  have hZconn : F.RConn Z := by
    intro X hX hXne hXZ
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have hc' : (F.drt (Z \ X) (Z \ (Z \ X))).card = 0 := by
      rw [card_drt_compl hX, hc]; rfl
    have key : ∀ Y ⊆ Z, (F.drt Y (Z \ Y)).card = 0 → ∀ y ∈ Y, F.dg Y y = 2 := by
      intro Y hY h0 y hy
      have h1 := card_drt (F := F) Y (Z \ Y)
      rw [h0] at h1
      have h2 : F.dg (Z \ Y) y = 0 :=
        (Finset.sum_eq_zero_iff.mp h1.symm) y hy
      have h3 := dg_union (F := F) (Finset.disjoint_sdiff (s := Y) (t := Z)) y
      rw [Finset.union_sdiff_of_subset hY, hreg y (hY hy), h2] at h3
      omega
    by_cases hwX : w ∈ X
    · have hYne : (Z \ X).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact hXZ (Finset.Subset.antisymm hX h)
      refine hnoc w hwZ hwR (Z \ X) (fun y hy ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hwX), (Finset.mem_sdiff.mp hy).1⟩)
        ⟨hYne, fun y hy ↦ (key _ Finset.sdiff_subset hc' y hy).ge⟩
    · refine hnoc w hwZ hwR X (fun y hy ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hwX (h ▸ hy), hX hy⟩)
        ⟨hXne, fun y hy ↦ (key X hX (by rw [hc]; rfl) y hy).ge⟩
  -- (7) `G - Z = R`
  have hRfull : F.vs \ Z = R := by
    by_contra hneq
    have hRsub : R ⊆ F.vs \ Z := Finset.subset_sdiff.mpr ⟨hRv, hZR.symm⟩
    set Q := F.vs \ (Z ∪ R) with hQ
    have hQne : Q.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      refine hneq (Finset.Subset.antisymm (fun x hx ↦ ?_) hRsub)
      rcases Finset.mem_union.mp (h (Finset.mem_sdiff.mp hx).1) with h' | h'
      · exact absurd h' (Finset.mem_sdiff.mp hx).2
      · exact h'
    -- a component `R'` of `G[Q]`
    set QQ := Q.powerset.filter fun R' ↦ R'.Nonempty ∧ F.RConn R' with hQQ
    have hQQne : QQ.Nonempty := by
      obtain ⟨q, hq⟩ := hQne
      exact ⟨{q}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.singleton_subset_iff.mpr hq), ⟨q, Finset.mem_singleton_self q⟩,
        rconn_singleton q⟩⟩
    obtain ⟨R', hR'm, hR'max⟩ := Finset.exists_max_image QQ Finset.card hQQne
    obtain ⟨hR'Q, hR'ne, hR'c⟩ := by
      simpa only [hQQ, Finset.mem_filter, Finset.mem_powerset] using hR'm
    have hQv : Q ⊆ F.vs := Finset.sdiff_subset
    have hR'v : R' ⊆ F.vs := hR'Q.trans hQv
    have hR'Z : Disjoint R' Z := Finset.disjoint_of_subset_left hR'Q
      (Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint)
    have hR'R : Disjoint R' R := Finset.disjoint_of_subset_left hR'Q
      (Finset.disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint)
    have hclos' : ∀ d : Dart V, d.1 ∈ R' → (F.mate d).1 ∈ Z ∨ (F.mate d).1 ∈ R' := by
      intro d hd
      by_contra hc
      push Not at hc
      have hmv := F.mate_vs d (hR'v hd)
      have hmR : (F.mate d).1 ∉ R := by
        intro hmR
        rcases hclos (F.mate d) hmR with h | h
        · rw [F.mate_mate] at h; exact Finset.disjoint_left.mp hR'Z hd h
        · rw [F.mate_mate] at h; exact Finset.disjoint_left.mp hR'R hd h
      have hmQ : (F.mate d).1 ∈ Q := Finset.mem_sdiff.mpr ⟨hmv, by
        rw [Finset.mem_union]; tauto⟩
      have := hR'max (insert (F.mate d).1 R') (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hmQ hR'Q), Finset.insert_nonempty _ _,
          hR'c.insert (dg_pos_of_mate hd)⟩)
      rw [Finset.card_insert_of_notMem hc.2] at this
      omega
    -- `R'` sends at least three edges to `Z`, none to `w`
    have hR'vs : R' ≠ F.vs := by
      intro h
      exact Finset.disjoint_left.mp hR'Z (h ▸ hwv) hwZ
    have h3R' := three_le_drt hcub h3 hR'v hR'ne hR'vs
    have hdrtZ : F.drt R' (F.vs \ R') = F.drt R' Z := by
      ext d
      simp only [mem_drt, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2, h4⟩
        rcases hclos' d h1 with h | h
        · exact ⟨h1, h⟩
        · exact absurd h h4
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hZv h2, fun h ↦ Finset.disjoint_left.mp hR'Z h h2⟩
    rw [hdrtZ] at h3R'
    obtain ⟨i₀, hi₀⟩ := dg_pos.mp hwR
    have hwout1 : F.dg (F.vs \ Z) w = 1 := by have := dg_compl hZv hwv; omega
    have hnw : F.drt R' {w} = ∅ := by
      ext d
      simp only [mem_drt, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hd hmd
      have hmd' : F.mate d = (w, (F.mate d).2) := by rw [← hmd]
      have hback : F.mate (w, (F.mate d).2) = d := by rw [← hmd', F.mate_mate]
      have hj : (F.mate (w, (F.mate d).2)).1 ∉ Z := by
        rw [hback]; exact Finset.disjoint_left.mp hR'Z hd
      have hi : (F.mate (w, i₀)).1 ∉ Z := Finset.disjoint_right.mp hZR hi₀
      have := out_unique hwv hwout1 hi hj
      rw [this, hback] at hi₀
      exact Finset.disjoint_left.mp hR'R hd hi₀
    have hsplitZ : F.drt R' Z = F.drt R' (Z.erase w ∪ {w}) := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hwZ]
    have hR'Zw : 3 ≤ (F.drt R' (Z.erase w)).card := by
      rw [hsplitZ, drt_union_right _ (Finset.disjoint_singleton_right.mpr
        (Finset.notMem_erase w Z)), hnw] at h3R'
      simpa using h3R'
    -- the set `Y = (Z - w) ∪ R'` contains a cycle
    have hdisY : Disjoint (Z.erase w) R' :=
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hR'Z.symm
    have hYv : Z.erase w ∪ R' ⊆ F.vs :=
      Finset.union_subset ((Finset.erase_subset _ _).trans hZv) hR'v
    have heinY := ein_union (F := F) hdisY
    rw [card_drt_comm] at heinY
    have hcb := conn_bound hcub hR'v hR'c hR'ne
    have hsumZ : F.ein Z = 2 * Z.card := by
      rw [ein_eq_sum, Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcardY := Finset.card_union_of_disjoint hdisY
    obtain ⟨Z', hZ'Y, hZ'c⟩ : ∃ Z' ⊆ Z.erase w ∪ R', F.MD2 Z' := by
      by_contra hno
      push Not at hno
      have := forest_bound hcub hYv hno (hZe.mono Finset.subset_union_left)
      omega
    have hwR' : w ∉ R := Finset.disjoint_left.mp hZR hwZ
    have h := hmax' Z' (insert w R) (hZ'Y.trans hYv) (Finset.insert_subset hwv hRv)
      (Finset.disjoint_insert_right.mpr ⟨fun h ↦ ?_, ?_⟩)
      (hWR.trans (Finset.subset_insert _ _)) (hRc.insert hwR) hZ'c
    · rw [Finset.card_insert_of_notMem hwR'] at h
      omega
    · rcases Finset.mem_union.mp (hZ'Y h) with h' | h'
      · exact Finset.notMem_erase w Z h'
      · exact Finset.disjoint_left.mp hR'Z h' hwZ
    · refine Finset.disjoint_of_subset_left hZ'Y (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hZR, hR'R⟩)
  refine ⟨Z, Finset.subset_sdiff.mpr ⟨hZv, Finset.disjoint_of_subset_right hWR hZR⟩,
    ⟨hZc.1, hZconn, hreg⟩, ?_⟩
  rw [hRfull]; exact hRc

end Frame

end GraphPuzzles.EvenCycles
