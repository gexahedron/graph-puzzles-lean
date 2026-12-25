module

public import GraphPuzzles.EvenCycles.BridgePath2

@[expose] public section

/-!
# Lemma 5.1 (`lem:bridge-path`), part 3: arcs of an induced cycle, and bridges of `O`

* `arc`: for two distinct vertices `u, v` of an induced cycle `Z`, the shorter of the two
  `u`–`v` paths of `Z` (its internal vertices `P`, with `2|P| + 2 ≤ |Z|`); it is obtained as a
  smallest set `P` for which `P + u + v` is connected.
* `IsSide O X`: `X` is one side of a bridge of `G[O]` (exactly one edge of `G[O]` leaves `X`).
  The leaves of the bridge-block tree of `G[O]` are the minimal sides (`exists_leaf`); they
  are connected and bridgeless (`leaf_tec`). The bridge-block tree of `O` has at least three
  leaves if and only if there are three pairwise disjoint sides; so "the bridge-block tree is a
  path" is stated as: there are no three pairwise disjoint sides.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- The two neighbours in `Z` of a vertex with `dg Z v = 2`. -/
theorem two_nbrs {Z : Finset V} {v : V} (h : F.dg Z v = 2) :
    ∃ i j : Fin 3, i ≠ j ∧ (F.mate (v, i)).1 ∈ Z ∧ (F.mate (v, j)).1 ∈ Z ∧
      ∀ t : Fin 3, (F.mate (v, t)).1 ∈ Z → t = i ∨ t = j := by
  obtain ⟨i, j, hij, hf⟩ := Finset.card_eq_two.mp h
  have hmem : ∀ t : Fin 3, (F.mate (v, t)).1 ∈ Z ↔ t = i ∨ t = j := by
    intro t
    have : t ∈ ((Finset.univ : Finset (Fin 3)).filter fun i ↦ (F.mate (v, i)).1 ∈ Z) ↔
        t ∈ ({i, j} : Finset (Fin 3)) := by rw [hf]
    simpa using this
  exact ⟨i, j, hij, (hmem i).mpr (Or.inl rfl), (hmem j).mpr (Or.inr rfl), fun t ht ↦
    (hmem t).mp ht⟩

/-- A connected set with two distinct vertices has no isolated vertex. -/
theorem RConn.dg_pos {A : Finset V} (hA : F.RConn A) {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) : 0 < F.dg A a := by
  obtain ⟨d, hd⟩ := hA {a} (Finset.singleton_subset_iff.mpr ha) ⟨a, Finset.mem_singleton_self a⟩
    (fun h ↦ hab (Finset.mem_singleton.mp (h ▸ hb)).symm)
  obtain ⟨hd1, hd2⟩ := mem_drt.mp hd
  rw [Finset.mem_singleton] at hd1
  exact Frame.dg_pos.mpr ⟨d.2, by rw [← hd1]; exact (Finset.mem_sdiff.mp hd2).1⟩

/-- **Arcs**: the internal vertices `P` of the shorter `u`–`v` path of an induced cycle `Z`. -/
theorem arc (hcub : F.Cubic) (hs : F.Simple) {Z : Finset V} (hZ : Z ⊆ F.vs) (hc : F.ICyc Z)
    {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (huv : u ≠ v) :
    ∃ P ⊆ Z, u ∉ P ∧ v ∉ P ∧ 2 * P.card + 2 ≤ Z.card ∧ F.RConn (insert u (insert v P)) ∧
      (∀ p ∈ P, F.dg (insert u (insert v P)) p = 2) ∧
      F.dg (insert u (insert v P)) u = 1 ∧ F.dg (insert u (insert v P)) v = 1 := by
  classical
  have ht := hc.tec hcub hZ
  set D := Z \ {u, v} with hD
  have hmemD : ∀ x, x ∈ D ↔ x ∈ Z ∧ x ≠ u ∧ x ≠ v := by
    intro x; simp [hD]
  set AA := D.powerset.filter fun P ↦ F.RConn (insert u (insert v P)) with hAA
  have hfull : insert u (insert v D) = Z := by
    ext x
    simp only [Finset.mem_insert, hmemD]
    constructor
    · rintro (rfl | rfl | ⟨h, -⟩)
      · exact hu
      · exact hv
      · exact h
    · intro hx
      by_cases h1 : x = u
      · exact Or.inl h1
      · by_cases h2 : x = v
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
  have hne : AA.Nonempty := ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self D,
    by rw [hfull]; exact hc.2.1⟩⟩
  obtain ⟨P, hPm, hmin⟩ := Finset.exists_min_image AA Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hPm
  obtain ⟨hPD, hPc⟩ := hPm
  have hmin' : ∀ P' ⊆ D, F.RConn (insert u (insert v P')) → P.card ≤ P'.card :=
    fun P' h1 h2 ↦ hmin P' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩)
  have hPZ : P ⊆ Z := fun x hx ↦ ((hmemD x).mp (hPD hx)).1
  have huP : u ∉ P := fun h ↦ ((hmemD u).mp (hPD h)).2.1 rfl
  have hvP : v ∉ P := fun h ↦ ((hmemD v).mp (hPD h)).2.2 rfl
  set Q := insert u (insert v P) with hQ
  have hQZ : Q ⊆ Z := Finset.insert_subset hu (Finset.insert_subset hv hPZ)
  have huQ : u ∈ Q := Finset.mem_insert_self _ _
  have hvQ : v ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hQcard : Q.card = P.card + 2 := by
    rw [hQ, Finset.card_insert_of_notMem (by simp [huv, huP]),
      Finset.card_insert_of_notMem hvP]
  have hdgQ_pos : ∀ q ∈ Q, 1 ≤ F.dg Q q := by
    intro q hq
    by_cases hqu : q = u
    · subst hqu; exact hPc.dg_pos huQ hvQ huv
    · exact hPc.dg_pos hq huQ hqu
  have hsplitZ : ∀ q ∈ Q, F.dg Q q + F.dg (Z \ Q) q = 2 := by
    intro q hq
    rw [← dg_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQZ]
    exact hc.2.2 q (hQZ hq)
  -- (a) the internal vertices have degree two in `Q`
  have ha : ∀ p ∈ P, F.dg Q p = 2 := by
    intro p hp
    have hpQ : p ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
    have h1 := hdgQ_pos p hpQ
    have h2 := hsplitZ p hpQ
    by_contra h3
    have h4 : F.dg Q p = 1 := by omega
    have h5 : (F.drt {p} (Q \ {p})).card = 1 := by
      rw [card_drt_singleton]
      have := dg_union (F := F) (Finset.disjoint_sdiff (s := {p}) (t := Q)) p
      rw [Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hpQ),
        dg_self hcub (hZ (hPZ hp))] at this
      omega
    have h6 := hPc.sdiff_side (Finset.singleton_subset_iff.mpr hpQ) h5
    have h7 : Q \ {p} = insert u (insert v (P.erase p)) := by
      ext x
      simp only [hQ, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ⟨h | h | h, hxp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hxp, h⟩)
      · rintro (h | h | ⟨hxp, h⟩)
        · subst h; exact ⟨Or.inl rfl, fun h' ↦ huP (h' ▸ hp)⟩
        · subst h; exact ⟨Or.inr (Or.inl rfl), fun h' ↦ hvP (h' ▸ hp)⟩
        · exact ⟨Or.inr (Or.inr h), hxp⟩
    have := hmin' (P.erase p) ((Finset.erase_subset _ _).trans hPD) (h7 ▸ h6)
    have := Finset.card_erase_of_mem hp
    have := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  -- (b) `Q ≠ Z`
  have hDcard : D.card + 2 = Z.card := by
    have h1 := Finset.card_insert_of_notMem (s := insert v D) (a := u) (by
      rw [Finset.mem_insert, not_or]; exact ⟨huv, fun h ↦ ((hmemD u).mp h).2.1 rfl⟩)
    have h2 := Finset.card_insert_of_notMem (s := D) (a := v) (fun h ↦ ((hmemD v).mp h).2.2 rfl)
    rw [hfull] at h1
    omega
  have hQne : Q ≠ Z := by
    obtain ⟨i, j, hij, hi, hj, -⟩ := two_nbrs (hc.2.2 u hu)
    have hneq := hs u (hZ hu) i j hij
    have hiu : (F.mate (u, i)).1 ≠ u := F.loopless (u, i) (hZ hu) (hcub _ (hZ hu))
    have hju : (F.mate (u, j)).1 ≠ u := F.loopless (u, j) (hZ hu) (hcub _ (hZ hu))
    obtain ⟨p, hpD⟩ : ∃ p, p ∈ D := by
      by_cases hiv : (F.mate (u, i)).1 = v
      · exact ⟨_, (hmemD _).mpr ⟨hj, hju, fun h ↦ hneq (hiv.trans h.symm)⟩⟩
      · exact ⟨_, (hmemD _).mpr ⟨hi, hiu, hiv⟩⟩
    obtain ⟨hpZ, hpu, hpv⟩ := (hmemD p).mp hpD
    have hconn := hc.rconn_erase hcub hZ hpZ
    have he : Z.erase p = insert u (insert v (D.erase p)) := by
      rw [← hfull]
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxp, h | h | h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hxp, h⟩)
      · rintro (h | h | ⟨hxp, h⟩)
        · subst h; exact ⟨Ne.symm hpu, Or.inl rfl⟩
        · subst h; exact ⟨Ne.symm hpv, Or.inr (Or.inl rfl)⟩
        · exact ⟨hxp, Or.inr (Or.inr h)⟩
    have h1 := hmin' (D.erase p) (Finset.erase_subset _ _) (he ▸ hconn)
    have h2 := Finset.card_erase_of_mem hpD
    have h3 := Finset.card_pos.mpr ⟨p, hpD⟩
    intro hQZ'
    rw [← hQZ'] at hDcard
    omega
  -- (c) the ends have degree one in `Q`
  have hends : F.dg Q u = 1 ∧ F.dg Q v = 1 := by
    have h1 := ht Q hQZ ⟨u, huQ⟩ hQne
    rw [card_drt, hQ, Finset.sum_insert (by simp [huv, huP]), Finset.sum_insert hvP] at h1
    have h0 : ∑ p ∈ P, F.dg (Z \ Q) p = 0 := Finset.sum_eq_zero fun p hp ↦ by
      have := hsplitZ p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
      rw [ha p hp] at this; omega
    rw [← hQ, h0] at h1
    have hu1 := hsplitZ u huQ
    have hv1 := hsplitZ v hvQ
    have hu2 := hdgQ_pos u huQ
    have hv2 := hdgQ_pos v hvQ
    omega
  -- (d) the other arc is at least as long
  have hd : 2 * P.card + 2 ≤ Z.card := by
    set P' := Z \ Q with hP'
    have hP'D : P' ⊆ D := fun x hx ↦ by
      obtain ⟨hxZ, hxQ⟩ := Finset.mem_sdiff.mp hx
      exact (hmemD x).mpr ⟨hxZ, fun h ↦ hxQ (h ▸ huQ), fun h ↦ hxQ (h ▸ hvQ)⟩
    have hE : insert u (insert v P') = Z \ P := by
      ext x
      simp only [hP', hQ, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (rfl | rfl | ⟨hx, hxQ⟩)
        · exact ⟨hu, huP⟩
        · exact ⟨hv, hvP⟩
        · exact ⟨hx, fun h ↦ hxQ (Or.inr (Or.inr h))⟩
      · rintro ⟨hx, hxP⟩
        by_cases h1 : x = u
        · exact Or.inl h1
        · by_cases h2 : x = v
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨hx, by tauto⟩)
    have hconn : F.RConn (Z \ P) := by
      intro X hX hXne hXZ
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      set Y := (Z \ P) \ X with hY
      have hYne : Y.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact hXZ (Finset.Subset.antisymm hX h)
      have hXZ' : X ⊆ Z := hX.trans Finset.sdiff_subset
      have hYZ : Y ⊆ Z := Finset.sdiff_subset.trans Finset.sdiff_subset
      have hXP : Disjoint X P := Finset.disjoint_of_subset_left hX Finset.sdiff_disjoint
      have hYP : Disjoint Y P :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
      have hXY : Disjoint X Y := Finset.disjoint_sdiff
      have hXZne : X ≠ Z := fun h ↦
        hXZ (Finset.Subset.antisymm hX (by rw [h]; exact Finset.sdiff_subset))
      have hYZne : Y ≠ Z := by
        obtain ⟨x, hx⟩ := hXne
        intro h
        have : x ∈ Y := h ▸ hXZ' hx
        exact (Finset.mem_sdiff.mp this).2 hx
      have e1 : Z \ X = Y ∪ P := by
        ext x
        simp only [hY, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx, hxX⟩
          by_cases hxP : x ∈ P
          · exact Or.inr hxP
          · exact Or.inl ⟨⟨hx, hxP⟩, hxX⟩
        · rintro (⟨⟨hx, _⟩, hxX⟩ | hxP)
          · exact ⟨hx, hxX⟩
          · exact ⟨hPZ hxP, fun h ↦ Finset.disjoint_left.mp hXP h hxP⟩
      have e2 : Z \ Y = X ∪ P := by
        ext x
        simp only [hY, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx, hxY⟩
          by_cases hxP : x ∈ P
          · exact Or.inr hxP
          · left; by_contra hxX; exact hxY ⟨⟨hx, hxP⟩, hxX⟩
        · rintro (hxX | hxP)
          · exact ⟨hXZ' hxX, fun h ↦ h.2 hxX⟩
          · exact ⟨hPZ hxP, fun h ↦ h.1.2 hxP⟩
      have hX2 : 2 ≤ (F.drt X P).card := by
        have := ht X hXZ' hXne hXZne
        rw [e1, drt_union_right _ hYP, hcon] at this
        simpa using this
      have hY2 : 2 ≤ (F.drt Y P).card := by
        have := ht Y hYZ hYne hYZne
        rw [e2, drt_union_right _ hXP, card_drt_comm Y X, hcon] at this
        simpa using this
      have hsum : (F.drt X P).card + (F.drt Y P).card = (F.drt P (Z \ P)).card := by
        rw [← drt_union_left hXY, Finset.union_sdiff_of_subset hX, card_drt_comm]
      have hPQ : P ⊆ Q := fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      have hle : (F.drt P (Z \ P)).card ≤ 2 := by
        rw [card_drt]
        have hdis1 : Disjoint ({u} : Finset V) (insert v P') :=
          Finset.disjoint_singleton_left.mpr (by
            simp only [Finset.mem_insert, hP', Finset.mem_sdiff, not_or]
            exact ⟨huv, fun h ↦ h.2 huQ⟩)
        have hdis2 : Disjoint ({v} : Finset V) P' :=
          Finset.disjoint_singleton_left.mpr (by
            simp only [hP', Finset.mem_sdiff, not_and, not_not]
            exact fun _ ↦ hvQ)
        have hdgP : ∀ p ∈ P, F.dg (Z \ P) p = F.dg {u} p + F.dg {v} p := by
          intro p hp
          rw [← hE, Finset.insert_eq, dg_union hdis1, Finset.insert_eq, dg_union hdis2]
          have : F.dg P' p = 0 := by
            have := hsplitZ p (hPQ hp)
            rw [ha p hp] at this; omega
          omega
        rw [Finset.sum_congr rfl hdgP, Finset.sum_add_distrib, ← card_drt, ← card_drt,
          card_drt_comm, card_drt_comm P, card_drt_singleton, card_drt_singleton]
        have := dg_mono (F := F) hPQ u
        have := dg_mono (F := F) hPQ v
        omega
      omega
    have h1 := hmin' P' hP'D (hE ▸ hconn)
    have h2 : P'.card + Q.card = Z.card := Finset.card_sdiff_add_card_eq_card hQZ
    omega
  exact ⟨P, hPZ, huP, hvP, hd, hPc, ha, hends.1, hends.2⟩

end Frame

end GraphPuzzles.EvenCycles
