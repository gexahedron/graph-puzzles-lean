module

public import GraphPuzzles.EvenCycles.Cap5

@[expose] public section

/-!
# §6 (`sec:cap`), part 6: the attachment edges at `O`, and the frame of Case 2

The paper's claims "`u_a ≠ u_b` whenever `|V(O)| ≥ 2`" (`tA_fst_ne`) and "every vertex
`u ∈ V(O)` is an end of at most one inactive attachment edge" (`inactive_unique`) are proved
from the separation property of Lemma 5.1: a vertex of `O` with two attachment edges is a side
`{u}` of `O`, so it is `u_a` or `u_b`, but not both.

The frame `S = O + f` of Case 2 (`capData2`): the darts of the active attachment edges at
`u_a` and `u_b` are joined, the inactive ones dangle. With `marked = true` the edge `f` is
marked (odd `D_L`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

theorem fin3_cover : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by
  decide

variable (hcub : F.Cubic) {Z : Finset V} (hZv : Z ⊆ F.vs)

theorem exists_dart_to_O (hOc : F.RConn (F.vs \ Z)) (hO2 : 2 ≤ (F.vs \ Z).card) {u : V}
    (hu : u ∈ F.vs \ Z) : ∃ i, (F.mate (u, i)).1 ∈ F.vs \ Z := by
  have hne : ({u} : Finset V) ≠ F.vs \ Z := fun h ↦ by
    have := congrArg Finset.card h
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨d, hd⟩ := hOc {u} (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u) hne
  obtain ⟨h1, h2⟩ := mem_drt.mp hd
  rw [Finset.mem_singleton] at h1
  refine ⟨d.2, ?_⟩
  have : (u, d.2) = d := Prod.ext h1.symm rfl
  rw [this]
  exact (Finset.mem_sdiff.mp h2).1

theorem not_three_att (hOc : F.RConn (F.vs \ Z)) (hO2 : 2 ≤ (F.vs \ Z).card) {u : V}
    (hu : u ∈ F.vs \ Z) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (F.mate (u, i)).1 ∈ Z) (hj : (F.mate (u, j)).1 ∈ Z) (hk : (F.mate (u, k)).1 ∈ Z) :
    False := by
  obtain ⟨l, hl⟩ := exists_dart_to_O hOc hO2 hu
  rcases fin3_cover i j k hij hik hjk l with rfl | rfl | rfl
  · exact (Finset.mem_sdiff.mp hl).2 hi
  · exact (Finset.mem_sdiff.mp hl).2 hj
  · exact (Finset.mem_sdiff.mp hl).2 hk

include hcub hZv in
/-- A vertex of `O` with two attachment edges is a side `{u}` of `O`. -/
theorem side_of_two (hOc : F.RConn (F.vs \ Z)) (hO2 : 2 ≤ (F.vs \ Z).card) {u : V}
    (hu : u ∈ F.vs \ Z) {i j : Fin 3} (hij : i ≠ j) (hi : (F.mate (u, i)).1 ∈ Z)
    (hj : (F.mate (u, j)).1 ∈ Z) : F.IsSide (F.vs \ Z) {u} := by
  classical
  refine ⟨Finset.singleton_subset_iff.mpr hu, Finset.singleton_nonempty u, ?_⟩
  have huv := (Finset.mem_sdiff.mp hu).1
  have hne : ({u} : Finset V) ≠ F.vs \ Z := fun h ↦ by
    have := congrArg Finset.card h
    rw [Finset.card_singleton] at this
    omega
  have hpos := (hOc {u} (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
    hne).card_pos
  rw [card_drt_singleton] at hpos ⊢
  have h2 : 2 ≤ F.dg Z u := by
    have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter fun k ↦ (F.mate (u, k)).1 ∈ Z := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hij] at this
  have h3 := dg_compl hZv huv
  have h4 := F.dg_mono (Finset.sdiff_subset : (F.vs \ Z) \ {u} ⊆ F.vs \ Z) u
  omega

end Frame

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}
variable {hcub : F.Cubic} {Z : Finset V} {hZv : Z ⊆ F.vs} {hZc : F.ICyc Z}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)
  (hOc : F.RConn (F.vs \ Z)) (hO2 : 2 ≤ (F.vs \ Z).card) {pa pb : T.Pos}
  (hsep : ∀ X, F.IsSide (F.vs \ Z) X → ((tA T pa).1 ∈ X ↔ (tA T pb).1 ∉ X))

theorem tA_eta (p : T.Pos) : tA T p = ((tA T p).1, (tA T p).2) := rfl

theorem tA_att_mem (p : T.Pos) : (F.mate ((tA T p).1, (tA T p).2)).1 ∈ Z := by
  rw [← tA_eta, mate_tA]; exact att_mem T p

include hOc hO2 hsep in
/-- `u_a ≠ u_b` (for `|V(O)| ≥ 2`). -/
theorem tA_fst_ne (hab : pa ≠ pb) : (tA T pa).1 ≠ (tA T pb).1 := by
  intro h
  have hij : (tA T pa).2 ≠ (tA T pb).2 := fun h' ↦ hab (tA_injective T (Prod.ext h h'))
  have hs := side_of_two hcub hZv hOc hO2 (tA_mem_O T pa) hij (tA_att_mem T pa)
    (by rw [h]; exact tA_att_mem T pb)
  have := hsep _ hs
  rw [h] at this
  simp at this

include hOc hO2 hsep in
/-- **Every vertex of `O` is an end of at most one inactive attachment edge.** -/
theorem inactive_unique {A : Finset T.Pos} (ha : pa ∈ A) (hb : pb ∈ A) {p q : T.Pos}
    (hp : p ∉ A) (hq : q ∉ A) (hpq : (tA T p).1 = (tA T q).1) : p = q := by
  by_contra hne
  have hij : (tA T p).2 ≠ (tA T q).2 := fun h' ↦ hne (tA_injective T (Prod.ext hpq h'))
  have hs := side_of_two hcub hZv hOc hO2 (tA_mem_O T p) hij (tA_att_mem T p)
    (by rw [hpq]; exact tA_att_mem T q)
  have key : ∀ r ∈ A, (tA T r).1 = (tA T p).1 → False := by
    intro r hr hru
    have hrp : r ≠ p := fun h ↦ hp (h ▸ hr)
    have hrq : r ≠ q := fun h ↦ hq (h ▸ hr)
    have h1 : (tA T r).2 ≠ (tA T p).2 := fun h' ↦ hrp (tA_injective T (Prod.ext hru h'))
    have h2 : (tA T r).2 ≠ (tA T q).2 := fun h' ↦ hrq (tA_injective T (Prod.ext
      (hru.trans hpq) h'))
    exact not_three_att hOc hO2 (tA_mem_O T p) hij (Ne.symm h1) (Ne.symm h2)
      (tA_att_mem T p) (by rw [hpq]; exact tA_att_mem T q) (by rw [← hru]; exact tA_att_mem T r)
  have := hsep _ hs
  by_cases hua : (tA T pa).1 = (tA T p).1
  · exact key pa ha hua
  · have hub : (tA T pb).1 = (tA T p).1 := by
      by_contra hub
      exact (this.mpr (by simpa using hub)) |> fun h ↦ hua (by simpa using h)
    exact key pb hb hub

end Pres

end GraphPuzzles.EvenCycles
