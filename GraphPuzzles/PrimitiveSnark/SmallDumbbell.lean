module

public import GraphPuzzles.PrimitiveSnark.SmallCheck
public import GraphPuzzles.FinGraph.FinGraphIsoMk

@[expose] public section

/-!
# Small lane: the dumbbell graph, the graph `Q`, and snarks that are not `2`-connected

* The dumbbell graph `Db` is a bicritical snark (it has loops) that is not `2`-connected, and the
  graph `Q` of Proposition 1.3 is a snark (verified colouring search).
* A cubic graph with at most one vertex is colourable: it has no vertex (and then no edge), since
  one vertex would have even degree.
* **A bicritical snark that is not `2`-connected is isomorphic to `Db`** (proof of Corollary 1.2,
  second part).  A bicritical snark `G` with at least three vertices has no loop (a loop at `u`
  survives in `G - {x, y}` for `x, y ≠ u`), and every cut `δ(S)` with at least two vertices on
  each side has at least four edges (both poles are colourable by bicriticality, and a cut of at
  most three edges with colourable poles gives a colouring).  So every nonempty `Y` with at least
  two vertices outside has `|δ(Y)| ≥ 2` (a single vertex without loops has three boundary
  edges); hence `G` is connected, and `G - v` is connected for every `v`, because a splitting of
  `V(G) - v` into `Y` and `Z` with no edge between them would give `|δ(Y)| + |δ(Z)| ≤ |δ({v})| = 3`.
  So `G` is `2`-connected.  With two vertices, a cubic graph is the dumbbell graph (if it has a
  loop) or consists of three parallel edges, which is colourable.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Small

open Finset FinGraph

/-! ## The dumbbell graph and `Q` -/

theorem dumbbell_isCubicGraph : IsCubicGraph dumbbell := by decide +kernel

theorem dumbbell_not_colourable : ¬ dumbbell.Colourable :=
  not_colourable_of_noCol dumbbell_isCubicGraph.1 [0] (by decide +kernel) (by decide +kernel)

theorem dumbbell_isBicritical' : dumbbell.IsBicritical := by
  intro x hx y hy hxy
  have hall : ∀ x ∈ dumbbell.Vs, ∀ y ∈ dumbbell.Vs, x ≠ y → dumbbell.Vs \ {x, y} = ∅ := by
    decide +kernel
  rw [hall x hx y hy hxy]
  exact ⟨_, isColouring_code (d := fun _ ↦ 1) (by decide +kernel)⟩

theorem dumbbell_not_twoConnected' : ¬ TwoConnected dumbbell :=
  fun h ↦ absurd h.2.1 (by decide +kernel)

theorem graphQ_isCubicGraph : IsCubicGraph graphQ := by decide +kernel

theorem graphQ_not_colourable : ¬ graphQ.Colourable :=
  not_colourable_of_noCol graphQ_isCubicGraph.1 [8, 2, 3, 0, 1, 4, 7, 5, 6] (by decide +kernel)
    (by decide +kernel)

/-! ## Counting -/

variable {G : FinGraph}

theorem bd_Vs_eq_empty (hcl : G.IsClosed) : G.bd G.Vs = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_bd] at he
  exact he.2 ⟨fun _ ↦ hcl e he.1 1, fun _ ↦ hcl e he.1 0⟩

theorem edgesIn_Vs_eq (hcl : G.IsClosed) : G.edgesIn G.Vs = G.Es := by
  ext e
  rw [mem_edgesIn]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, hcl e he⟩⟩

/-- The handshake identity `3 |V| = 2 |E|` of a cubic graph. -/
theorem three_mul_card_Vs (hG : IsCubicGraph G) : 3 * G.Vs.card = 2 * G.Es.card := by
  have h := three_mul_card_eq hG.2 (Finset.Subset.refl G.Vs)
  rw [bd_Vs_eq_empty hG.1, edgesIn_Vs_eq hG.1, Finset.card_empty, add_zero] at h
  exact h

/-- A cubic graph with at most one vertex is colourable. -/
theorem colourable_of_card_le_one' (hG : IsCubicGraph G) (h : G.Vs.card ≤ 1) : G.Colourable := by
  have h3 := three_mul_card_Vs hG
  have h0 : G.Vs = ∅ := Finset.card_eq_zero.mp (by omega)
  refine ⟨fun _ ↦ (1, 0), fun e he ↦ ?_, fun v hv ↦ ?_⟩
  · have := hG.1 e he 0
    rw [h0] at this
    exact absurd this (Finset.notMem_empty _)
  · rw [h0] at hv
    exact absurd hv (Finset.notMem_empty _)

/-! ## Bicritical snarks with at least three vertices are `2`-connected -/

theorem fin2_eq_or_eq_rev (i j : Fin 2) : j = i ∨ j = Fin.rev i := by
  revert i j
  decide

theorem mem_bd_of_ends {X : Finset ℕ} {e : ℕ} (he : e ∈ G.Es) {i : Fin 2}
    (h1 : G.ends e i ∈ X) (h2 : G.ends e (Fin.rev i) ∉ X) : e ∈ G.bd X := by
  rw [mem_bd]
  refine ⟨he, fun hiff ↦ ?_⟩
  rcases fin2_eq_or_eq_rev 0 i with rfl | rfl
  · exact h2 (hiff.mp h1)
  · exact h2 (hiff.mpr h1)

theorem no_loop_of_bicritical (hcl : G.IsClosed) (hb : G.IsBicritical) (h3 : 3 ≤ G.Vs.card)
    {e : ℕ} (he : e ∈ G.Es) : G.ends e 0 ≠ G.ends e 1 := by
  intro hloop
  have hu : G.ends e 0 ∈ G.Vs := hcl e he 0
  have h2 : 1 < (G.Vs.erase (G.ends e 0)).card := by
    rw [Finset.card_erase_of_mem hu]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  have hcol := hb x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  have huX : G.ends e 0 ∈ G.Vs \ {x, y} := by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hu, ?_⟩
    rintro (h | h)
    · exact Finset.ne_of_mem_erase hx h.symm
    · exact Finset.ne_of_mem_erase hy h.symm
  exact not_colourable_of_loop he huX hloop hcol

theorem card_bd_singleton (hcub : G.IsCubic) (hnl : ∀ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1)
    {u : ℕ} (hu : u ∈ G.Vs) : (G.bd {u}).card = 3 := by
  have h := three_mul_card_eq hcub (Finset.singleton_subset_iff.mpr hu)
  have h0 : G.edgesIn {u} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_edgesIn] at he
    have h0 := he.2 0
    have h1 := he.2 1
    rw [Finset.mem_singleton] at h0 h1
    exact hnl e he.1 (h0.trans h1.symm)
  rw [h0, Finset.card_singleton, Finset.card_empty] at h
  omega

section TwoConnected

variable (hcl : G.IsClosed) (hcub : G.IsCubic) (hnc : ¬ G.Colourable) (hb : G.IsBicritical)
include hcl hcub hnc hb

theorem four_le_card_bd {S : Finset ℕ} (hS : S ⊆ G.Vs) (h1 : 2 ≤ S.card)
    (h2 : 2 ≤ (G.Vs \ S).card) : 4 ≤ (G.bd S).card := by
  by_contra hlt
  push Not at hlt
  exact hnc (colourable_of_small_cut hcl hcub hS (by omega) (hb.pole_colourable hS h2)
    (hb.pole_colourable Finset.sdiff_subset (by rw [Finset.sdiff_sdiff_eq_self hS]; exact h1)))

theorem two_le_card_bd (hnl : ∀ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1) {Y : Finset ℕ}
    (hY : Y ⊆ G.Vs) (hne : Y.Nonempty) (h2 : 2 ≤ (G.Vs \ Y).card) : 2 ≤ (G.bd Y).card := by
  rcases Nat.lt_or_ge Y.card 2 with h | h
  · have hpos := hne.card_pos
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (show Y.card = 1 by omega)
    rw [card_bd_singleton hcub hnl (hY (Finset.mem_singleton_self u))]
    omega
  · have := four_le_card_bd hcl hcub hnc hb hY h h2
    omega

theorem connected_of_bicritical (h3 : 3 ≤ G.Vs.card) : Connected G := by
  have hnl : ∀ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1 := fun e he ↦ no_loop_of_bicritical hcl hb h3 he
  refine ⟨Finset.card_pos.mp (by omega), fun Y hY hYne hYne' ↦ ?_⟩
  have hc : (G.Vs \ Y).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    exact hYne' (Finset.Subset.antisymm hY (Finset.sdiff_eq_empty_iff_subset.mp h))
  have hbd : 1 ≤ (G.bd Y).card := by
    rcases Nat.lt_or_ge (G.Vs \ Y).card 2 with h | h
    · have hcard : (G.Vs \ Y).card = G.Vs.card - Y.card := Finset.card_sdiff_of_subset hY
      have hle := Finset.card_le_card hY
      have hpos := hc.card_pos
      have := two_le_card_bd hcl hcub hnc hb hnl Finset.sdiff_subset hc
        (by rw [Finset.sdiff_sdiff_eq_self hY]; omega)
      rw [bd_compl hcl] at this
      omega
    · have := two_le_card_bd hcl hcub hnc hb hnl hY hYne h
      omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hbd
  exact ⟨e, mem_edgesIn.mpr ⟨bd_subset Y he, hcl e (bd_subset Y he)⟩, (mem_bd.mp he).2⟩

theorem erase_inducedConnected_of_bicritical (h3 : 3 ≤ G.Vs.card) {v : ℕ} (hv : v ∈ G.Vs) :
    InducedConnected G (G.Vs.erase v) := by
  have hnl : ∀ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1 := fun e he ↦ no_loop_of_bicritical hcl hb h3 he
  refine ⟨?_, fun Y hY hYne hYne' ↦ ?_⟩
  · rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  by_contra hno
  push Not at hno
  have hnoY : ∀ e ∈ G.edgesIn (G.Vs.erase v), (G.ends e 0 ∈ Y ↔ G.ends e 1 ∈ Y) := hno
  set Z := G.Vs.erase v \ Y with hZ
  have hZsub : Z ⊆ G.Vs.erase v := Finset.sdiff_subset
  have hZne : Z.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    exact hYne' (Finset.Subset.antisymm hY (Finset.sdiff_eq_empty_iff_subset.mp h))
  -- the boundary of a side lies at `v`
  have claim : ∀ W ⊆ G.Vs.erase v,
      (∀ e ∈ G.edgesIn (G.Vs.erase v), (G.ends e 0 ∈ W ↔ G.ends e 1 ∈ W)) →
      G.bd W ⊆ G.bd {v} := by
    intro W hW hWno e he
    have heE := bd_subset W he
    obtain ⟨i, hi, hi'⟩ := bd_side he
    have hother : G.ends e (Fin.rev i) = v := by
      by_contra hne
      have hin : e ∈ G.edgesIn (G.Vs.erase v) := by
        rw [mem_edgesIn]
        refine ⟨heE, fun j ↦ ?_⟩
        rcases fin2_eq_or_eq_rev i j with rfl | rfl
        · exact hW hi
        · exact Finset.mem_erase.mpr ⟨hne, hcl e heE _⟩
      exact (mem_bd.mp he).2 (hWno e hin)
    refine mem_bd_of_ends heE (i := Fin.rev i)
      (by rw [hother]; exact Finset.mem_singleton_self v) ?_
    rw [Fin.rev_rev, Finset.mem_singleton]
    exact Finset.ne_of_mem_erase (hW hi)
  have hnoZ : ∀ e ∈ G.edgesIn (G.Vs.erase v), (G.ends e 0 ∈ Z ↔ G.ends e 1 ∈ Z) := by
    intro e he
    have h0 := (mem_edgesIn.mp he).2 0
    have h1 := (mem_edgesIn.mp he).2 1
    have hiff := hnoY e he
    rw [hZ, Finset.mem_sdiff, Finset.mem_sdiff]
    tauto
  have hcY := claim Y hY hnoY
  have hcZ := claim Z hZsub hnoZ
  have hdisj : Disjoint (G.bd Y) (G.bd Z) := by
    rw [Finset.disjoint_left]
    intro e heY heZ
    have heE := bd_subset Y heY
    obtain ⟨i, hi, -⟩ := bd_side heY
    obtain ⟨j, hj, -⟩ := bd_side heZ
    rcases fin2_eq_or_eq_rev i j with rfl | rfl
    · exact (Finset.mem_sdiff.mp hj).2 hi
    · have hin : e ∈ G.edgesIn (G.Vs.erase v) := by
        rw [mem_edgesIn]
        refine ⟨heE, fun k ↦ ?_⟩
        rcases fin2_eq_or_eq_rev i k with rfl | rfl
        · exact hY hi
        · exact hZsub hj
      exact (mem_bd.mp heY).2 (hnoY e hin)
  have hsum : (G.bd Y).card + (G.bd Z).card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← card_bd_singleton hcub hnl hv]
    exact Finset.card_le_card (Finset.union_subset hcY hcZ)
  have hvY : v ∉ Y := fun h ↦ Finset.ne_of_mem_erase (hY h) rfl
  have hvZ : v ∉ Z := fun h ↦ Finset.ne_of_mem_erase (hZsub h) rfl
  obtain ⟨y, hy⟩ := hYne
  obtain ⟨z, hz⟩ := hZne
  have hzY : z ∉ Y := (Finset.mem_sdiff.mp hz).2
  have hyZ : y ∉ Z := fun h ↦ (Finset.mem_sdiff.mp h).2 hy
  have h2Y : 2 ≤ (G.Vs \ Y).card := Finset.one_lt_card.mpr
    ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvY⟩, z,
      Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (hZsub hz), hzY⟩,
      fun h ↦ hvZ (h ▸ hz)⟩
  have h2Z : 2 ≤ (G.Vs \ Z).card := Finset.one_lt_card.mpr
    ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvZ⟩, y,
      Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (hY hy), hyZ⟩,
      fun h ↦ hvY (h ▸ hy)⟩
  have hbY := two_le_card_bd hcl hcub hnc hb hnl (hY.trans (Finset.erase_subset v G.Vs))
    ⟨y, hy⟩ h2Y
  have hbZ := two_le_card_bd hcl hcub hnc hb hnl (hZsub.trans (Finset.erase_subset v G.Vs))
    ⟨z, hz⟩ h2Z
  omega

/-- **A bicritical snark with at least three vertices is `2`-connected.** -/
theorem twoConnected_of_bicritical (h3 : 3 ≤ G.Vs.card) : TwoConnected G :=
  ⟨connected_of_bicritical hcl hcub hnc hb h3, by omega,
    fun _ hv ↦ erase_inducedConnected_of_bicritical hcl hcub hnc hb h3 hv⟩

end TwoConnected

/-! ## Cubic graphs with two vertices -/

theorem dumbbell_ends_zero (i : Fin 2) : dumbbell.ends 0 i = 0 := by
  revert i
  decide

theorem dumbbell_ends_one (i : Fin 2) : dumbbell.ends 1 i = 1 := by
  revert i
  decide

theorem dumbbell_ends_two : dumbbell.ends 2 0 = 0 ∧ dumbbell.ends 2 1 = 1 := by decide

/-- **A cubic graph with two vertices and no colouring is the dumbbell graph.** -/
theorem iso_dumbbell_of_card_two (hG : IsCubicGraph G) (hnc : ¬ G.Colourable)
    (h2 : G.Vs.card = 2) : Nonempty (Iso G dumbbell) := by
  obtain ⟨a, b, hab, hV⟩ := Finset.card_eq_two.mp h2
  have hE3 : G.Es.card = 3 := by
    have := three_mul_card_Vs hG
    omega
  by_cases hl : ∃ ℓ ∈ G.Es, G.ends ℓ 0 = G.ends ℓ 1
  · obtain ⟨ℓ, hℓ, hloop⟩ := hl
    have hu : G.ends ℓ 0 ∈ G.Vs := hG.1 ℓ hℓ 0
    set u := G.ends ℓ 0 with hu_def
    obtain ⟨w, hwu, hVuw⟩ : ∃ w, w ≠ u ∧ G.Vs = {u, w} := by
      rw [hV] at hu ⊢
      rcases Finset.mem_insert.mp hu with h | h
      · exact ⟨b, fun h' ↦ hab (h.symm.trans h'.symm), by rw [← h]⟩
      · rw [Finset.mem_singleton] at h
        exact ⟨a, fun h' ↦ hab (h'.trans h), by rw [← h, Finset.pair_comm]⟩
    have hw : w ∈ G.Vs := by rw [hVuw]; simp
    have hmemV : ∀ x ∈ G.Vs, x = u ∨ x = w := by
      intro x hx
      rw [hVuw, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx
    -- the half-edges at `u`
    set H := G.halfEdgesIn G.Es u with hH
    have hdeg : H.card = 3 := hG.2 u hu
    have hℓ0 : (ℓ, (0 : Fin 2)) ∈ H := mem_halfEdgesIn.mpr ⟨hℓ, rfl⟩
    have hℓ1 : (ℓ, (1 : Fin 2)) ∈ H := mem_halfEdgesIn.mpr ⟨hℓ, hloop.symm⟩
    have hsub : ({(ℓ, 0), (ℓ, 1)} : Finset (ℕ × Fin 2)) ⊆ H := by
      intro h hh
      rw [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact hℓ0
      · exact hℓ1
    have hS : (H \ {(ℓ, 0), (ℓ, 1)}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hdeg, Finset.card_pair (by simp)]
    obtain ⟨⟨f, j⟩, hfj⟩ := Finset.card_eq_one.mp hS
    have hfjm : (f, j) ∈ H \ {(ℓ, 0), (ℓ, 1)} := by rw [hfj]; exact Finset.mem_singleton_self _
    rw [Finset.mem_sdiff] at hfjm
    obtain ⟨hfE, hfu⟩ := mem_halfEdgesIn.mp hfjm.1
    have hfℓ : f ≠ ℓ := by
      rintro rfl
      rcases fin2_eq_or_eq_rev 0 j with rfl | rfl
      · exact hfjm.2 (by simp)
      · exact hfjm.2 (by simp)
    have hrest : ∀ e ∈ G.Es, e ≠ ℓ → ∀ k, G.ends e k = u → e = f ∧ k = j := by
      intro e he heℓ k hk
      have hm : (e, k) ∈ H \ {(ℓ, 0), (ℓ, 1)} := by
        rw [Finset.mem_sdiff]
        exact ⟨mem_halfEdgesIn.mpr ⟨he, hk⟩, by simp [heℓ]⟩
      rw [hfj, Finset.mem_singleton, Prod.mk.injEq] at hm
      exact hm
    have hfw : G.ends f (Fin.rev j) = w := by
      rcases hmemV _ (hG.1 f hfE (Fin.rev j)) with h | h
      · have := (hrest f hfE hfℓ (Fin.rev j) h).2
        rcases fin2_eq_or_eq_rev 0 j with rfl | rfl <;> exact absurd this (by decide)
      · exact h
    -- the third edge
    have hT : ((G.Es.erase ℓ).erase f).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfℓ, hfE⟩),
        Finset.card_erase_of_mem hℓ, hE3]
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hT
    have hgm : g ∈ (G.Es.erase ℓ).erase f := by rw [hg]; exact Finset.mem_singleton_self g
    rw [Finset.mem_erase, Finset.mem_erase] at hgm
    obtain ⟨hgf, hgℓ, hgE⟩ := hgm
    have hgw : ∀ k, G.ends g k = w := by
      intro k
      rcases hmemV _ (hG.1 g hgE k) with h | h
      · exact absurd (hrest g hgE hgℓ k h).1 hgf
      · exact h
    have hEs : ∀ e ∈ G.Es, e = ℓ ∨ e = f ∨ e = g := by
      intro e he
      by_contra h
      push Not at h
      have hm : e ∈ (G.Es.erase ℓ).erase f :=
        Finset.mem_erase.mpr ⟨h.2.1, Finset.mem_erase.mpr ⟨h.1, he⟩⟩
      rw [hg, Finset.mem_singleton] at hm
      exact h.2.2 hm
    have hDV : dumbbell.Vs = {0, 1} := by decide +kernel
    have hDE : dumbbell.Es = {0, 1, 2} := by decide +kernel
    refine ⟨Iso.mk'' hG.1 (fun x ↦ if x = u then 0 else 1)
      (fun e ↦ if e = ℓ then 0 else if e = f then 2 else 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro v _
      rw [hDV]
      split_ifs <;> simp
    · intro v hv
      rw [hDV, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨u, hu, ite_eq_left rfl⟩
      · exact ⟨w, hw, ite_eq_right hwu⟩
    · intro x hx y hy hxy
      rcases hmemV x hx with rfl | rfl <;> rcases hmemV y hy with rfl | rfl
      · rfl
      · simp only [ite_eq_right hwu] at hxy
        exact absurd hxy (by decide)
      · simp only [ite_eq_right hwu] at hxy
        exact absurd hxy (by decide)
      · rfl
    · intro e _
      rw [hDE]
      split_ifs <;> simp
    · intro e he
      rw [hDE, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨ℓ, hℓ, ite_eq_left rfl⟩
      · exact ⟨g, hgE, by rw [ite_eq_right hgℓ, ite_eq_right hgf]⟩
      · exact ⟨f, hfE, by rw [ite_eq_right hfℓ, ite_eq_left rfl]⟩
    · intro d hd e he hde
      have hfℓ' := Ne.symm hfℓ
      rcases hEs d hd with rfl | rfl | rfl <;> rcases hEs e he with rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso; simp only [ite_eq_left, ite_eq_right hfℓ, ite_eq_right hgℓ, ite_eq_right hgf, ite_eq_right hfℓ']
            at hde; exact absurd hde (by decide))
    · intro e he
      have hfv : ∀ x, x = u → (if x = u then 0 else 1) = 0 := fun x hx ↦ ite_eq_left hx
      have hfv' : ∀ x, x = w → (if x = u then 0 else 1) = 1 := fun x hx ↦ ite_eq_right (hx ▸ hwu)
      rcases hEs e he with h | h | h <;> rw [h]
      · left
        rw [ite_eq_left (rfl : ℓ = ℓ), hfv (G.ends ℓ 0) rfl, hfv (G.ends ℓ 1) hloop.symm,
          dumbbell_ends_zero, dumbbell_ends_zero]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hfℓ, ite_eq_left (rfl : f = f)]
        have hj : j = 0 ∨ j = 1 := by omega
        rcases hj with rfl | rfl
        · left
          rw [show (Fin.rev 0 : Fin 2) = 1 by decide] at hfw
          rw [hfv _ hfu, hfv' _ hfw]
          exact dumbbell_ends_two
        · right
          rw [show (Fin.rev 1 : Fin 2) = 0 by decide] at hfw
          rw [hfv _ hfu, hfv' _ hfw]
          exact dumbbell_ends_two
      · left
        rw [ite_eq_right hgℓ, ite_eq_right hgf, hfv' _ (hgw 0), hfv' _ (hgw 1), dumbbell_ends_one,
          dumbbell_ends_one]
        exact ⟨rfl, rfl⟩
  · push Not at hl
    exfalso
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, hE⟩ := Finset.card_eq_three.mp hE3
    refine hnc ⟨_, isColouring_code (d := fun e ↦ if e = e₁ then 1 else if e = e₂ then 2 else 3)
      ?_⟩
    intro v _ h₁ hh₁ h₂ hh₂ heq
    obtain ⟨he₁, hv₁⟩ := mem_halfEdgesIn.mp hh₁
    obtain ⟨he₂, hv₂⟩ := mem_halfEdgesIn.mp hh₂
    have hedge : h₁.1 = h₂.1 := by
      rw [hE, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      by_contra hne
      rcases he₁ with h | h | h <;> rcases he₂ with h' | h' | h' <;>
        simp only [h, h'] at heq hne <;>
        simp [h12.symm, h13.symm, h23.symm, normCode] at heq hne
    obtain ⟨e, i⟩ := h₁
    obtain ⟨e', i'⟩ := h₂
    simp only at hedge hv₁ hv₂ he₁
    subst hedge
    have hii : i = i' := by
      rcases fin2_eq_or_eq_rev i i' with h | h
      · exact h.symm
      · exfalso
        apply hl e he₁
        rcases fin2_eq_or_eq_rev 0 i with rfl | rfl
        · rw [h] at hv₂
          exact hv₁.trans hv₂.symm
        · rw [h] at hv₂
          exact hv₂.trans hv₁.symm
    rw [hii]

end Small
end PrimitiveSnark
end GraphPuzzles
