module

public import GraphPuzzles.PrimitiveSnark.CutMovable
public import GraphPuzzles.PrimitiveSnark.CutBranch

@[expose] public section

/-!
# Lemma 4.6 of *Graph Puzzles IV.5*: balanced partitions of size at least `s + 1`

Let `{X, Y}` be a balanced partition of size `m ≥ s + 1` with `G[X]` leafless.

* **Case A** (`rich_movable`): some `y` is movable in `Y`.  Exchange it with a vertex `x`
  movable in `X` and not adjacent to `y` (Lemma 4.5).
* **Case B** (`rich_rigid`): no vertex is movable in `Y`.  Then every vertex of a cyclic
  component `K` of `G[Y]` has three neighbours in `Y`.  Move a pendant tree `T` at `K`, together
  with its attachment vertex `v ∈ K`, from `Y` to `X`.

In Case B the paper chooses `K` as a leaf of the smallest subtree of the bridge tree containing
all cyclic components.  We obtain the same property without the bridge tree: among all pairs
`(K, B)` of a cyclic component `K` (`IsMaxTEC`) and a component `B` of `G[Y] - V(K)`
(`IsBranch`), take one with `|B|` maximum.  Then every component of `G[Y] - V(K)` other than `B`
is a pendant tree (`branch_acyclic`): a cyclic component `K'` inside another branch would give the
pair `(K', B'')` with `K ∪ B ⊆ B''`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Cut

open Finset FinGraph

variable {G : FinGraph}

/-- **Lemma 4.6, Case A**: a movable vertex in `Y`. -/
theorem rich_movable (H : Setting G) {s : ℕ} (hn : G.Vs.card = 2 * s) (h10 : 10 ≤ s)
    {X : Finset ℕ} (hX : Balanced G s X) (hE : s + 1 ≤ (G.edgesIn X).card)
    (hnl : ∀ z, ¬ IsLeafIn G X z) {y : ℕ} (hy : Movable G (G.Vs \ X) y) :
    ∃ X', Suitable G X' := by
  have hY := hX.compl hn
  have hEY : (G.edgesIn (G.Vs \ X)).card = (G.edgesIn X).card := hX.card_edgesIn_compl H hn
  have hXc := hX.2.1
  have hYc := hY.2.1
  obtain ⟨M, hMX, hM3, hM⟩ := lemma_4_5 H hX.1 hX.2.2.1 (by omega) (by omega) hnl
  have hyX : y ∉ X := (Finset.mem_sdiff.mp hy.1).2
  have hyV : y ∈ G.Vs := (Finset.mem_sdiff.mp hy.1).1
  have h1y : nb G y X = 1 := by
    have := nb_of_compl H hX.1 hy.1
    rw [hy.2.1] at this
    omega
  obtain ⟨x, hxM, hxy⟩ : ∃ x ∈ M, ¬ Adj G y x := by
    by_contra hall
    push Not at hall
    have hsub : M ⊆ nbrs G y X := fun x hx ↦ mem_nbrs.mpr ⟨hMX hx, hall x hx⟩
    have := Finset.card_le_card hsub
    rw [card_nbrs_eq_nb H.simple hyX] at this
    omega
  obtain ⟨⟨hxX, hx2, hxc⟩, hx1⟩ := hM x hxM
  have hxY : x ∉ G.Vs \ X := fun h ↦ (Finset.mem_sdiff.mp h).2 hxX
  -- the new part containing `y`
  have hAE := card_edgesIn_erase H hX.1 hxX
  rw [hx2] at hAE
  have hAcard : (X.erase x).card = s - 1 := by rw [Finset.card_erase_of_mem hxX, hXc]
  have hAcyc : G.HasCycle (X.erase x) :=
    hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  have h1yA : nb G y (X.erase x) = 1 := by
    have := nb_erase (G := G) hyX hxX
    rw [nb_singleton_eq_zero hxy] at this
    omega
  obtain ⟨hX'c, hX'cyc, hX'leaf⟩ := half_exchange H ((Finset.erase_subset x X).trans hX.1) hyV
    hxc hAcyc (fun h ↦ hyX (Finset.mem_of_mem_erase h)) h1yA
  -- the new part containing `x`
  have hBE := card_edgesIn_erase H hY.1 hy.1
  rw [hy.2.1] at hBE
  have hBcard : ((G.Vs \ X).erase y).card = s - 1 := by rw [Finset.card_erase_of_mem hy.1, hYc]
  have hBcyc : G.HasCycle ((G.Vs \ X).erase y) :=
    hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  have h1xB : nb G x ((G.Vs \ X).erase y) = 1 := by
    have := nb_erase (G := G) hxY hy.1
    rw [nb_singleton_eq_zero (fun h ↦ hxy h.symm)] at this
    omega
  obtain ⟨hY'c, hY'cyc, hY'leaf⟩ := half_exchange H ((Finset.erase_subset y _).trans hY.1)
    (hX.1 hxX) hy.2.2 hBcyc (fun h ↦ hxY (Finset.mem_of_mem_erase h)) h1xB
  refine ⟨insert y (X.erase x), exchange_subset hX.1 hyV, ?_, ?_, hX'c, hX'cyc, ⟨y, hX'leaf⟩,
    ?_, ?_, ?_⟩
  · rw [card_exchange hxX hyX]
    omega
  · rw [compl_exchange hxX hX.1 hy.1, Finset.card_insert_of_notMem
      (fun h ↦ hxY (Finset.mem_of_mem_erase h)), hBcard]
    omega
  · rw [compl_exchange hxX hX.1 hy.1]
    exact hY'c
  · rw [compl_exchange hxX hX.1 hy.1]
    exact hY'cyc
  · rw [compl_exchange hxX hX.1 hy.1]
    exact ⟨x, hY'leaf⟩

/-- In a maximum pair `(K, B)`, every branch at `K` disjoint from `B` is acyclic. -/
theorem branch_acyclic (H : Setting G) {Y K B : Finset ℕ} (hYV : Y ⊆ G.Vs)
    (hYc : InducedConnected G Y) (hK : IsMaxTEC G Y K) (hB : IsBranch G Y K B)
    (hmax : ∀ K' B', IsMaxTEC G Y K' → IsBranch G Y K' B' → B'.card ≤ B.card)
    {B' : Finset ℕ} (hB' : IsBranch G Y K B') (hd : Disjoint B' B) : ¬ G.HasCycle B' := by
  intro hcyc
  have hB'Y : B' ⊆ Y := hB'.1.trans Finset.sdiff_subset
  have hBY : B ⊆ Y := hB.1.trans Finset.sdiff_subset
  obtain ⟨K₀, hK₀B', hK₀⟩ := exists_tec_of_hasCycle H (hB'Y.trans hYV) hcyc
  obtain ⟨K', hK₀K', hK'⟩ := exists_maxTEC hK₀ (hK₀B'.trans hB'Y)
  obtain ⟨k₀, hk₀⟩ : K₀.Nonempty := Finset.card_pos.mp (by have := hK₀.1; omega)
  have hK'B' : K' ⊆ B' := by
    refine tec_subset_of hK'.2.1 hK'.1 ⟨k₀, Finset.mem_inter.mpr ⟨hK₀K' hk₀, hK₀B' hk₀⟩⟩ ?_
    rw [branch_between_eq hK.1 hB']
    exact maxTEC_between_le_one hK hB'.1 hB'.2.1
  -- `K ∪ B` is connected and avoids `K'`
  have hKne : K.Nonempty := Finset.card_pos.mp (by have := hK.2.1.1; omega)
  have hdKB : Disjoint K B := Finset.disjoint_of_subset_right hB.1 Finset.disjoint_sdiff
  have hBK : (G.between K B).Nonempty := by
    have hBne := hB.2.1.1
    have hBneY : B ≠ Y := by
      intro h
      obtain ⟨k, hk⟩ := hKne
      exact Finset.disjoint_left.mp hdKB hk (h ▸ hK.1 hk)
    have := ic_cross hYc hBY hBne hBneY
    rwa [branch_between_eq hK.1 hB, between_comm] at this
  have hKBc : InducedConnected G (K ∪ B) := ic_union hK.2.1.ic hB.2.1 (Or.inr hBK)
  have hKBsub : K ∪ B ⊆ Y \ K' := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.union_subset hK.1 hBY hx, fun hxK' ↦ ?_⟩
    have hxB' := hK'B' hxK'
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp (hB'.1 hxB')).2 h
    · exact Finset.disjoint_left.mp hd hxB' h
  obtain ⟨k, hk⟩ := hKne
  obtain ⟨B'', hB'', hkB''⟩ := exists_branch (G := G) (hKBsub (Finset.mem_union_left B hk))
  have hsub := subset_of_closed hKBsub hKBc hB''.2.2
    ⟨k, Finset.mem_inter.mpr ⟨Finset.mem_union_left B hk, hkB''⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdKB] at h1
  have h2 := hmax K' B'' hK' hB''
  have := Finset.card_pos.mpr ⟨k, hk⟩
  omega

/-- **Lemma 4.6, Case B**: no movable vertex in `Y`. -/
theorem rich_rigid (H : Setting G) {s : ℕ} (hn : G.Vs.card = 2 * s) (h10 : 10 ≤ s)
    {X : Finset ℕ} (hX : Balanced G s X) (hE : s + 1 ≤ (G.edgesIn X).card)
    (hrig : ∀ y, ¬ Movable G (G.Vs \ X) y) : ∃ X', Suitable G X' := by
  classical
  have hY := hX.compl hn
  have hEY : (G.edgesIn (G.Vs \ X)).card = (G.edgesIn X).card := hX.card_edgesIn_compl H hn
  have hXc := hX.2.1
  have hYc := hY.2.1
  set Y := G.Vs \ X with hYdef
  have hYV : Y ⊆ G.Vs := hY.1
  have hYic : InducedConnected G Y := hY.2.2.1
  have hdXY : Disjoint X Y := Finset.disjoint_sdiff
  -- every vertex of a cyclic component has three neighbours in `Y`
  have h3 : ∀ K ⊆ Y, TEC G K → ∀ v ∈ K, G.degIn (G.edgesIn Y) v = 3 := by
    intro K hKY hT v hv
    have a := hT.two_le_degIn H (hKY.trans hYV) hv
    have b := degIn_mono_set (G := G) hKY v
    have c := degIn_le_three H hYV (hKY hv)
    by_contra hne
    exact hrig v ⟨hKY hv, by omega, ic_erase_tec H hYV hYic hKY hT hv (by omega)⟩
  -- consequences for a maximal `2`-edge-connected `K ⊆ Y`
  have hKX : ∀ K, IsMaxTEC G Y K → ∀ v ∈ K, nb G v X = 0 := by
    intro K hK v hv
    have := nb_of_compl H hX.1 (hK.1 hv)
    rw [h3 K hK.1 hK.2.1 v hv] at this
    omega
  have hd4 : ∀ K, IsMaxTEC G Y K → 4 ≤ (G.between K (Y \ K)).card := by
    intro K hK
    have hKV := hK.1.trans hYV
    have hcut := H.cut K hKV hK.2.1.1 (by
      have : X ⊆ G.Vs \ K := fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨hX.1 hx, fun h ↦ Finset.disjoint_left.mp hdXY hx (hK.1 h)⟩
      have := Finset.card_le_card this
      omega)
    rw [bd_eq_between H.closed] at hcut
    have hsplit : G.Vs \ K = (Y \ K) ∪ X := by
      ext x
      have h1 := @hK.1 x
      have h2 := @hX.1 x
      simp only [hYdef, Finset.mem_sdiff, Finset.mem_union] at h1 h2 ⊢
      tauto
    have hdKX : Disjoint K X := Finset.disjoint_of_subset_left hK.1 hdXY.symm
    rw [hsplit, card_between_union_right Finset.disjoint_sdiff hdKX
      (Finset.disjoint_of_subset_left Finset.sdiff_subset hdXY.symm)] at hcut
    have h0 : (G.between K X).card = 0 := by
      rw [← sum_nb hdKX]
      exact Finset.sum_eq_zero (hKX K hK)
    omega
  have hle1 : ∀ K, IsMaxTEC G Y K → ∀ x ∈ Y \ K, nb G x K ≤ 1 := fun K hK x hx ↦
    maxTEC_between_le_one hK (Finset.singleton_subset_iff.mpr hx) (ic_singleton x)
  -- a cyclic component exists
  have hYcyc : G.HasCycle Y := hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  obtain ⟨K₀, hK₀Y, hK₀⟩ := exists_tec_of_hasCycle H hYV hYcyc
  obtain ⟨K₁, -, hK₁⟩ := exists_maxTEC hK₀ hK₀Y
  have hK₁ne : (Y \ K₁).Nonempty := by
    have := hd4 K₁ hK₁
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, between_empty_right, Finset.card_empty] at this
    omega
  obtain ⟨u₁, hu₁⟩ := hK₁ne
  obtain ⟨B₁, hB₁, -⟩ := exists_branch (G := G) hu₁
  -- the extremal pair `(K, B)`
  obtain ⟨⟨K, B⟩, hKB, hmax⟩ := Finset.exists_max_image
    ((Y.powerset ×ˢ Y.powerset).filter fun p ↦ IsMaxTEC G Y p.1 ∧ IsBranch G Y p.1 p.2)
    (fun p ↦ p.2.card)
    ⟨(K₁, B₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hK₁.1, Finset.mem_powerset.mpr (hB₁.1.trans Finset.sdiff_subset)⟩,
      hK₁, hB₁⟩⟩
  obtain ⟨-, hK, hB⟩ := Finset.mem_filter.mp hKB
  dsimp only at hK hB hmax
  have hmax' : ∀ K' B', IsMaxTEC G Y K' → IsBranch G Y K' B' → B'.card ≤ B.card :=
    fun K' B' h1 h2 ↦ hmax (K', B') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr h1.1, Finset.mem_powerset.mpr (h2.1.trans Finset.sdiff_subset)⟩,
      h1, h2⟩)
  have hacyc : ∀ B', IsBranch G Y K B' → Disjoint B' B → ¬ G.HasCycle B' :=
    fun B' hB' hd ↦ branch_acyclic H hYV hYic hK hB hmax' hB' hd
  have hdisj_gen : ∀ B' B'', IsBranch G Y K B' → IsBranch G Y K B'' → ∀ w ∈ B', w ∉ B'' →
      Disjoint B' B'' := by
    intro B' B'' hB' hB'' w hw hwB
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    exact hwB (branch_subset hB'' hB' (Finset.ne_empty_iff_nonempty.mp hne) hw)
  have hdisj_or : ∀ B', IsBranch G Y K B' → ∀ w ∈ B', w ∉ B → Disjoint B' B :=
    fun B' hB' ↦ hdisj_gen B' B hB' hB
  have hKV := hK.1.trans hYV
  have hBK1 : (G.between B K).card ≤ 1 := maxTEC_between_le_one hK hB.1 hB.2.1
  have hd := hd4 K hK
  -- a vertex `u` of `Y \ K` outside `B` with a neighbour in `K`
  have hdKB : Disjoint K B := Finset.disjoint_of_subset_right hB.1 Finset.disjoint_sdiff
  have hsplitB : Y \ K = B ∪ ((Y \ K) \ B) := (Finset.union_sdiff_of_subset hB.1).symm
  have hR3 : 3 ≤ (G.between ((Y \ K) \ B) K).card := by
    have := hd
    rw [hsplitB, card_between_union_right hdKB
      (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff)
      Finset.disjoint_sdiff, between_comm K B, between_comm K] at this
    omega
  obtain ⟨u, huR, hu⟩ : ∃ u ∈ (Y \ K) \ B, 0 < nb G u K := by
    by_contra hno
    push Not at hno
    have : ∑ u ∈ (Y \ K) \ B, nb G u K = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by have := hno u hu; omega
    rw [sum_nb (Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint)] at this
    omega
  have huYK := (Finset.mem_sdiff.mp huR).1
  obtain ⟨T, hT, huT⟩ := exists_branch (G := G) huYK
  have hTB : Disjoint T B := hdisj_or T hT u huT (Finset.mem_sdiff.mp huR).2
  have hTacyc := hacyc T hT hTB
  obtain ⟨v, hvK, huv⟩ := exists_adj_of_nb_pos hu
  have hTY : T ⊆ Y := hT.1.trans Finset.sdiff_subset
  have hTV := hTY.trans hYV
  have hdKT : Disjoint K T := Finset.disjoint_of_subset_right hT.1 Finset.disjoint_sdiff
  have hvT : v ∉ T := fun h ↦ Finset.disjoint_left.mp hdKT hvK h
  have hdXT : Disjoint X T := Finset.disjoint_of_subset_right hTY hdXY
  have hvX : v ∉ X := fun h ↦ Finset.disjoint_left.mp hdXY h (hK.1 hvK)
  have hTK1 : (G.between T K).card ≤ 1 := maxTEC_between_le_one hK hT.1 hT.2.1
  have hTeq : G.between T (Y \ T) = G.between T K := branch_between_eq hK.1 hT
  have hvT1 : nb G v T = 1 := by
    have a := nb_pos_of_adj huT huv.symm
    have b : nb G v T ≤ (G.between T K).card := by
      unfold nb
      rw [between_comm T K]
      exact card_between_mono (Finset.singleton_subset_iff.mpr hvK) (subset_refl _)
    omega
  have hTK : (G.between T K).card = 1 := by
    have : nb G v T ≤ (G.between T K).card := by
      unfold nb
      rw [between_comm T K]
      exact card_between_mono (Finset.singleton_subset_iff.mpr hvK) (subset_refl _)
    omega
  have hTE : (G.edgesIn T).card + 1 = T.card := by
    have a := card_le_card_edgesIn_add_one hT.2.1
    have b := card_edgesIn_lt hT.2.1.1 hTacyc
    omega
  have hv3 := h3 K hK.1 hK.2.1 v hvK
  have hvYK : nb G v (Y \ K) ≤ 1 := by
    have a := degIn_eq_add H hYV hK.1 hvK
    have b := hK.2.1.two_le_degIn H hKV hvK
    omega
  -- `Q`: the rest of `Y \ K` after removing `T`
  set Q := (Y \ K) \ T with hQ
  have hsplitT : Y \ K = T ∪ Q := (Finset.union_sdiff_of_subset hT.1).symm
  have hdTQ : Disjoint T Q := Finset.disjoint_sdiff
  have hdKQ : Disjoint K Q :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
  have hQK : (G.between Q K).card + 1 = (G.between K (Y \ K)).card := by
    rw [hsplitT, card_between_union_right hdKT hdKQ hdTQ, between_comm K T, between_comm K Q, hTK]
    omega
  have hQle : (G.between Q K).card ≤ Q.card := by
    rw [← sum_nb hdKQ.symm]
    exact sum_le_card fun x hx ↦ hle1 K hK x (Finset.mem_sdiff.mp hx).1
  have hBQ : B ⊆ Q := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨hB.1 hx, fun h ↦ Finset.disjoint_left.mp hTB h hx⟩
  obtain ⟨w, hwQ, hwB⟩ : ∃ w ∈ Q, w ∉ B := by
    by_contra hno
    push Not at hno
    have : Q ⊆ B := fun x hx ↦ hno x hx
    have := card_between_mono (G := G) this (subset_refl K)
    omega
  have hBltQ : B.card < Q.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBQ, fun h ↦ hwB (h ▸ hwQ)⟩)
  -- sizes of `Y \ T`
  have hYT : (Y \ T).card = K.card + Q.card := by
    have a := Finset.card_sdiff_add_card_eq_card hTY
    have b := Finset.card_sdiff_add_card_eq_card hT.1
    rw [← hQ] at b
    have c := Finset.card_sdiff_add_card_eq_card hK.1
    omega
  have hYT11 : 11 ≤ (Y \ T).card := by
    by_cases hBc : G.HasCycle B
    · have a := five_le_card_of_hasCycle H (hB.1.trans (Finset.sdiff_subset.trans hYV)) hBc
      have b := five_le_card_of_hasCycle H hKV (hK.2.1.hasCycle H hKV)
      omega
    · have hall : ∀ B', IsBranch G Y K B' → ¬ G.HasCycle B' := by
        intro B' hB'
        by_cases hm : (B' ∩ B).Nonempty
        · exact fun hc ↦ hBc (hc.mono (branch_subset hB hB' hm))
        · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hm
          exact hacyc B' hB' hm
      have hcyc := cyclomatic _ Y K rfl hK hall
      obtain ⟨z, hzK, hz3⟩ : ∃ z ∈ K, G.degIn (G.edgesIn K) z = 3 := by
        by_contra hno
        push Not at hno
        have hle : ∑ z ∈ K, G.degIn (G.edgesIn K) z ≤ ∑ _z ∈ K, 2 :=
          Finset.sum_le_sum fun z hz ↦ by
            have := degIn_le_three H hKV hz
            have := hno z hz
            omega
        rw [sum_degIn_edgesIn, Finset.sum_const, smul_eq_mul] at hle
        omega
      have h7 := seven_le_card H hKV hK.2.1 hzK hz3
      have hpar := sum_degIn_subset H hYV hK.1
      rw [Finset.sum_congr rfl (h3 K hK.1 hK.2.1), Finset.sum_const, smul_eq_mul] at hpar
      omega
  -- the new parts
  have hvYT : v ∈ Y \ T := Finset.mem_sdiff.mpr ⟨hK.1 hvK, hvT⟩
  have hYTV : Y \ T ⊆ G.Vs := Finset.sdiff_subset.trans hYV
  have hY'card : ((Y \ T).erase v).card = (Y \ T).card - 1 := Finset.card_erase_of_mem hvYT
  have hY'Y : ((Y \ T).erase v) ⊆ Y := (Finset.erase_subset _ _).trans Finset.sdiff_subset
  have hcompl : G.Vs \ insert v (X ∪ T) = ((Y \ T).erase v) := by
    ext x
    simp only [hYdef, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
      Finset.mem_erase]
    tauto
  have hX'V : insert v (X ∪ T) ⊆ G.Vs :=
    Finset.insert_subset (hYV (hK.1 hvK)) (Finset.union_subset hX.1 hTV)
  -- `Y' = (Y \ T).erase v` is connected and has a cycle
  have hYTc : InducedConnected G (Y \ T) :=
    ic_sdiff_pendant hYic hTY ⟨v, hvYT⟩ (by rw [hTeq]; exact hTK1)
  have hKYT : K ⊆ Y \ T := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨hK.1 hx, fun h ↦ Finset.disjoint_left.mp hdKT hx h⟩
  have hv2 : G.degIn (G.edgesIn (Y \ T)) v = 2 := by
    have := degIn_eq_add H hYV Finset.sdiff_subset hvYT
    rw [Finset.sdiff_sdiff_eq_self hTY, hvT1, hv3] at this
    omega
  have hY'c : InducedConnected G ((Y \ T).erase v) := ic_erase_tec H hYTV hYTc hKYT hK.2.1 hvK hv2
  have hEYT := card_edgesIn_union (Γ := G) (Finset.disjoint_sdiff : Disjoint T (Y \ T))
  rw [Finset.union_sdiff_of_subset hTY, hTeq, hTK] at hEYT
  have hEY' := card_edgesIn_erase H hYTV hvYT
  rw [hv2] at hEY'
  have hTc := Finset.card_sdiff_add_card_eq_card hTY
  have hY'cyc : G.HasCycle ((Y \ T).erase v) :=
    hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  -- a leaf of `Y'`, in the branch of `w`
  have hwYK : w ∈ Y \ K := (Finset.mem_sdiff.mp hwQ).1
  obtain ⟨B₂, hB₂, hwB₂⟩ := exists_branch (G := G) hwYK
  have hB₂B : Disjoint B₂ B := hdisj_or B₂ hB₂ w hwB₂ hwB
  have hB₂T : Disjoint B₂ T := hdisj_gen B₂ T hB₂ hT w hwB₂ (Finset.mem_sdiff.mp hwQ).2
  have hB₂Y : B₂ ⊆ Y := hB₂.1.trans Finset.sdiff_subset
  obtain ⟨z, hzB₂, hz1⟩ := pendant_leaf H hYV hB₂Y hYic (by omega) hB₂.2.1
    (hacyc B₂ hB₂ hB₂B) (by rw [branch_between_eq hK.1 hB₂]; exact maxTEC_between_le_one hK hB₂.1 hB₂.2.1)
  have hzK : z ∉ K := (Finset.mem_sdiff.mp (hB₂.1 hzB₂)).2
  have hzT : z ∉ T := fun h ↦ Finset.disjoint_left.mp hB₂T hzB₂ h
  have hzv : z ≠ v := fun h ↦ hzK (h ▸ hvK)
  have hzY' : z ∈ ((Y \ T).erase v) := Finset.mem_erase.mpr ⟨hzv, Finset.mem_sdiff.mpr ⟨hB₂Y hzB₂, hzT⟩⟩
  have hzT0 : nb G z T = 0 := by
    have hsub : T ⊆ (Y \ K) \ B₂ := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨hT.1 hx, fun h ↦ Finset.disjoint_left.mp hB₂T h hx⟩
    have := card_between_mono (G := G) (Finset.singleton_subset_iff.mpr hzB₂) hsub
    rw [hB₂.2.2, Finset.card_empty] at this
    unfold nb
    omega
  have hzv0 : nb G z {v} = 0 := by
    apply nb_singleton_eq_zero
    intro hzv'
    have a := nb_pos_of_adj hzB₂ hzv'.symm
    have b : nb G v T + nb G v B₂ ≤ nb G v (Y \ K) := by
      rw [← nb_union hvT (fun h ↦ (Finset.mem_sdiff.mp (hB₂.1 h)).2 hvK) hB₂T.symm]
      exact nb_mono (Finset.union_subset hT.1 hB₂.1)
    omega
  have hzleaf : IsLeafIn G ((Y \ T).erase v) z := by
    refine ⟨hzY', ?_⟩
    have a := degIn_eq_add H hYV hY'Y hzY'
    have b : nb G z (Y \ ((Y \ T).erase v)) ≤ nb G z (insert v T) := by
      apply nb_mono
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at hx ⊢
      tauto
    have c : nb G z (insert v T) = 0 := by
      rw [Finset.insert_eq, nb_union (fun h ↦ hzv (Finset.mem_singleton.mp h)) hzT
        (Finset.disjoint_singleton_left.mpr hvT), hzv0, hzT0]
    omega
  -- `X'` is connected, has a cycle and the leaf `v`
  obtain ⟨z', hz'T, hz'1⟩ := pendant_leaf H hYV hTY hYic (by omega) hT.2.1 hTacyc
    (by rw [hTeq]; exact hTK1)
  have hz'X : nb G z' X = 2 := by
    have := nb_of_compl H hX.1 (hTY hz'T)
    rw [hz'1] at this
    omega
  have hXT : (G.between X T).Nonempty := by
    rw [between_comm]
    have : 0 < (G.between T X).card := lt_of_lt_of_le (by unfold nb at hz'X; omega)
      (card_between_mono (G := G) (Finset.singleton_subset_iff.mpr hz'T) (subset_refl X))
    exact Finset.card_pos.mp this
  have hXTc : InducedConnected G (X ∪ T) := ic_union hX.2.2.1 hT.2.1 (Or.inr hXT)
  have hvXT : v ∉ X ∪ T := fun h ↦ (Finset.mem_union.mp h).elim hvX hvT
  have hvXT1 : nb G v (X ∪ T) = 1 := by
    rw [nb_union hvX hvT hdXT, hKX K hK v hvK, hvT1]
  have hX'c : InducedConnected G (insert v (X ∪ T)) := ic_insert hXTc (by omega)
  have hXcyc : G.HasCycle X := hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  have hX'leaf : IsLeafIn G (insert v (X ∪ T)) v := by
    refine ⟨Finset.mem_insert_self v _, ?_⟩
    rw [degIn_eq_nb H hX'V (Finset.mem_insert_self v _), Finset.erase_insert hvXT, hvXT1]
  have hX'card : 10 ≤ (insert v (X ∪ T)).card := by
    have := Finset.card_le_card ((Finset.subset_union_left (s₂ := T)).trans
      (Finset.subset_insert v (X ∪ T)))
    omega
  refine ⟨insert v (X ∪ T), hX'V, hX'card, ?_, hX'c,
    hXcyc.mono ((Finset.subset_union_left).trans (Finset.subset_insert v _)), ⟨v, hX'leaf⟩, ?_,
    ?_, ?_⟩
  · rw [hcompl]
    omega
  · rw [hcompl]
    exact hY'c
  · rw [hcompl]
    exact hY'cyc
  · rw [hcompl]
    exact ⟨z, hzleaf⟩

/-- **Lemma 4.6.** A balanced partition of size at least `s + 1` gives a suitable partition. -/
theorem lemma_4_6 (H : Setting G) {s : ℕ} (hn : G.Vs.card = 2 * s) (h10 : 10 ≤ s)
    {X : Finset ℕ} (hX : Balanced G s X) (hE : s + 1 ≤ (G.edgesIn X).card) :
    ∃ X', Suitable G X' := by
  have hY := hX.compl hn
  have hEY : (G.edgesIn (G.Vs \ X)).card = (G.edgesIn X).card := hX.card_edgesIn_compl H hn
  have hXc := hX.2.1
  have hYc := hY.2.1
  -- the core case: the first part has no leaf
  have core : ∀ X, Balanced G s X → s + 1 ≤ (G.edgesIn X).card → (∀ z, ¬ IsLeafIn G X z) →
      ∃ X', Suitable G X' := by
    intro X hX hE hnl
    by_cases hm : ∃ y, Movable G (G.Vs \ X) y
    · obtain ⟨y, hy⟩ := hm
      exact rich_movable H hn h10 hX hE hnl hy
    · push Not at hm
      exact rich_rigid H hn h10 hX hE hm
  by_cases hlX : ∃ z, IsLeafIn G X z
  · by_cases hlY : ∃ z, IsLeafIn G (G.Vs \ X) z
    · exact ⟨X, hX.1, by omega, by omega, hX.2.2.1,
        hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega), hlX, hY.2.2.1,
        hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega), hlY⟩
    · push Not at hlY
      exact core _ hY (by omega) hlY
  · push Not at hlX
    exact core X hX hE hlX

end Cut
end PrimitiveSnark
end GraphPuzzles
