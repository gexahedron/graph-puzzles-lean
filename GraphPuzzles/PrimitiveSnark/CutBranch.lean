module

public import GraphPuzzles.PrimitiveSnark.CutPartition

@[expose] public section

/-!
# Section 4 of *Graph Puzzles IV.5*: cyclic components and pendant trees

Tools for the second half of the proof of Lemma 4.6, where `G[Y]` is cut into its components
without bridges.  We avoid building the bridge tree: a *cyclic component* is modelled by a
maximal `2`-edge-connected subset `K` of `Y` (`IsMaxTEC`), and the components of `G[Y] - V(K)`
by *branches* (`IsBranch`): connected subsets of `Y \ K` joined to no other vertex of `Y \ K`.

* `maxTEC_between_le_one`: a connected subset of `Y \ K` is joined to `K` by at most one edge
  (every edge leaving a cyclic component is a bridge);
* `exists_branch`, `subset_of_closed`: every vertex of `Y \ K` lies in a branch, and branches
  that meet coincide;
* `tec_subset_of`: a `2`-edge-connected set meeting a set left by at most one edge lies in it;
* `cyclomatic`: if all branches at `K` are acyclic, then `|E(G[Y])| - |Y| ≤ |E(G[K])| - |K|`;
* `pendant_leaf`: an acyclic connected set left by at most one edge contains a leaf of `G[Y]`
  (a pendant tree contains a leaf of `G[Y]`);
* `seven_le_card`: a `2`-edge-connected set with a vertex of degree three in it has at least
  seven vertices when the girth is at least five.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Cut

open Finset FinGraph

variable {G : FinGraph}

/-- `K` is a maximal `2`-edge-connected subset of `Y`. -/
def IsMaxTEC (G : FinGraph) (Y K : Finset ℕ) : Prop :=
  K ⊆ Y ∧ TEC G K ∧ ∀ K', K ⊆ K' → K' ⊆ Y → TEC G K' → K' = K

/-- A branch at `K` in `Y`: a connected subset of `Y \ K` with no edge to the rest of
`Y \ K`. -/
def IsBranch (G : FinGraph) (Y K B : Finset ℕ) : Prop :=
  B ⊆ Y \ K ∧ InducedConnected G B ∧ G.between B ((Y \ K) \ B) = ∅

theorem exists_maxTEC {Y K₀ : Finset ℕ} (hK₀ : TEC G K₀) (h : K₀ ⊆ Y) :
    ∃ K, K₀ ⊆ K ∧ IsMaxTEC G Y K := by
  classical
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image (Y.powerset.filter fun K ↦ K₀ ⊆ K ∧ TEC G K)
    Finset.card ⟨K₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, subset_refl _, hK₀⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hK
  refine ⟨K, hK.2.1, hK.1, hK.2.2, fun K' hKK' hK'Y hT ↦ ?_⟩
  have := hmax K' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK'Y, hK.2.1.trans hKK', hT⟩)
  exact (Finset.eq_of_subset_of_card_le hKK' this).symm

/-- **Edges leaving a cyclic component are bridges.**  A connected subset of `Y \ K` is joined
to a maximal `2`-edge-connected `K ⊆ Y` by at most one edge. -/
theorem maxTEC_between_le_one {Y K : Finset ℕ} (hK : IsMaxTEC G Y K) {P : Finset ℕ}
    (hP : P ⊆ Y \ K) (hc : InducedConnected G P) : (G.between P K).card ≤ 1 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨P₀, hP₀, hmin⟩ := Finset.exists_min_image
    ((Y \ K).powerset.filter fun P ↦ InducedConnected G P ∧ 2 ≤ (G.between P K).card)
    Finset.card ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hc, hlt⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hP₀
  obtain ⟨hP₀s, hP₀c, hP₀2⟩ := hP₀
  have hdisj : Disjoint P₀ K := Finset.disjoint_of_subset_left hP₀s Finset.sdiff_disjoint
  have claimA : ∀ W ⊆ P₀, W.Nonempty → 2 ≤ (G.between W ((K ∪ P₀) \ W)).card := by
    intro W hW hWne
    have hdWK : Disjoint W K := Finset.disjoint_of_subset_left hW hdisj
    have hsplit : (K ∪ P₀) \ W = K ∪ (P₀ \ W) := by
      ext x
      have := @hW x
      have : x ∈ W → x ∉ K := fun h ↦ Finset.disjoint_left.mp hdWK h
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hdKP : Disjoint K (P₀ \ W) :=
      Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj.symm
    rw [hsplit, card_between_union_right hdWK Finset.disjoint_sdiff hdKP]
    by_cases hWP : W = P₀
    · subst hWP
      rw [Finset.sdiff_self, between_empty_right, Finset.card_empty]
      omega
    · have h1 := Finset.card_pos.mpr (ic_cross hP₀c hW hWne hWP)
      by_contra hlt2
      push Not at hlt2
      have hWK0 : (G.between W K).card = 0 := by omega
      have hle1 : (G.between W (P₀ \ W)).card ≤ 1 := by omega
      have hne' : (P₀ \ W).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.sdiff_eq_empty_iff_subset]
        exact fun h ↦ hWP (Finset.Subset.antisymm hW h)
      have hic := ic_sdiff_pendant hP₀c hW hne' hle1
      have hcard : (G.between (P₀ \ W) K).card = (G.between P₀ K).card := by
        have := card_between_split (G := G) (W := W) (W' := P₀ \ W) (T := K)
          Finset.disjoint_sdiff hdWK (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj)
        rw [Finset.union_sdiff_of_subset hW] at this
        omega
      have := hmin (P₀ \ W) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hP₀s), hic, by omega⟩)
      have : (P₀ \ W).card < P₀.card := Finset.card_lt_card (Finset.sdiff_ssubset hW hWne)
      omega
  have hT : TEC G (K ∪ P₀) := by
    refine ⟨hK.2.1.1.trans (Finset.card_le_card Finset.subset_union_left),
      fun W hW hWne hWU ↦ ?_⟩
    by_cases h1 : (W ∩ K).Nonempty ∧ ¬ K ⊆ W
    · have := hK.2.1.2 (W ∩ K) Finset.inter_subset_right h1.1
        (fun h ↦ h1.2 (Finset.inter_eq_right.mp h))
      refine this.trans (card_between_mono Finset.inter_subset_left ?_)
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hx ⊢
      tauto
    rw [not_and_or, not_not, Finset.not_nonempty_iff_eq_empty] at h1
    rcases h1 with h1 | h1
    · have hWP : W ⊆ P₀ := by
        intro x hx
        rcases Finset.mem_union.mp (hW hx) with h | h
        · exfalso
          have : x ∈ W ∩ K := Finset.mem_inter.mpr ⟨hx, h⟩
          rw [h1] at this
          exact Finset.notMem_empty x this
        · exact h
      exact claimA W hWP hWne
    · have hW'P : (K ∪ P₀) \ W ⊆ P₀ := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_union] at hx
        rcases hx.1 with h | h
        · exact absurd (h1 h) hx.2
        · exact h
      have hW'ne : ((K ∪ P₀) \ W).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.sdiff_eq_empty_iff_subset]
        exact fun h ↦ hWU (Finset.Subset.antisymm hW h)
      have := claimA _ hW'P hW'ne
      rwa [Finset.sdiff_sdiff_eq_self hW, between_comm] at this
  have heq := hK.2.2 (K ∪ P₀) Finset.subset_union_left
    (Finset.union_subset hK.1 (hP₀s.trans Finset.sdiff_subset)) hT
  obtain ⟨x, hx⟩ := hP₀c.1
  have : x ∈ K := heq ▸ Finset.mem_union_right K hx
  exact Finset.disjoint_left.mp hdisj hx this

/-- Every vertex of `Y \ K` lies in a branch. -/
theorem exists_branch {Y K : Finset ℕ} {u : ℕ} (hu : u ∈ Y \ K) :
    ∃ B, IsBranch G Y K B ∧ u ∈ B := by
  classical
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image
    ((Y \ K).powerset.filter fun B ↦ u ∈ B ∧ InducedConnected G B) Finset.card
    ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu),
      Finset.mem_singleton_self u, ic_singleton u⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, ⟨hB.1, hB.2.2, ?_⟩, hB.2.1⟩
  have h0 : ∀ w ∈ (Y \ K) \ B, nb G w B = 0 := by
    intro w hw
    by_contra hne
    have hw' := Finset.mem_sdiff.mp hw
    have := hmax (insert w B) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hw'.1 hB.1), Finset.mem_insert_of_mem hB.2.1,
      ic_insert hB.2.2 (Nat.pos_of_ne_zero hne)⟩)
    rw [Finset.card_insert_of_notMem hw'.2] at this
    omega
  rw [between_comm, ← Finset.card_eq_zero, ← sum_nb Finset.sdiff_disjoint]
  exact Finset.sum_eq_zero h0

/-- A connected subset of `Z` meeting a subset `B` of `Z` with no edge to `Z \ B` lies in `B`. -/
theorem subset_of_closed {C B Z : Finset ℕ} (hC : C ⊆ Z) (hc : InducedConnected G C)
    (hBe : G.between B (Z \ B) = ∅) (hCB : (C ∩ B).Nonempty) : C ⊆ B := by
  by_contra hn
  have hne : C ∩ B ≠ C := fun h ↦ hn (h ▸ Finset.inter_subset_right)
  obtain ⟨e, he⟩ := ic_cross hc Finset.inter_subset_left hCB hne
  have : e ∈ G.between B (Z \ B) := by
    refine between_mono Finset.inter_subset_right ?_ he
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter] at hx
    exact Finset.mem_sdiff.mpr ⟨hC hx.1, fun h ↦ hx.2 ⟨hx.1, h⟩⟩
  rw [hBe] at this
  exact Finset.notMem_empty e this

/-- The edges leaving a branch go to `K`. -/
theorem branch_between_eq {Y K B : Finset ℕ} (hK : K ⊆ Y) (hB : IsBranch G Y K B) :
    G.between B (Y \ B) = G.between B K :=
  between_sdiff_eq hK hB.1 hB.2.2

/-- Branches that meet are contained in each other. -/
theorem branch_subset {Y K B B' : Finset ℕ} (hB : IsBranch G Y K B) (hB' : IsBranch G Y K B')
    (h : (B' ∩ B).Nonempty) : B' ⊆ B :=
  subset_of_closed hB'.1 hB'.2.1 hB.2.2 h

/-- A `2`-edge-connected set meeting a set left by at most one edge lies in it. -/
theorem tec_subset_of {Y K B : Finset ℕ} (hT : TEC G K) (hKY : K ⊆ Y)
    (hne : (K ∩ B).Nonempty) (h1 : (G.between B (Y \ B)).card ≤ 1) : K ⊆ B := by
  by_contra hn
  have := hT.2 (K ∩ B) Finset.inter_subset_left hne (fun h ↦ hn (h ▸ Finset.inter_subset_right))
  have hsub : G.between (K ∩ B) (K \ (K ∩ B)) ⊆ G.between B (Y \ B) := by
    refine between_mono Finset.inter_subset_right ?_
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter] at hx
    exact Finset.mem_sdiff.mpr ⟨hKY hx.1, fun h ↦ hx.2 ⟨hx.1, h⟩⟩
  have := Finset.card_le_card hsub
  omega

/-- **Cyclomatic count.**  If every branch at a maximal `2`-edge-connected `K ⊆ Y` is acyclic,
then `G[Y]` has at most `|E(G[K])| - |K| + |Y|` edges. -/
theorem cyclomatic : ∀ (n : ℕ) (Y K : Finset ℕ), (Y \ K).card = n → IsMaxTEC G Y K →
    (∀ B, IsBranch G Y K B → ¬ G.HasCycle B) →
    (G.edgesIn Y).card + K.card ≤ (G.edgesIn K).card + Y.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y K hn hK hacyc
  by_cases hYK : Y \ K = ∅
  · have : Y = K := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hYK) hK.1
    subst this
    omega
  obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hYK
  obtain ⟨B, hB, huB⟩ := exists_branch (G := G) hu
  have hBK1 : (G.between B K).card ≤ 1 := maxTEC_between_le_one hK hB.1 hB.2.1
  have hBeq : G.between B (Y \ B) = G.between B K := branch_between_eq hK.1 hB
  have hBY : B ⊆ Y := hB.1.trans Finset.sdiff_subset
  have hKY' : K ⊆ Y \ B := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨hK.1 hx, fun h ↦ (Finset.mem_sdiff.mp (hB.1 h)).2 hx⟩
  have hK' : IsMaxTEC G (Y \ B) K :=
    ⟨hKY', hK.2.1, fun K' h1 h2 h3 ↦ hK.2.2 K' h1 (h2.trans Finset.sdiff_subset) h3⟩
  have hacyc' : ∀ B', IsBranch G (Y \ B) K B' → ¬ G.HasCycle B' := by
    intro B' hB'
    have hB'sub : B' ⊆ (Y \ K) \ B := by
      intro x hx
      have := Finset.mem_sdiff.mp (hB'.1 hx)
      have h2 := Finset.mem_sdiff.mp this.1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h2.1, this.2⟩, h2.2⟩
    apply hacyc B'
    refine ⟨hB'sub.trans Finset.sdiff_subset, hB'.2.1, ?_⟩
    have hsplit : (Y \ K) \ B' = (((Y \ B) \ K) \ B') ∪ B := by
      ext x
      have := @hB.1 x
      have := @hB'sub x
      simp only [Finset.mem_sdiff, Finset.mem_union] at *
      tauto
    have d1 : Disjoint B' (((Y \ B) \ K) \ B') := Finset.disjoint_sdiff
    have d2 : Disjoint B' B := by
      rw [Finset.disjoint_left]
      intro x hx hxB
      exact (Finset.mem_sdiff.mp (hB'sub hx)).2 hxB
    have d3 : Disjoint (((Y \ B) \ K) \ B') B := by
      rw [Finset.disjoint_left]
      intro x hx hxB
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).2 hxB
    rw [hsplit, between_union_right_eq d1 d2 d3, hB'.2.2, Finset.empty_union, between_comm,
      ← Finset.subset_empty, ← hB.2.2]
    exact between_mono (subset_refl _) hB'sub
  have hlt : ((Y \ B) \ K).card < n := by
    have he : (Y \ B) \ K = (Y \ K) \ B := by
      ext x
      simp only [Finset.mem_sdiff]
      tauto
    rw [he, ← hn]
    exact Finset.card_lt_card (Finset.sdiff_ssubset hB.1 hB.2.1.1)
  have ih' := ih _ hlt (Y \ B) K rfl hK' hacyc'
  have hE := card_edgesIn_union (Γ := G) (Finset.disjoint_sdiff : Disjoint B (Y \ B))
  rw [Finset.union_sdiff_of_subset hBY, hBeq] at hE
  have hEB : (G.edgesIn B).card < B.card := card_edgesIn_lt hB.2.1.1 (hacyc B hB)
  have hYc := Finset.card_sdiff_add_card_eq_card hBY
  omega

/-- **A pendant tree contains a leaf of `G[Y]`.**  An acyclic connected `B ⊆ Y` joined to
`Y \ B` by at most one edge contains a vertex of degree one in `G[Y]`. -/
theorem pendant_leaf (H : Setting G) {Y B : Finset ℕ} (hY : Y ⊆ G.Vs) (hB : B ⊆ Y)
    (hYc : InducedConnected G Y) (hY2 : 2 ≤ Y.card) (hBc : InducedConnected G B)
    (hBa : ¬ G.HasCycle B) (h1 : (G.between B (Y \ B)).card ≤ 1) :
    ∃ z ∈ B, G.degIn (G.edgesIn Y) z = 1 := by
  have hBV := hB.trans hY
  by_cases hB1 : B.card = 1
  · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hB1
    have hz : z ∈ Y := hB (Finset.mem_singleton_self z)
    refine ⟨z, Finset.mem_singleton_self z, ?_⟩
    have a := degIn_eq_add H hY hB (Finset.mem_singleton_self z)
    have b := one_le_degIn H hY hYc hY2 hz
    rw [degIn_eq_nb H hBV (Finset.mem_singleton_self z), Finset.erase_singleton, nb_empty] at a
    unfold nb at a
    omega
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_pos.mpr hBc.1
    omega
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_leaves H hBV hBc hB2
    (by have := card_edgesIn_lt hBc.1 hBa; omega)
  have hsum : nb G a (Y \ B) + nb G b (Y \ B) ≤ (G.between B (Y \ B)).card := by
    rw [← sum_nb Finset.disjoint_sdiff, ← Finset.sum_pair (f := fun v ↦ nb G v (Y \ B)) hab]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha.1
    · exact hb.1
  have ea := degIn_eq_add H hY hB ha.1
  have eb := degIn_eq_add H hY hB hb.1
  rw [ha.2] at ea
  rw [hb.2] at eb
  by_cases h0 : nb G a (Y \ B) = 0
  · exact ⟨a, ha.1, by omega⟩
  · exact ⟨b, hb.1, by omega⟩

/-- **At least seven vertices.**  A `2`-edge-connected set `K` (girth at least five) containing a
vertex `w` with three neighbours in `K` has at least seven vertices: the three neighbours of `w`
and a further neighbour of each of them are distinct. -/
theorem seven_le_card (H : Setting G) {K : Finset ℕ} (hK : K ⊆ G.Vs) (hT : TEC G K) {w : ℕ}
    (hw : w ∈ K) (h3 : G.degIn (G.edgesIn K) w = 3) : 7 ≤ K.card := by
  have hn3 : nb G w (K.erase w) = 3 := by rw [← degIn_eq_nb H hK hw, h3]
  have hc := card_nbrs_eq_nb H.simple (Finset.notMem_erase w K)
  rw [hn3, Finset.card_eq_three] at hc
  obtain ⟨n₁, n₂, n₃, h12, h13, h23, hN⟩ := hc
  have hmem : ∀ n, n ∈ ({n₁, n₂, n₃} : Finset ℕ) → n ∈ K.erase w ∧ Adj G w n :=
    fun n hn ↦ mem_nbrs.mp (hN ▸ hn)
  obtain ⟨hn₁, a₁⟩ := hmem n₁ (by simp)
  obtain ⟨hn₂, a₂⟩ := hmem n₂ (by simp)
  obtain ⟨hn₃, a₃⟩ := hmem n₃ (by simp)
  have second : ∀ n ∈ K, ∃ m ∈ K, m ≠ w ∧ m ≠ n ∧ Adj G n m := by
    intro n hn
    have h2 := hT.two_le_degIn H hK hn
    rw [degIn_eq_nb H hK hn, ← card_nbrs_eq_nb H.simple (Finset.notMem_erase n K)] at h2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega :
      1 < (nbrs G n (K.erase n)).card)
    obtain ⟨ha1, ha2⟩ := mem_nbrs.mp ha
    obtain ⟨hb1, hb2⟩ := mem_nbrs.mp hb
    by_cases haw : a = w
    · exact ⟨b, Finset.mem_of_mem_erase hb1, fun h ↦ hab (haw.trans h.symm),
        Finset.ne_of_mem_erase hb1, hb2⟩
    · exact ⟨a, Finset.mem_of_mem_erase ha1, haw, Finset.ne_of_mem_erase ha1, ha2⟩
  obtain ⟨m₁, hm₁, hm₁w, hm₁n, b₁⟩ := second n₁ (Finset.mem_of_mem_erase hn₁)
  obtain ⟨m₂, hm₂, hm₂w, hm₂n, b₂⟩ := second n₂ (Finset.mem_of_mem_erase hn₂)
  obtain ⟨m₃, hm₃, hm₃w, hm₃n, b₃⟩ := second n₃ (Finset.mem_of_mem_erase hn₃)
  have hwn₁ : w ≠ n₁ := (Finset.ne_of_mem_erase hn₁).symm
  have hwn₂ : w ≠ n₂ := (Finset.ne_of_mem_erase hn₂).symm
  have hwn₃ : w ≠ n₃ := (Finset.ne_of_mem_erase hn₃).symm
  -- no triangle through `w`
  have tri : ∀ {p q : ℕ}, w ≠ p → w ≠ q → p ≠ q → Adj G w p → Adj G w q → ¬ Adj G p q :=
    fun hp hq hpq ap aq apq ↦ no_triangle_adj H hp hpq hq ap apq aq.symm
  -- no quadrilateral through `w`
  have quad : ∀ {p q m : ℕ}, w ≠ p → w ≠ q → p ≠ q → m ≠ w → m ≠ p → m ≠ q → Adj G w p →
      Adj G w q → Adj G p m → ¬ Adj G q m :=
    fun hp hq hpq hmw hmp hmq ap aq apm aqm ↦
      no_quad_adj H hp hmp.symm hmq hq hmw.symm hpq ap apm aqm.symm aq.symm
  have d12 : n₁ ≠ m₂ := fun h ↦ tri hwn₂ hwn₁ h12.symm a₂ a₁ (h ▸ b₂)
  have d13 : n₁ ≠ m₃ := fun h ↦ tri hwn₃ hwn₁ h13.symm a₃ a₁ (h ▸ b₃)
  have d21 : n₂ ≠ m₁ := fun h ↦ tri hwn₁ hwn₂ h12 a₁ a₂ (h ▸ b₁)
  have d23 : n₂ ≠ m₃ := fun h ↦ tri hwn₃ hwn₂ h23.symm a₃ a₂ (h ▸ b₃)
  have d31 : n₃ ≠ m₁ := fun h ↦ tri hwn₁ hwn₃ h13 a₁ a₃ (h ▸ b₁)
  have d32 : n₃ ≠ m₂ := fun h ↦ tri hwn₂ hwn₃ h23 a₂ a₃ (h ▸ b₂)
  have e12 : m₁ ≠ m₂ := fun h ↦ quad hwn₁ hwn₂ h12 hm₁w hm₁n (h ▸ d21.symm) a₁ a₂ b₁ (h ▸ b₂)
  have e13 : m₁ ≠ m₃ := fun h ↦ quad hwn₁ hwn₃ h13 hm₁w hm₁n (h ▸ d31.symm) a₁ a₃ b₁ (h ▸ b₃)
  have e23 : m₂ ≠ m₃ := fun h ↦ quad hwn₂ hwn₃ h23 hm₂w hm₂n (h ▸ d32.symm) a₂ a₃ b₂ (h ▸ b₃)
  have hsub : ({w, n₁, n₂, n₃, m₁, m₂, m₃} : Finset ℕ) ⊆ K := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw
    · exact Finset.mem_of_mem_erase hn₁
    · exact Finset.mem_of_mem_erase hn₂
    · exact Finset.mem_of_mem_erase hn₃
    · exact hm₁
    · exact hm₂
    · exact hm₃
  have hcard : ({w, n₁, n₂, n₃, m₁, m₂, m₃} : Finset ℕ).card = 7 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair e23]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨e12, e13⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d31, d32, hm₃n.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h23, d21, hm₂n.symm, d23⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h13, hm₁n.symm, d12, d13⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hwn₁, hwn₂, hwn₃, hm₁w.symm, hm₂w.symm, hm₃w.symm⟩
  have := Finset.card_le_card hsub
  omega

end Cut
end PrimitiveSnark
end GraphPuzzles
