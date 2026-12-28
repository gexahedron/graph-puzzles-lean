module

public import GraphPuzzles.FiveFlowOddness.CornerBBasic

@[expose] public section

/-!
# Two disjoint corners do not exist

* `corner_small`: a corner has at most three vertices and fewer inside edges than vertices;
* `triple_corner`: a corner with a missed vertex of a circuit is the triple of this vertex, and at
  least two edges of `N` leave it;
* `two_triples`, `isolated_corner`: the two cases of `cornerFinalStatement`.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace CornerB

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F N : Finset E}

/-- A corner has at most three vertices and fewer inside edges than vertices. -/
theorem corner_small (hcubic : ∀ w, G.degree w = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hno : NoCyclicCutBelow G 6) (hF : G.IsEvenEdgeSet F) (hN : IsFrame G F N)
    (hiso : (isolated G F).card ≤ 1) (h4 : (terminals G N).card = 4) {Q : Finset V}
    (hQ : IsCorner G F N Q) : Q.card ≤ 3 ∧ insideCard G Finset.univ Q < Q.card := by
  have hcompl : crossCard G (F \ N) Qᶜ = 0 := by
    rw [crossCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hc
    refine not_crosses hQ.closed he ?_
    unfold Crosses at hc ⊢
    simp only [Finset.mem_compl] at hc
    tauto
  have hneQ : Q.Nonempty := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hQ.one]; omega : 0 < (terminals G N ∩ Q).card)
    exact ⟨w, (Finset.mem_inter.mp hw).2⟩
  -- two missed vertices of circuits outside `Q`
  have h2 : 1 < ((terminals G N \ Q) \ isolated G F).card := by
    have a1 := Finset.card_sdiff_add_card_inter (terminals G N) Q
    have a2 := Finset.le_card_sdiff (isolated G F) (terminals G N \ Q)
    have a3 := hQ.one
    omega
  obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.mp h2
  have hd : ∀ {z}, z ∈ (terminals G N \ Q) \ isolated G F →
      z ∈ terminals G N ∧ z ∈ Qᶜ ∧ G.degreeIn F z = 2 := by
    intro z hz
    simp only [Finset.mem_sdiff] at hz
    refine ⟨hz.1.1, Finset.mem_compl.mpr hz.1.2, (even_cases hcubic hF z).resolve_left ?_⟩
    intro h0
    exact hz.2 (by simp [isolated, h0])
  obtain ⟨t1, t2, t3⟩ := hd hw
  obtain ⟨t1', t2', t3'⟩ := hd hw'
  obtain ⟨a, b, e, f, ht⟩ := exists_triple hcubic hl hF hN t1 t3
  obtain ⟨a', b', e', f', ht'⟩ := exists_triple hcubic hl hF hN t1' t3'
  have h6 : 6 ≤ Qᶜ.card := by
    have := Finset.card_le_card
      (Finset.union_subset (ht.subset hcompl t2) (ht'.subset hcompl t2'))
    rw [Finset.card_union_of_disjoint (ht.disjoint hN ht' t1 t1' hne), ht.card, ht'.card] at this
    exact this
  have hsmall := hQ.small
  have hcyc : HasCycle G Qᶜ := by
    by_contra hn
    have := Forest.forestStatement V E G hcubic Qᶜ ⟨w, t2⟩ hn
    rw [Shore.cutCard_compl] at this
    omega
  have hncyc : ¬ HasCycle G Q := fun h ↦ by
    have := hno Q ⟨h, hcyc⟩
    omega
  have h5 := Forest.forestStatement V E G hcubic Q hneQ hncyc
  refine ⟨by omega, ?_⟩
  by_contra h
  exact hncyc (Forest.pigeonStatement V E G Finset.univ Q hneQ (by omega))

omit [DecidableEq V] [DecidableEq E] in
theorem Joins.inside {Q : Finset V} {e : E} {a b : V} (h : Joins G e a b) (ha : a ∈ Q)
    (hb : b ∈ Q) : Inside G Q e := by
  unfold Inside
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> exact ⟨‹_›, ‹_›⟩

/-- A corner with a missed vertex of a circuit: the triple of this vertex, with two edges of `N`
in the cut. -/
theorem triple_corner (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hN : IsFrame G F N) {Q : Finset V}
    (hQ : IsCorner G F N Q) (h3 : Q.card ≤ 3) (hin : insideCard G Finset.univ Q < Q.card)
    {w a b : V} {e f : E} (ht : IsTriple G F N w a b e f) (hw : w ∈ Q) :
    Q = {a, w, b} ∧ 2 ≤ crossCard G N Q := by
  have hsub := ht.subset hQ.closed hw
  have hQe : Q = {a, w, b} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [ht.card]; exact h3)).symm
  refine ⟨hQe, ?_⟩
  have haQ : a ∈ Q := hsub (by simp)
  have hbQ : b ∈ Q := hsub (by simp)
  have hie : Inside G Q e := ht.je.inside hw haQ
  have hif : Inside G Q f := ht.jf.inside hw hbQ
  -- the inside edges are `e` and `f`
  have honly : ∀ g ∈ N, ¬ Inside G Q g := by
    intro g hg hi
    have hge : g ≠ e := fun h ↦ (Finset.mem_sdiff.mp ht.he).2 (h ▸ hg)
    have hgf : g ≠ f := fun h ↦ (Finset.mem_sdiff.mp ht.hf).2 (h ▸ hg)
    have h1 : ({g, e, f} : Finset E) ⊆ Finset.univ.filter (Inside G Q) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simpa
    have h2 := Finset.card_le_card h1
    rw [Finset.card_eq_three.mpr ⟨g, e, f, hge, hgf, ht.hef, rfl⟩] at h2
    unfold insideCard at hin
    omega
  have hedge : ∀ {c}, c ∉ terminals G N → ∃ g ∈ N, At G c g := by
    intro c hc
    refine exists_edge hl ?_
    have h1 := hN.matching c
    have h2 : G.degreeIn N c ≠ 0 := fun h ↦ hc (by simp [terminals, h])
    omega
  have hcross : ∀ {c g}, c ∈ Q → g ∈ N → At G c g → Crosses G Q g := by
    intro c g hc hg hat
    have := honly g hg
    unfold Inside at this
    unfold Crosses
    rcases hat with rfl | rfl <;> tauto
  obtain ⟨g, hg, hga⟩ := hedge ht.ha
  obtain ⟨g', hg', hgb⟩ := hedge ht.hb
  have hne : g ≠ g' := by
    rintro rfl
    refine honly g hg ?_
    have := ht.hab
    unfold Inside
    rcases hga with h | h <;> rcases hgb with h' | h'
    · exact absurd (h.symm.trans h') this
    · rw [h, h']; exact ⟨haQ, hbQ⟩
    · rw [h, h']; exact ⟨hbQ, haQ⟩
    · exact absurd (h.symm.trans h') this
  exact Finset.one_lt_card.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hcross haQ hg hga⟩,
    g', Finset.mem_filter.mpr ⟨hg', hcross hbQ hg' hgb⟩, hne⟩

/-- Two corners in different components of `F`: at least four edges of `N` leave their union. -/
theorem two_triples (hN : IsFrame G F N) {Q₁ Q₂ : Finset V}
    (hsep : ∀ x ∈ Q₁, ∀ y ∈ Q₂, ¬ FConn G F x y) (h1 : 2 ≤ crossCard G N Q₁)
    (h2 : 2 ≤ crossCard G N Q₂) : 4 ≤ crossCard G N (Q₁ ∪ Q₂) := by
  have hno : ∀ g ∈ N, ¬ ((G.endAt g 0 ∈ Q₁ ∧ G.endAt g 1 ∈ Q₂) ∨
      (G.endAt g 1 ∈ Q₁ ∧ G.endAt g 0 ∈ Q₂)) := by
    rintro g hg (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact hsep _ h0 _ h1 (.single ⟨g, hN.sub hg, .inl ⟨rfl, rfl⟩⟩)
    · exact hsep _ h0 _ h1 (.single ⟨g, hN.sub hg, .inr ⟨rfl, rfl⟩⟩)
  have hd : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun x hx hx' ↦ hsep x hx x hx' .refl
  have hdis : ∀ x, x ∈ Q₁ → x ∉ Q₂ := fun x hx ↦ Finset.disjoint_left.mp hd hx
  have hdisj : Disjoint (N.filter (Crosses G Q₁)) (N.filter (Crosses G Q₂)) := by
    refine Finset.disjoint_left.mpr fun g hg hg' ↦ ?_
    rw [Finset.mem_filter] at hg hg'
    have a1 := hno g hg.1
    have a2 := hdis (G.endAt g 0)
    have a3 := hdis (G.endAt g 1)
    have a4 := hg.2
    have a5 := hg'.2
    unfold Crosses at a4 a5
    tauto
  have hsub : N.filter (Crosses G Q₁) ∪ N.filter (Crosses G Q₂) ⊆
      N.filter (Crosses G (Q₁ ∪ Q₂)) := by
    intro g hg
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hg
    have hgN : g ∈ N := by tauto
    have a1 := hno g hgN
    have a2 := hdis (G.endAt g 0)
    have a3 := hdis (G.endAt g 1)
    refine Finset.mem_filter.mpr ⟨hgN, ?_⟩
    unfold Crosses at hg ⊢
    simp only [Finset.mem_union]
    tauto
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  unfold crossCard at *
  omega

/-- A corner with the vertex outside the circuits and a corner with three vertices, not joined to
this vertex. -/
theorem isolated_corner (hcubic : ∀ w, G.degree w = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hgirth : Girth6 G) (hF : G.IsEvenEdgeSet F) (hN : IsFrame G F N) {Q₁ Q₂ : Finset V}
    (hd : Disjoint Q₁ Q₂) (hQ₁ : IsCorner G F N Q₁) (h3 : Q₁.card ≤ 3)
    (hin₁ : insideCard G Finset.univ Q₁ < Q₁.card) (hc₂ : Q₂.card = 3)
    (hin₂ : insideCard G Finset.univ Q₂ < Q₂.card) {x : V} (hx : x ∈ Q₁)
    (hxT : x ∈ terminals G N) (hx0 : G.degreeIn F x = 0)
    (hav : ∀ y ∈ Q₂, ¬ GAdj G x y) (hcut : cutCard G (Q₁ ∪ Q₂) = 6) : False := by
  have hcount := Forest.cutCountStatement V E G hcubic (Q₁ ∪ Q₂)
  rw [Finset.card_union_of_disjoint hd, hcut, hc₂] at hcount
  -- an edge at `x` inside the union is inside `Q₁`
  have hatx : ∀ g, At G x g → Inside G (Q₁ ∪ Q₂) g → Inside G Q₁ g := by
    intro g hat hi
    obtain ⟨y, hy⟩ := hat.exists_joins
    refine hy.inside hx ?_
    have hyS : y ∈ Q₁ ∪ Q₂ := by
      rcases hy with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact hi.2
      · exact hi.1
    exact (Finset.mem_union.mp hyS).resolve_right fun h ↦
      hav y h (hy.fadj (Finset.mem_univ g))
  rcases Nat.lt_or_ge 1 Q₁.card with h1 | h1
  · -- the edge of `F \ N` inside `Q₁ \ {x}`
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne h1 x
    have hyT : y ∉ terminals G N := fun h ↦ hyx (Finset.card_le_one.mp hQ₁.one.le y
      (Finset.mem_inter.mpr ⟨h, hy⟩) x (Finset.mem_inter.mpr ⟨hxT, hx⟩))
    obtain ⟨h, hhR, hhy⟩ := exists_edge hl (degree_rest hcubic hF hN hyT)
    have hhx : ¬ At G x h := by
      intro hat
      rw [degreeIn_eq_card hl, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx0
      exact hx0 (Finset.mem_sdiff.mp hhR).1 hat
    have hhQ : Inside G Q₁ h := by
      obtain ⟨z, hz⟩ := hhy.exists_joins
      exact hz.inside hy (hz.mem_of_not_crosses (not_crosses hQ₁.closed hhR) hy)
    have hcard3 : Q₁.card = 3 := by
      by_contra hne
      have he1 : (Q₁.erase x).card ≤ 1 := by rw [Finset.card_erase_of_mem hx]; omega
      refine hl h (Finset.card_le_one.mp he1 _ ?_ _ ?_)
      · exact Finset.mem_erase.mpr ⟨fun h0 ↦ hhx (.inl h0), hhQ.1⟩
      · exact Finset.mem_erase.mpr ⟨fun h0 ↦ hhx (.inr h0), hhQ.2⟩
    -- six vertices and six inside edges: a cycle through all inside edges
    have h6 : insideCard G Finset.univ (Q₁ ∪ Q₂) = 6 := by omega
    obtain ⟨C, hCne, -, hCev, hCin⟩ := Forest.pigeonStatement V E G Finset.univ (Q₁ ∪ Q₂)
      ⟨x, Finset.mem_union_left _ hx⟩
      (by rw [Finset.card_union_of_disjoint hd, h6]; omega)
    have hC6 := hgirth C hCne hCev
    rcases even_cases hcubic hCev x with h0 | h2
    · -- a cycle missing `x` would leave six edges on five vertices
      obtain ⟨g, hg⟩ := hCne
      rw [degreeIn_eq_card hl, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have hin : ∀ e ∈ C.erase g, Inside G ((Q₁ ∪ Q₂).erase x) e := by
        intro e he
        have heC := (Finset.mem_erase.mp he).2
        have hn := h0 heC
        have hi := hCin e heC
        exact ⟨Finset.mem_erase.mpr ⟨fun h ↦ hn (.inl h), hi.1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ hn (.inr h), hi.2⟩⟩
      have hC6' : C.card ≤ 6 := by
        rw [← h6]
        exact Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCin e he⟩
      have hcS : ((Q₁ ∪ Q₂).erase x).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hx),
          Finset.card_union_of_disjoint hd]
        omega
      have hcE : insideCard G (C.erase g) ((Q₁ ∪ Q₂).erase x) = (C.erase g).card := by
        rw [insideCard, Finset.filter_true_of_mem hin]
      have hcg := Finset.card_erase_of_mem hg
      obtain ⟨D, hDne, hDs, hDev, -⟩ := Forest.pigeonStatement V E G (C.erase g)
        ((Q₁ ∪ Q₂).erase x) (Finset.card_pos.mp (by omega)) (by omega)
      have := hgirth D hDne hDev
      have := Finset.card_le_card hDs
      omega
    · -- two edges at `x` and the edge `h` inside `Q₁`
      rw [degreeIn_eq_card hl] at h2
      have hsub : insert h (C.filter (At G x)) ⊆ Finset.univ.filter (Inside G Q₁) := by
        intro e he
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hhQ
        · rw [Finset.mem_filter] at he
          exact hatx e he.2 (hCin e he.1)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem fun hh ↦ hhx (Finset.mem_filter.mp hh).2, h2] at this
      unfold insideCard at hin₁
      omega
  · -- `Q₁ = {x}`: the inside edges of the union are those of `Q₂`
    have hQx : ∀ z ∈ Q₁, z = x := fun z hz ↦ Finset.card_le_one.mp h1 z hz x hx
    have hsub : Finset.univ.filter (Inside G (Q₁ ∪ Q₂)) ⊆ Finset.univ.filter (Inside G Q₂) := by
      intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨hg.1, ?_⟩
      have hnx : ¬ At G x g := fun hat ↦ by
        have := hatx g hat hg.2
        exact hl g ((hQx _ this.1).trans (hQx _ this.2).symm)
      exact ⟨(Finset.mem_union.mp hg.2.1).resolve_left fun h ↦ hnx (.inl (hQx _ h)),
        (Finset.mem_union.mp hg.2.2).resolve_left fun h ↦ hnx (.inr (hQx _ h))⟩
    have := Finset.card_le_card hsub
    have hpos := Finset.card_pos.mpr ⟨x, hx⟩
    unfold insideCard at hcount hin₂
    omega

theorem cornerFinalStatement : CornerFinalStatement.{u, v} := by
  intro V E _ _ _ _ G F N Q₁ Q₂ hcubic hl hno hgirth hF hN hiso hav h4 hd hQ₁ hQ₂ hcut hcN
  obtain ⟨c₁, i₁⟩ := corner_small hcubic hl hno hF hN hiso h4 hQ₁
  obtain ⟨c₂, i₂⟩ := corner_small hcubic hl hno hF hN hiso h4 hQ₂
  have hterm : ∀ {Q}, IsCorner G F N Q → ∃ w, w ∈ terminals G N ∧ w ∈ Q := fun hQ ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hQ.one]; omega)
    exact ⟨w, Finset.mem_inter.mp hw⟩
  obtain ⟨w₁, t₁, m₁⟩ := hterm hQ₁
  obtain ⟨w₂, t₂, m₂⟩ := hterm hQ₂
  have hne : w₁ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp hd m₁ (h ▸ m₂)
  -- the mixed case, for either order of the two corners
  have mixed : ∀ {P Q : Finset V} {x w : V}, Disjoint P Q → IsCorner G F N P →
      IsCorner G F N Q → P.card ≤ 3 → insideCard G Finset.univ P < P.card → Q.card ≤ 3 →
      insideCard G Finset.univ Q < Q.card → x ∈ terminals G N → x ∈ P → w ∈ terminals G N →
      w ∈ Q → G.degreeIn F x = 0 → G.degreeIn F w = 2 → cutCard G (P ∪ Q) = 6 → False := by
    intro P Q x w hd hP hQ cP iP cQ iQ tx mx tw mw hx hw hcut
    obtain ⟨a, b, e, f, ht⟩ := exists_triple hcubic hl hF hN tw hw
    obtain ⟨hQe, -⟩ := triple_corner hl hN hQ cQ iQ ht mw
    refine isolated_corner hcubic hl hgirth hF hN hd hP cP iP (hQe ▸ ht.card) iQ mx tx hx ?_ hcut
    intro y hy
    refine hav x w y hx (Finset.mem_filter.mp tw).2 hw ?_
    rw [hQe] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact .inr (ht.je.fadj (Finset.mem_sdiff.mp ht.he).1)
    · exact .inl rfl
    · exact .inr (ht.jf.fadj (Finset.mem_sdiff.mp ht.hf).1)
  rcases even_cases hcubic hF w₁ with z₁ | z₁ <;> rcases even_cases hcubic hF w₂ with z₂ | z₂
  · exact hne (Finset.card_le_one.mp hiso w₁ (by simp [isolated, z₁]) w₂ (by simp [isolated, z₂]))
  · exact mixed hd hQ₁ hQ₂ c₁ i₁ c₂ i₂ t₁ m₁ t₂ m₂ z₁ z₂ hcut
  · exact mixed hd.symm hQ₂ hQ₁ c₂ i₂ c₁ i₁ t₂ m₂ t₁ m₁ z₂ z₁ (Finset.union_comm Q₁ Q₂ ▸ hcut)
  · obtain ⟨a₁, b₁, e₁, f₁, r₁⟩ := exists_triple hcubic hl hF hN t₁ z₁
    obtain ⟨a₂, b₂, e₂, f₂, r₂⟩ := exists_triple hcubic hl hF hN t₂ z₂
    obtain ⟨q₁, n₁⟩ := triple_corner hl hN hQ₁ c₁ i₁ r₁ m₁
    obtain ⟨q₂, n₂⟩ := triple_corner hl hN hQ₂ c₂ i₂ r₂ m₂
    have := two_triples hN (Q₁ := Q₁) (Q₂ := Q₂) (fun x hx y hy hxy ↦ by
      rw [q₁] at hx
      rw [q₂] at hy
      exact hne (hN.one w₁ w₂ (Finset.mem_filter.mp t₁).2 (Finset.mem_filter.mp t₂).2
        (((r₁.conn hx).trans hxy).trans (FConn.symm (r₂.conn hy))))) n₁ n₂
    omega

end CornerB
end FiveFlowOddness
end GraphPuzzles
