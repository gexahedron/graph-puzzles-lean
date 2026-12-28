module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.ShoreMain

@[expose] public section

/-!
# Two bad cuts give two corners

Two bad cuts `X₁`, `X₂` for signs that split the four missed vertices in different ways divide
the vertices into four sets with one missed vertex each. Each of the four sets has odd order and
an odd cut, and by submodularity one set of each opposite pair has a cut of at most five edges.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace CornerA

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- The binary boundary is the degree modulo two. -/
theorem boundary_eq_degreeIn (G : LoopMultigraph V E) (S : Finset E) (w : V) :
    G.boundary S w = (G.degreeIn S w : F₂) := by
  unfold LoopMultigraph.boundary LoopMultigraph.degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two, edgeIncidence_eq_ite]

/-- A set left by no edge of `F \ N` has the parity of the number of its missed vertices. -/
theorem card_parity (G : LoopMultigraph V E) {F N : Finset E} (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) {Q : Finset V} (hQ : crossCard G (F \ N) Q = 0)
    (h1 : (terminals G N ∩ Q).card = 1) : Odd Q.card := by
  have hs := Forest.sum_boundary G Q (F \ N)
  have hc : ((F \ N).filter (Crosses G Q)).card = 0 := hQ
  have hb : ∀ w ∈ Q, G.boundary (F \ N) w = 1 + if w ∈ terminals G N then 1 else 0 := by
    intro w _
    have hadd : G.boundary (F \ N) w + G.boundary N w = G.boundary F w :=
      Finset.sum_sdiff hN.sub
    have h0 : G.boundary F w = 0 := hF w
    have hle := hN.matching w
    rw [h0, boundary_eq_degreeIn G N] at hadd
    have hcases : G.degreeIn N w = 0 ∨ G.degreeIn N w = 1 := by omega
    have key : ∀ x : F₂, (x + 0 = 0 → x = 1 + 1) ∧ (x + 1 = 0 → x = 1 + 0) := by decide
    rcases hcases with h | h
    · rw [h, Nat.cast_zero] at hadd
      simpa [terminals, h] using (key _).1 hadd
    · rw [h, Nat.cast_one] at hadd
      simpa [terminals, h] using (key _).2 hadd
  rw [hc, Finset.sum_congr rfl hb, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.inter_comm, h1, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hs
  have key : ∀ x : F₂, x + (1 : ℕ) = (0 : ℕ) → x = 1 := by decide
  exact ZMod.natCast_eq_one_iff_odd.mp (key _ hs)

/-- Such a set with one missed vertex has an odd cut. -/
theorem cut_odd (G : LoopMultigraph V E) (hdeg : ∀ w, G.degree w = 3) {F N : Finset E}
    (hF : G.IsEvenEdgeSet F) (hN : IsFrame G F N) {Q : Finset V}
    (hQ : crossCard G (F \ N) Q = 0) (h1 : (terminals G N ∩ Q).card = 1) :
    Odd (cutCard G Q) := by
  obtain ⟨k, hk⟩ := card_parity G hF hN hQ h1
  have := Forest.cutCountStatement V E G hdeg Q
  exact Nat.odd_iff.mpr (by omega)

omit [DecidableEq E] in
/-- Submodularity of the cut size, for the intersection and the complement of the union. -/
theorem cut_inter_union (G : LoopMultigraph V E) (X Y : Finset V) :
    cutCard G (X ∩ Y) + cutCard G (X ∪ Y)ᶜ ≤ cutCard G X + cutCard G Y := by
  unfold cutCard
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  unfold Crosses
  by_cases h1 : G.endAt e 0 ∈ X <;> by_cases h2 : G.endAt e 1 ∈ X <;>
    by_cases h3 : G.endAt e 0 ∈ Y <;> by_cases h4 : G.endAt e 1 ∈ Y <;> simp [h1, h2, h3, h4]

omit [DecidableEq E] in
/-- Submodularity of the cut size, for the two differences. -/
theorem cut_sdiff (G : LoopMultigraph V E) (X Y : Finset V) :
    cutCard G (X \ Y) + cutCard G (Y \ X) ≤ cutCard G X + cutCard G Y := by
  unfold cutCard
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  unfold Crosses
  by_cases h1 : G.endAt e 0 ∈ X <;> by_cases h2 : G.endAt e 1 ∈ X <;>
    by_cases h3 : G.endAt e 0 ∈ Y <;> by_cases h4 : G.endAt e 1 ∈ Y <;> simp [h1, h2, h3, h4]

omit [DecidableEq E] in
theorem crossCard_compl (G : LoopMultigraph V E) (S : Finset E) (X : Finset V) :
    crossCard G S Xᶜ = crossCard G S X := by
  unfold crossCard
  congr 1
  ext e
  simp only [Finset.mem_filter, Crosses, Finset.mem_compl]
  tauto

/-- A bad cut contains exactly the two missed vertices of one sign. -/
theorem bad_split (G : LoopMultigraph V E) {F N : Finset E} {b : V → ℤ} {X : Finset V}
    (hT : (terminals G N).card = 4) (hb : IsBalanced G F N b) (hX : IsBadCut G F N b X) :
    (terminals G N ∩ X).card = 2 ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ t ∈ terminals G N, b t = if t ∈ X then s else -s := by
  have hpm : ∀ t ∈ terminals G N, b t = 1 ∨ b t = -1 := fun t ht ↦
    hb.pm t (by simpa [terminals] using ht)
  have hzero : ∀ t, t ∉ terminals G N → b t = 0 := fun t ht ↦
    hb.zero t (by simpa [terminals] using ht)
  have hall : ∑ t ∈ terminals G N, b t = 0 := by
    rw [← hb.closed Finset.univ (fun e _ ↦ by simp [Crosses])]
    exact Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ hzero t ht
  have hin : ∑ t ∈ terminals G N, (if t ∈ X then b t else 0) = ∑ t ∈ X, b t := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    exact Finset.sum_subset Finset.inter_subset_right fun t ht ht' ↦
      hzero t fun h ↦ ht' (Finset.mem_inter.mpr ⟨h, ht⟩)
  obtain ⟨s, hs, hsum⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∑ t ∈ X, b t = 2 * s := by
    rcases (abs_eq (by norm_num)).mp hX.two with h | h
    · exact ⟨1, .inl rfl, by rw [h]; rfl⟩
    · exact ⟨-1, .inr rfl, by rw [h]; rfl⟩
  have hsplit : ∀ t ∈ terminals G N, b t = if t ∈ X then s else -s := by
    have hle : ∀ t ∈ terminals G N, s * (2 * (if t ∈ X then b t else 0) - b t) ≤ 1 := by
      intro t ht
      rcases hpm t ht with h | h <;> rcases hs with rfl | rfl <;> split_ifs <;> rw [h] <;>
        norm_num
    have heq : ∑ t ∈ terminals G N, s * (2 * (if t ∈ X then b t else 0) - b t) =
        ∑ t ∈ terminals G N, (1 : ℤ) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hin, hall, hsum,
        Finset.sum_const, hT]
      rcases hs with rfl | rfl <;> norm_num
    intro t ht
    have := (Finset.sum_eq_sum_iff_of_le hle).mp heq t ht
    rcases hs with rfl | rfl <;> split_ifs at this ⊢ <;> linarith
  refine ⟨?_, s, hs, hsplit⟩
  have h2 : ∑ t ∈ terminals G N ∩ X, b t = ((terminals G N ∩ X).card : ℤ) * s := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ s) fun t ht ↦ by
      rw [hsplit t (Finset.mem_inter.mp ht).1]; simp [(Finset.mem_inter.mp ht).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.filter_mem_eq_inter, Finset.sum_filter, hin, hsum,
    Finset.filter_mem_eq_inter] at h2
  rcases hs with rfl | rfl <;> omega

/-- Two vertex sets that contain two of four elements each, and neither agree nor are
complementary on them, cut the four elements into single elements. -/
theorem four_cells {T X Y : Finset V} (hT : T.card = 4) (hX : (T ∩ X).card = 2)
    (hY : (T ∩ Y).card = 2) (h1 : ¬ ∀ t ∈ T, (t ∈ X ↔ t ∈ Y))
    (h2 : ¬ ∀ t ∈ T, (t ∈ X ↔ t ∉ Y)) :
    (T ∩ (X ∩ Y)).card = 1 ∧ (T ∩ (X ∪ Y)ᶜ).card = 1 ∧ (T ∩ (X \ Y)).card = 1 ∧
      (T ∩ (Y \ X)).card = 1 := by
  have e1 : (T ∩ (X ∩ Y)).card + (T ∩ (X \ Y)).card = (T ∩ X).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · rw [Finset.disjoint_left]; intro t
      simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have e2 : (T ∩ (X ∩ Y)).card + (T ∩ (Y \ X)).card = (T ∩ Y).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · rw [Finset.disjoint_left]; intro t
      simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have e3 : (T ∩ X).card + ((T ∩ (Y \ X)).card + (T ∩ (X ∪ Y)ᶜ).card) = T.card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1; ext t
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]; tauto
    · rw [Finset.disjoint_left]; intro t
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]; tauto
    · rw [Finset.disjoint_left]; intro t
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]; tauto
  have n1 : (T ∩ (X \ Y)).card ≠ 0 ∨ (T ∩ (Y \ X)).card ≠ 0 := by
    by_contra! h
    simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
      Finset.mem_sdiff] at h
    exact h1 fun t ht ↦ by have := h.1 t; have := h.2 t; tauto
  have n2 : (T ∩ (X ∩ Y)).card ≠ 0 ∨ (T ∩ (X ∪ Y)ᶜ).card ≠ 0 := by
    by_contra! h
    simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
      Finset.mem_compl, Finset.mem_union] at h
    exact h2 fun t ht ↦ by have := h.1 t; have := h.2 t; tauto
  omega

/-- Two signs with equal positive or negative sets are equal or opposite. -/
theorem signs_agree {s₁ s₂ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    {p q p' q' : Prop} [Decidable p] [Decidable q] [Decidable p'] [Decidable q']
    (h : p ↔ q) (h' : p' ↔ q') (hne : (if p then s₁ else -s₁) ≠ if q then s₂ else -s₂)
    (hnop : (if p' then s₁ else -s₁) ≠ -if q' then s₂ else -s₂) : False := by
  simp only [h] at hne
  simp only [h'] at hnop
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> split_ifs at hne hnop <;> omega

/-- Two signs with complementary positive sets are equal or opposite. -/
theorem signs_opposite {s₁ s₂ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    {p q p' q' : Prop} [Decidable p] [Decidable q] [Decidable p'] [Decidable q']
    (h : p ↔ ¬ q) (h' : p' ↔ ¬ q') (hne : (if p then s₁ else -s₁) ≠ if q then s₂ else -s₂)
    (hnop : (if p' then s₁ else -s₁) ≠ -if q' then s₂ else -s₂) : False := by
  simp only [h] at hne
  simp only [h'] at hnop
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
    by_cases hq : q <;> by_cases hq' : q' <;> simp [hq, hq'] at hne hnop

omit [Fintype V] in
theorem cell_union₁ (X Y : Finset V) : X ∩ Y ∪ X \ Y = X := by
  ext t
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

omit [Fintype V] in
theorem cell_disjoint₁ (X Y : Finset V) : Disjoint (X ∩ Y) (X \ Y) := by
  rw [Finset.disjoint_left]
  intro t
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  tauto

omit [Fintype V] in
theorem cell_union₂ (X Y : Finset V) : X ∩ Y ∪ Y \ X = Y := by
  ext t
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

omit [Fintype V] in
theorem cell_disjoint₂ (X Y : Finset V) : Disjoint (X ∩ Y) (Y \ X) := by
  rw [Finset.disjoint_left]
  intro t
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem cell_union₃ (X Y : Finset V) : (X ∪ Y)ᶜ ∪ X \ Y = Yᶜ := by
  ext t
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
  tauto

theorem cell_disjoint₃ (X Y : Finset V) : Disjoint ((X ∪ Y)ᶜ) (X \ Y) := by
  rw [Finset.disjoint_left]
  intro t
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
  tauto

theorem cell_union₄ (X Y : Finset V) : (X ∪ Y)ᶜ ∪ Y \ X = Xᶜ := by
  ext t
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
  tauto

theorem cell_disjoint₄ (X Y : Finset V) : Disjoint ((X ∪ Y)ᶜ) (Y \ X) := by
  rw [Finset.disjoint_left]
  intro t
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
  tauto

omit [DecidableEq E] in
/-- No edge of `S` leaves one of the four sets if none leaves `X` or `Y`. -/
theorem cells_closed (G : LoopMultigraph V E) {S : Finset E} {X Y : Finset V}
    (hX : crossCard G S X = 0) (hY : crossCard G S Y = 0) :
    crossCard G S (X ∩ Y) = 0 ∧ crossCard G S (X ∪ Y)ᶜ = 0 ∧ crossCard G S (X \ Y) = 0 ∧
      crossCard G S (Y \ X) = 0 := by
  have h1 : ∀ e ∈ S, ¬ Crosses G X e :=
    Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hX)
  have h2 : ∀ e ∈ S, ¬ Crosses G Y e :=
    Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hY)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he ↦ ?_)
    have a := h1 e he
    have b := h2 e he
    clear h1 h2 hX hY
    simp only [crosses_iff_ne, Finset.mem_inter, Finset.mem_compl, Finset.mem_union,
      Finset.mem_sdiff] at a b ⊢
    by_cases p : G.endAt e 0 ∈ X <;> by_cases q : G.endAt e 0 ∈ Y <;> simp_all

theorem cornerPairStatement : CornerPairStatement.{u, v} := by
  intro V E _ _ _ _ G F N b₁ b₂ X₁ X₂ hdeg _ hF hN hT hb₁ hb₂ hne hnop hX₁ hX₂
  obtain ⟨hc₁, s₁, hs₁, hv₁⟩ := bad_split G hT hb₁ hX₁
  obtain ⟨hc₂, s₂, hs₂, hv₂⟩ := bad_split G hT hb₂ hX₂
  obtain ⟨t, ht, hne⟩ := hne
  obtain ⟨t', ht', hnop⟩ := hnop
  rw [hv₁ t ht, hv₂ t ht] at hne
  rw [hv₁ t' ht', hv₂ t' ht'] at hnop
  obtain ⟨kI, kO, kA, kB⟩ := four_cells hT hc₁ hc₂
    (fun h ↦ signs_agree hs₁ hs₂ (h t ht) (h t' ht') hne hnop)
    (fun h ↦ signs_opposite hs₁ hs₂ (h t ht) (h t' ht') hne hnop)
  -- no edge of `F \ N` leaves one of the four sets
  obtain ⟨rI, rO, rA, rB⟩ := cells_closed G hX₁.rest hX₂.rest
  have oI := Nat.odd_iff.mp (cut_odd G hdeg hF hN rI kI)
  have oO := Nat.odd_iff.mp (cut_odd G hdeg hF hN rO kO)
  have oA := Nat.odd_iff.mp (cut_odd G hdeg hF hN rA kA)
  have oB := Nat.odd_iff.mp (cut_odd G hdeg hF hN rB kB)
  have i1 := cut_inter_union G X₁ X₂
  have i2 := cut_sdiff G X₁ X₂
  have six₁ := hX₁.six
  have six₂ := hX₂.six
  have c1 : cutCard G (X₁ ∩ X₂) ≤ 5 ∨ cutCard G (X₁ ∪ X₂)ᶜ ≤ 5 := by omega
  have c2 : cutCard G (X₁ \ X₂) ≤ 5 ∨ cutCard G (X₂ \ X₁) ≤ 5 := by omega
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · have hU := cell_union₁ X₁ X₂
    refine ⟨X₁ ∩ X₂, X₁ \ X₂, ?_, ⟨rI, kI, c1⟩, ⟨rA, kA, c2⟩, ?_, ?_⟩
    · exact cell_disjoint₁ X₁ X₂
    · rw [hU, six₁]
    · rw [hU, hX₁.inner]
  · have hU := cell_union₂ X₁ X₂
    refine ⟨X₁ ∩ X₂, X₂ \ X₁, ?_, ⟨rI, kI, c1⟩, ⟨rB, kB, c2⟩, ?_, ?_⟩
    · exact cell_disjoint₂ X₁ X₂
    · rw [hU, six₂]
    · rw [hU, hX₂.inner]
  · have hU := cell_union₃ X₁ X₂
    refine ⟨(X₁ ∪ X₂)ᶜ, X₁ \ X₂, ?_, ⟨rO, kO, c1⟩, ⟨rA, kA, c2⟩, ?_, ?_⟩
    · exact cell_disjoint₃ X₁ X₂
    · rw [hU, Shore.cutCard_compl, six₂]
    · rw [hU, crossCard_compl, hX₂.inner]
  · have hU := cell_union₄ X₁ X₂
    refine ⟨(X₁ ∪ X₂)ᶜ, X₂ \ X₁, ?_, ⟨rO, kO, c1⟩, ⟨rB, kB, c2⟩, ?_, ?_⟩
    · exact cell_disjoint₄ X₁ X₂
    · rw [hU, Shore.cutCard_compl, six₁]
    · rw [hU, crossCard_compl, hX₁.inner]

end CornerA
end FiveFlowOddness
end GraphPuzzles
