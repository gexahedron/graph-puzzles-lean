module

public import GraphPuzzles.FiveFlowOddness.ValBasic

@[expose] public section

/-!
# Balanced signs and the valuation they give

* `balancedStatement`: with at most four vertices missed by `N` balanced signs exist, and with
  four there are two that split them differently;
* `boundStatement`: a balanced sign sums to at most two in absolute value on every vertex set;
* `valuationStatement`: a balanced sign extends to a valuation (Hoffman's theorem);
* `violationStatement`: the arithmetic of a set violating the condition of the valuation lemma.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Val

open LoopMultigraph SixFlow

universe u v

theorem balancedStatement : BalancedStatement.{u, v} := by
  intro V E _ _ _ _ G F N hcubic _ hF hN hcard
  have heven := IsClosedSet.even hcubic hF hN (IsClosedSet.univ (G := G) (F := F) (N := N))
  rw [Finset.univ_inter] at heven
  have four : (terminals G N).card = 4 → ∃ b₁ b₂, IsBalanced G F N b₁ ∧ IsBalanced G F N b₂ ∧
      (∃ w ∈ terminals G N, b₁ w ≠ b₂ w) ∧ ∃ w ∈ terminals G N, b₁ w ≠ -b₂ w := by
    intro h4
    obtain ⟨x, y, z, t, hxy, hxz, hxt, hyz, hyt, hzt, hT⟩ := Finset.card_eq_four.mp h4
    have hT₂ : terminals G N = {x, z, y, t} := by rw [hT]; ext w; simp; tauto
    have hT₃ : terminals G N = {x, t, y, z} := by rw [hT]; ext w; simp; tauto
    have hx : x ∈ terminals G N := by simp [hT]
    have hy : y ∈ terminals G N := by simp [hT]
    have hz : z ∈ terminals G N := by simp [hT]
    have at_x : ∀ a, pairSign (terminals G N) x a x = 1 := fun a ↦ by simp [pairSign]
    have at_self : ∀ a, pairSign (terminals G N) x a a = 1 := fun a ↦ by simp [pairSign]
    have at_ne : ∀ a c, c ∈ terminals G N → c ≠ x → c ≠ a →
        pairSign (terminals G N) x a c = -1 := fun a c h1 h2 h3 ↦ by
      simp [pairSign, h1, h2, h3]
    have pack : ∀ a a', a ∈ terminals G N → a ≠ x → a ≠ a' →
        IsBalanced G F N (pairSign (terminals G N) x a) →
        IsBalanced G F N (pairSign (terminals G N) x a') →
        ∃ b₁ b₂, IsBalanced G F N b₁ ∧ IsBalanced G F N b₂ ∧
          (∃ w ∈ terminals G N, b₁ w ≠ b₂ w) ∧ ∃ w ∈ terminals G N, b₁ w ≠ -b₂ w := by
      intro a a' h1 h2 h3 h4 h5
      refine ⟨_, _, h4, h5, ⟨a, h1, ?_⟩, x, hx, ?_⟩
      · rw [at_self, at_ne a' a h1 h2 h3]; decide
      · rw [at_x, at_x]; decide
    by_cases c1 : ∃ Y, IsClosedSet G F N Y ∧ x ∈ Y ∧ y ∈ Y ∧ z ∉ Y ∧ t ∉ Y
    · obtain ⟨Y, hY, h1, h2, h3, h4⟩ := c1
      exact pack z t hz hxz.symm hzt
        (balanced_four hcubic hF hN hxz hxy hxt hyz.symm hzt hyt hT₂
          fun Z hZ a1 _ a3 _ ↦ not_both hcubic hF hN hT hY hZ h1 h3 h4 a1 a3)
        (balanced_four hcubic hF hN hxt hxy hxz hyt.symm hzt.symm hyz hT₃
          fun Z hZ a1 _ a3 _ ↦ not_both hcubic hF hN hT hY hZ h1 h3 h4 a1 a3)
    · have b1 := balanced_four hcubic hF hN hxy hxz hxt hyz hyt hzt hT
        fun Y hY h1 h2 h3 h4 ↦ c1 ⟨Y, hY, h1, h2, h3, h4⟩
      by_cases c2 : ∃ Y, IsClosedSet G F N Y ∧ x ∈ Y ∧ z ∈ Y ∧ y ∉ Y ∧ t ∉ Y
      · obtain ⟨Y, hY, h1, h2, h3, h4⟩ := c2
        exact pack y t hy hxy.symm hyt b1
          (balanced_four hcubic hF hN hxt hxy hxz hyt.symm hzt.symm hyz hT₃
            fun Z hZ a1 _ _ a4 ↦ not_both hcubic hF hN hT₂ hY hZ h1 h3 h4 a1 a4)
      · exact pack y z hy hxy.symm hyz b1
          (balanced_four hcubic hF hN hxz hxy hxt hyz.symm hzt hyt hT₂
            fun Y hY h1 h2 h3 h4 ↦ c2 ⟨Y, hY, h1, h2, h3, h4⟩)
  refine ⟨?_, four⟩
  have hcases : (terminals G N).card = 0 ∨ (terminals G N).card = 2 ∨
      (terminals G N).card = 4 := by omega
  rcases hcases with h | h | h
  · refine ⟨fun _ ↦ 0, fun w hw ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ Finset.sum_const_zero⟩
    have h1 : w ∈ terminals G N := by simp [terminals, hw]
    rw [Finset.card_eq_zero.mp h] at h1
    simp at h1
  · obtain ⟨x, y, hxy, hT⟩ := Finset.card_eq_two.mp h
    exact ⟨_, balanced_two hcubic hF hN hxy hT⟩
  · obtain ⟨b, _, hb, _⟩ := four h
    exact ⟨b, hb⟩

theorem boundStatement : BoundStatement.{u, v} := by
  intro V E _ _ _ _ G F N b hb hcard X
  have hoff : ∀ w, w ∉ terminals G N → b w = 0 := fun w hw ↦
    hb.zero w fun h ↦ hw (by simp [terminals, h])
  have hle : ∀ Y : Finset V, |∑ w ∈ Y, b w| ≤ ((Y ∩ terminals G N).card : ℤ) := by
    intro Y
    have h1 : ∑ w ∈ Y, b w = ∑ w ∈ Y ∩ terminals G N, b w :=
      (Finset.sum_subset Finset.inter_subset_left fun w h1 h2 ↦
        hoff w fun h ↦ h2 (Finset.mem_inter.mpr ⟨h1, h⟩)).symm
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun w hw ↦ ?_).trans (by simp)
    have h2 : G.degreeIn N w = 0 := by
      simpa [terminals] using (Finset.mem_inter.mp hw).2
    rcases hb.pm w h2 with h | h <;> simp [h]
  have h0 : ∑ w, b w = 0 := hb.closed Finset.univ fun e _ ↦ by simp [Crosses]
  have h1 := Finset.sum_add_sum_compl X b
  have h2 : (X ∩ terminals G N).card + (Xᶜ ∩ terminals G N).card = (terminals G N).card := by
    rw [card_inter_eq_sum, card_inter_eq_sum, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : w ∈ X <;> simp [h]
  have h3 := abs_le.mp (hle X)
  have h4 := abs_le.mp (hle Xᶜ)
  rw [abs_le]
  omega

section Valuation

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F N : Finset E}

/-- A function with values in `[-1, 1]` on `A` and zero elsewhere has on every vertex set a
total divergence bounded by the number of cut edges in `A`. -/
theorem abs_sum_div_le (A : Finset E) (f : E → ℤ) (hA : ∀ e ∈ A, |f e| ≤ 1)
    (h0 : ∀ e, e ∉ A → f e = 0) (X : Finset V) :
    |∑ w ∈ X, div G f w| ≤ (crossCard G A X : ℤ) := by
  rw [sum_div_eq_cross, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : (crossCard G A X : ℤ) = ∑ e, if e ∈ A ∧ Crosses G X e then (1 : ℤ) else 0 := by
    rw [crossCard, ← Finset.sum_filter, ← Finset.filter_filter, Finset.filter_univ_mem]
    simp
  rw [hc]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ A
  · have := hA e he
    unfold Crosses
    by_cases a : G.endAt e 0 ∈ X <;> by_cases b : G.endAt e 1 ∈ X <;> simp [he, a, b, this]
  · simp [he, h0 e he]

/-- The indicator of an edge set. -/
def ind (S : Finset E) (e : E) : ℤ := if e ∈ S then 1 else 0

/-- Twice the capacity for the bounds `0 ≤ ψ ≤ 1` on `S`. -/
theorem two_mul_cap_ind (S : Finset E) (Y : Finset V) :
    2 * cap G (fun _ ↦ 0) (ind S) Y = (crossCard G S Y : ℤ) + ∑ w ∈ Y, div G (ind S) w := by
  have hc : (crossCard G S Y : ℤ) = ∑ e, if e ∈ S ∧ Crosses G Y e then (1 : ℤ) else 0 := by
    rw [crossCard, ← Finset.sum_filter, ← Finset.filter_filter, Finset.filter_univ_mem]
    simp
  rw [sum_div_eq_cross, cap, hc, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold capTerm Crosses ind
  by_cases hs : e ∈ S <;> by_cases h0 : G.endAt e 0 ∈ Y <;> by_cases h1 : G.endAt e 1 ∈ Y <;>
    simp [hs, h0, h1]

/-- The divergence of a function that is odd exactly on `S` has the parity of the degree in
`S`. -/
theorem div_cast_of_odd (S : Finset E) (f : E → ℤ) (h1 : ∀ e ∈ S, ¬ 2 ∣ f e)
    (h0 : ∀ e, e ∉ S → f e = 0) (w : V) : ((div G f w : ℤ) : ZMod 2) = G.boundary S w := by
  rw [div_cast_two_eq]
  have : oddSupport f = S := by
    ext e
    by_cases he : e ∈ S
    · simpa only [oddSupport, Finset.mem_filter, Finset.mem_univ, true_and, he, iff_true]
        using h1 e he
    · simp [oddSupport, he, h0 e he]
  rw [this]
  rfl

/-- The parity of a balanced sign on a vertex set. -/
theorem sum_balanced_cast (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) {b : V → ℤ} (hb : IsBalanced G F N b) (w : V) :
    ((b w : ℤ) : ZMod 2) = G.boundary (F \ N)ᶜ w := by
  rw [boundary_outer hcubic hF hN]
  by_cases h : G.degreeIn N w = 0
  · rcases hb.pm w h with h1 | h1 <;> simp [terminals, h, h1]
  · simp [terminals, h, hb.zero w h]

omit [DecidableEq E] in
theorem crossCard_singleton_eq_zero (w : V) (h : G.degreeIn N w = 0) :
    crossCard G N {w} = 0 := by
  rw [degreeIn_eq_sum, Finset.sum_eq_zero_iff] at h
  rw [crossCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hc
  have := h e he
  unfold Crosses at hc
  simp only [Finset.mem_singleton] at hc
  by_cases h0 : G.endAt e 0 = w <;> by_cases h1 : G.endAt e 1 = w <;> simp_all

omit [DecidableEq E] in
theorem crossCard_singleton_le (w : V) : crossCard G N {w} ≤ G.degreeIn N w := by
  rw [degreeIn_eq_sum, crossCard, Finset.card_filter]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  unfold Crosses
  by_cases h0 : G.endAt e 0 = w <;> by_cases h1 : G.endAt e 1 = w <;> simp [h0, h1]

end Valuation

theorem valuationStatement : ValuationStatement.{u, v} := by
  intro V E _ _ _ _ G F N b hcubic _ hF hN hcard hb
  set S := (F \ N)ᶜ with hS
  have hbound := boundStatement V E G F N b hb hcard
  have hodd1 : ¬ (2 : ℤ) ∣ 1 := by decide
  -- the demand
  have hd : ∀ w, ∃ d : ℤ, b w + div G (ind S) w = 2 * d := by
    intro w
    have h1 : ((b w + div G (ind S) w : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [sum_balanced_cast hcubic hF hN hb, div_cast_of_odd S (ind S)
        (fun e he ↦ by simp only [ind, he, ite_true]; exact hodd1)
        (fun e he ↦ by simp [ind, he])]
      exact CharTwo.add_self_eq_zero _
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1
  choose d hd using hd
  have hsumY : ∀ Y : Finset V, ∑ w ∈ Y, b w + ∑ w ∈ Y, div G (ind S) w = 2 * ∑ w ∈ Y, d w := by
    intro Y
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ hd w
  have hbV : ∑ w, b w = 0 := hb.closed Finset.univ fun e _ ↦ by simp [Crosses]
  have hsum : ∑ w, d w = 0 := by
    have h := hsumY Finset.univ
    rw [hbV, sum_univ_div] at h
    linarith
  have hcut : CutCondition G (fun _ ↦ 0) (ind S) d := by
    intro Y
    have h1 := hsumY Y
    have h2 := two_mul_cap_ind (G := G) S Y
    have h3 := (abs_le.mp (hbound Y)).2
    have h4 : (((∑ w ∈ Y, b w : ℤ)) : ZMod 2) = ((crossCard G S Y : ℤ) : ZMod 2) := by
      push_cast
      rw [Finset.sum_congr rfl fun w _ ↦ sum_balanced_cast hcubic hF hN hb w]
      exact Forest.sum_boundary G Y S
    have h5 := (ZMod.intCast_eq_intCast_iff' _ _ 2).mp h4
    have h6 : crossCard G S Y = 0 → ∑ w ∈ Y, b w = 0 := fun h ↦
      hb.closed Y ((crossCard_eq_zero_iff Y).mp h)
    push_cast at h5
    omega
  obtain ⟨ψ, hψ, hdiv⟩ := hoffman (G := G) (fun _ ↦ 0) (ind S)
    (fun e ↦ by unfold ind; split_ifs <;> norm_num) d hsum hcut
  -- the function with values `±1` on `S`, split into its parts on `Fᶜ` and on `N`
  let φ : E → ℤ := fun e ↦ if e ∈ Fᶜ then 2 * ψ e - 1 else 0
  let χ : E → ℤ := fun e ↦ if e ∈ N then 2 * ψ e - 1 else 0
  have hval : ∀ e ∈ S, 2 * ψ e - 1 = 1 ∨ 2 * ψ e - 1 = -1 := by
    intro e he
    have := hψ e
    simp only [ind, he, ite_true] at this
    omega
  have hMS : ∀ e ∈ Fᶜ, e ∈ S := fun e he ↦ by
    rw [hS, compl_sdiff_eq hN.sub]; exact Finset.mem_union_left _ he
  have hNS : ∀ e ∈ N, e ∈ S := fun e he ↦ by
    rw [hS, compl_sdiff_eq hN.sub]; exact Finset.mem_union_right _ he
  have hdivb : ∀ w, div G φ w + div G χ w = b w := by
    intro w
    have he : φ + χ = (2 : ℤ) • ψ - ind S := by
      funext e
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, φ, χ]
      by_cases h1 : e ∈ Fᶜ
      · have h2 : e ∉ N := fun h ↦ Finset.mem_compl.mp h1 (hN.sub h)
        simp only [h1, h2, ind, hMS e h1, ite_true, ite_false]
        ring
      · by_cases h2 : e ∈ N
        · simp only [h1, h2, ind, hNS e h2, ite_true, ite_false]
          ring
        · have h3 : e ∉ S := by
            rw [hS, compl_sdiff_eq hN.sub, Finset.mem_union]; tauto
          have h4 := hψ e
          simp only [ind, h3, ite_false] at h4
          simp only [h1, h2, ind, h3, ite_false]
          omega
    rw [← div_add, he, div_sub, div_zsmul, hdiv, smul_eq_mul, ← hd w]
    ring
  have hφ1 : ∀ e ∈ Fᶜ, |φ e| ≤ 1 := fun e he ↦ by
    simp only [φ, he, ite_true]
    rcases hval e (hMS e he) with h | h <;> simp [h]
  have hχ1 : ∀ e ∈ N, |χ e| ≤ 1 := fun e he ↦ by
    simp only [χ, he, ite_true]
    rcases hval e (hNS e he) with h | h <;> simp [h]
  have hinner : ∀ X : Finset V,
      |∑ w ∈ X, div G φ w - ∑ w ∈ X, b w| ≤ (crossCard G N X : ℤ) := by
    intro X
    have h : ∑ w ∈ X, div G φ w - ∑ w ∈ X, b w = -∑ w ∈ X, div G χ w := by
      rw [← Finset.sum_congr rfl fun w _ ↦ hdivb w, Finset.sum_add_distrib]
      ring
    rw [h, abs_neg]
    exact abs_sum_div_le N χ hχ1 (fun e he ↦ by simp [χ, he]) X
  refine ⟨div G φ, fun w ↦ ?_,
    abs_sum_div_le Fᶜ φ hφ1 (fun e he ↦ by simp only [φ, he, ite_false]), hinner⟩
  have h1 := hinner {w}
  rw [Finset.sum_singleton, Finset.sum_singleton] at h1
  by_cases h0 : G.degreeIn N w = 0
  · rw [crossCard_singleton_eq_zero w h0, Nat.cast_zero] at h1
    have h2 := abs_nonpos_iff.mp h1
    rw [sub_eq_zero.mp h2]
    exact hb.pm w h0
  · have h2 := crossCard_singleton_le (G := G) (N := N) w
    have h3 := hN.matching w
    rw [hb.zero w h0, sub_zero, abs_le] at h1
    have h4 : ((div G φ w : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
      rw [div_cast_of_odd Fᶜ φ (fun e he ↦ ?_) (fun e he ↦ by simp only [φ, he, ite_false]),
        boundary_compl hcubic hF, Int.cast_one]
      simp only [φ, he, ite_true]
      omega
    have h5 := (ZMod.intCast_eq_intCast_iff' _ _ 2).mp h4
    push_cast at h5
    omega

theorem violationStatement : ViolationStatement.{u, v} := by
  intro V E _ _ _ _ G F N b σ hcubic h3 hNF hσ hbound X hviol
  have hsplit : cutCard G X = crossCard G Fᶜ X + crossCard G N X + crossCard G (F \ N) X := by
    unfold cutCard crossCard
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_compl_add_sum F, ← Finset.sum_sdiff hNF]
    omega
  have hp := hσ.outer X
  have hq := hσ.inner X
  have hb := hbound X
  have hpar : ∃ k : ℤ, ∑ w ∈ X, σ w = X.card - 2 * k := by
    have h : ∀ w, ∃ k : ℤ, σ w = 1 - 2 * k := fun w ↦ by
      rcases hσ.pm w with h | h
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
    choose k hk using h
    refine ⟨∑ w ∈ X, k w, ?_⟩
    rw [Finset.sum_congr rfl fun w _ ↦ hk w, Finset.sum_sub_distrib, Finset.mul_sum]
    simp
  obtain ⟨k, hk⟩ := hpar
  have hcount := Forest.cutCountStatement V E G hcubic X
  have hge : 3 ≤ cutCard G X := by
    refine h3 X (Finset.ne_empty_iff_nonempty.mp fun h ↦ ?_) (by_contra fun h ↦ ?_)
    · subst h
      simp at hviol
      omega
    · have hX : X = Finset.univ := by
        ext v
        simpa using not_exists_not.mp h v
      have h0 : cutCard G X = 0 := by simp [hX, cutCard, Crosses]
      omega
  suffices key : cutCard G X = 6 ∧ crossCard G Fᶜ X = 4 ∧ crossCard G N X = 2 ∧
      crossCard G (F \ N) X = 0 ∧ |∑ w ∈ X, b w| = 2 from
    ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2⟩
  generalize ∑ w ∈ X, σ w = s at hp hq hk hviol
  generalize ∑ w ∈ X, b w = t at hq hb ⊢
  rw [abs_le] at hp hq hb
  rcases abs_cases s with ⟨hs, hs0⟩ | ⟨hs, hs0⟩ <;>
    rcases abs_cases t with ⟨ht, ht0⟩ | ⟨ht, ht0⟩ <;>
    rw [hs] at hviol <;> rw [ht]
  all_goals
    have h5 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨
      s = -1 ∨ s = -2 ∨ s = -3 ∨ s = -4 ∨ s = -5 := by omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Val
end FiveFlowOddness
end GraphPuzzles
