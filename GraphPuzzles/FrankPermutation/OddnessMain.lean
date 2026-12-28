module

public import GraphPuzzles.FrankPermutation.MatchingStatements
public import GraphPuzzles.FiveFlowOddness.FactBasic
public import GraphPuzzles.FiveFlowOddness.FrameTerminal
public import GraphPuzzles.FiveFlowOddness.IsoBasic
public import GraphPuzzles.RemovableCircuits.PathCover
public import GraphPuzzles.Core.Tactics
public import Mathlib.Dynamics.PeriodicPts.Defs

@[expose] public section

/-!
# Oddness

Corollary 1.5 of *Graph Puzzles IV.9* for the model. A 2-factor whose circuits are all even gives
a proper colouring of the edges by three colours: the vertices of each circuit alternate, an edge
of the 2-factor gets the colour of its tail, and the other edges get the third colour. The number
of odd circuits is at most the number of vertices missed by a matching inside the 2-factor.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Oddness

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness FiveFlowOddness.Frame

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {t h : E → V} {s : Equiv.Perm V}

omit [DecidableEq E] in
/-- The components of a 2-factor are the orbits of its direction. -/
theorem fconn_iff (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 2) (r w : V) :
    FConn G F r w ↔ ∃ n : ℕ, s^[n] r = w := by
  constructor
  · intro hc
    obtain ⟨n, -, hn⟩ := (D.sameCycle hc).exists_pow_eq'
    exact ⟨n, by rw [← hn, Equiv.Perm.coe_pow]⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ih.tail ?_
      obtain ⟨e, he, hte⟩ := D.tex _ (hF (s^[n] r))
      have h1 := D.succ e he
      rw [hte] at h1
      rw [h1, ← hte]
      exact ⟨e, he, D.ends e |>.imp id id⟩

omit [DecidableEq E] in
/-- The order of a component is the period of the direction. -/
theorem card_comp (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 2) (r : V) :
    (comp G F r).card = Function.minimalPeriod s r := by
  have hpos : 0 < Function.minimalPeriod s r :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (s.injective.mem_periodicPts r)
  have himg : comp G F r = (Finset.range (Function.minimalPeriod s r)).image (s^[·] r) := by
    ext w
    rw [Fact.mem_comp, fconn_iff D hF, Finset.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n % Function.minimalPeriod s r, Finset.mem_range.2 (Nat.mod_lt _ hpos),
        Function.iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨n, -, hn⟩
      exact ⟨n, hn⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab

omit [DecidableEq E] in
/-- Without odd circuits the vertices alternate along the direction. -/
theorem exists_alternating (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 2)
    (h0 : oddComponents G F = ∅) : ∃ p : V → Bool, ∀ w, p (s w) ≠ p w := by
  classical
  have heven : ∀ r, Even (Function.minimalPeriod s r) := by
    intro r
    rw [← card_comp D hF, ← Nat.not_odd_iff_even]
    intro hodd
    have : comp G F r ∈ oddComponents G F := Finset.mem_filter.2 ⟨Fact.comp_mem_comps r, hodd⟩
    rw [h0] at this
    exact Finset.notMem_empty _ this
  have hparity : ∀ (r : V) (m n : ℕ), s^[m] r = s^[n] r → (Even m ↔ Even n) := by
    intro r m n hmn
    have hpos : 0 < Function.minimalPeriod s r :=
      Function.minimalPeriod_pos_of_mem_periodicPts (s.injective.mem_periodicPts r)
    have h1 : m % Function.minimalPeriod s r = n % Function.minimalPeriod s r := by
      rw [← Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hpos)
        (Nat.mod_lt _ hpos), Function.iterate_mod_minimalPeriod_eq,
        Function.iterate_mod_minimalPeriod_eq, hmn]
    have h2 := (heven r).two_dvd
    rw [Nat.even_iff, Nat.even_iff, ← Nat.mod_mod_of_dvd m h2, ← Nat.mod_mod_of_dvd n h2, h1]
  -- a representative of every component
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ : V → V, (∀ w, comp G F (ρ w) = comp G F w) ∧
      ∀ a b, comp G F a = comp G F b → ρ a = ρ b := by
    have hex : ∀ w, ∃ a, comp G F a = comp G F w := fun w ↦ ⟨w, rfl⟩
    refine ⟨fun w ↦ (hex w).choose, fun w ↦ (hex w).choose_spec, fun a b hab ↦ ?_⟩
    simp only [hab]
  refine ⟨fun w ↦ decide (∃ n, Even n ∧ s^[n] (ρ w) = w), fun w ↦ ?_⟩
  have hsw : ρ (s w) = ρ w := by
    refine hρ' _ _ (Fact.comp_eq_of_mem (Fact.mem_comp.2 ?_))
    exact (fconn_iff D hF w (s w)).2 ⟨1, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s^[n] (ρ w) = w := by
    rw [← fconn_iff D hF, ← Fact.mem_comp, hρ]
    exact Fact.self_mem_comp w
  have hn' : s^[n + 1] (ρ w) = s w := by rw [Function.iterate_succ_apply', hn]
  have h1 : (∃ k, Even k ∧ s^[k] (ρ w) = w) ↔ Even n :=
    ⟨fun ⟨k, hk, hkw⟩ ↦ (hparity _ _ _ (hkw.trans hn.symm)).1 hk, fun hk ↦ ⟨n, hk, hn⟩⟩
  have h2 : (∃ k, Even k ∧ s^[k] (ρ w) = s w) ↔ Even (n + 1) :=
    ⟨fun ⟨k, hk, hkw⟩ ↦ (hparity _ _ _ (hkw.trans hn'.symm)).1 hk, fun hk ↦ ⟨n + 1, hk, hn'⟩⟩
  intro heq
  beta_reduce at heq
  rw [hsw, decide_eq_decide, h1, h2, Nat.even_add_one] at heq
  exact iff_not_self heq.symm

/-- A cubic graph with a 2-factor without odd circuits has a proper colouring of its edges by
three colours. -/
theorem colourable_of_even (hcub : ∀ v, G.degree v = 3) {L : Finset E}
    (hL : G.IsPerfectMatching L) (h0 : oddComponents G Lᶜ = ∅) : IsColourable G := by
  have hF : ∀ w, G.degreeIn Lᶜ w = 2 := fun w ↦ by
    have h1 := Iso.degreeIn_add_compl G L w
    rw [hL w, hcub w] at h1
    omega
  obtain ⟨t, h, s, D⟩ := exists_dir (G := G) Lᶜ fun w ↦ Or.inr (hF w)
  obtain ⟨p, hp⟩ := exists_alternating D hF h0
  -- two edges of the matching have no common end
  have hLL : ∀ e ∈ L, ∀ e' ∈ L, ∀ i j : Fin 2, G.endAt e i = G.endAt e' j → e = e' := by
    intro e he e' he' i j hij
    have h1 := hL (G.endAt e i)
    unfold degreeIn at h1
    have h2 := Finset.card_le_one.1 h1.le (e, i) (by simp [he]) (e', j) (by simp [he', hij])
    exact congrArg Prod.fst h2
  have hend : ∀ e, ∀ i : Fin 2, G.endAt e i = t e ∨ G.endAt e i = h e := by
    intro e i
    rcases D.ends e with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases i <;> simp [a, b]
  -- two edges of the 2-factor with a common end have tails of different colours
  have hFF : ∀ e ∈ Lᶜ, ∀ e' ∈ Lᶜ, e ≠ e' → ∀ i j : Fin 2, G.endAt e i = G.endAt e' j →
      p (t e) ≠ p (t e') := by
    intro e he e' he' hne i j hij
    have hs := D.succ e he
    have hs' := D.succ e' he'
    rcases hend e i with h1 | h1 <;> rcases hend e' j with h2 | h2 <;> rw [h1, h2] at hij
    · exact (hne (D.tinj e he e' he' hij)).elim
    · rw [hij, ← hs']
      exact hp _
    · rw [← hij, ← hs]
      exact (hp _).symm
    · rw [← hs, ← hs'] at hij
      exact (hne (D.tinj e he e' he' (s.injective hij))).elim
  refine ⟨fun e ↦ if e ∈ L then 2 else if p (t e) = true then 0 else 1, ?_⟩
  intro e e' hne i j hij
  by_cases he : e ∈ L <;> by_cases he' : e' ∈ L
  · exact (hne (hLL e he e' he' i j hij)).elim
  · simp only [he, he', ↓reduceIte]
    split_ifs <;> decide
  · simp only [he, he', ↓reduceIte]
    split_ifs <;> decide
  · have h1 := hFF e (Finset.mem_compl.2 he) e' (Finset.mem_compl.2 he') hne i j hij
    simp only [he, he', ↓reduceIte]
    cases h2 : p (t e) <;> cases h3 : p (t e') <;> simp_all

/-- In a cubic graph without a proper colouring of its edges by three colours every 2-factor has
at least two odd circuits. -/
theorem two_le_odd (hcub : ∀ v, G.degree v = 3) (hG : ¬ IsColourable G) {L : Finset E}
    (hL : G.IsPerfectMatching L) : 2 ≤ (oddComponents G Lᶜ).card := by
  have h1 := Fact.even_card_oddComps₃ (G := G) Lᶜ fun w ↦ Or.inr (hcub w)
  rw [Fact.oddComps₃_eq _ hcub] at h1
  have h2 : (oddComponents G Lᶜ).card ≠ 0 := fun h ↦
    hG (colourable_of_even hcub hL (Finset.card_eq_zero.1 h))
  obtain ⟨a, ha⟩ := h1
  omega

omit [DecidableEq E] in
/-- The number of vertices missed by a matching. -/
theorem card_missed {M : Finset E} (hM : IsMatching G M) :
    2 * M.card + (missed G M).card = Fintype.card V := by
  have h1 : ∑ w, G.degreeIn M w = 2 * M.card := by
    simp_rw [degreeIn_eq_sum]
    rw [Finset.sum_comm]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq, mul_comm]
  rw [← h1, missed, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have := hM w
  split_ifs <;> omega

/-- If a matching that misses two vertices lies in a 2-factor of a cubic graph without a proper
colouring by three colours, then the 2-factor has two odd circuits, and each of them contains
one missed vertex. -/
theorem two_odd (hcub : ∀ v, G.degree v = 3) (hG : ¬ IsColourable G) {M L : Finset E}
    (hM : IsMatching G M) (hcard : 2 * M.card + 2 = Fintype.card V) (hML : Disjoint M L)
    (hL : G.IsPerfectMatching L) :
    (missed G M).card = 2 ∧ (oddComponents G Lᶜ).card = 2 ∧
      ∀ K ∈ oddComponents G Lᶜ, (K ∩ missed G M).card = 1 := by
  have hm : (missed G M).card = 2 := by
    have := card_missed hM
    omega
  have hsub : M ⊆ Lᶜ := fun e he ↦ Finset.mem_compl.2 (Finset.disjoint_left.1 hML he)
  have h2 := two_le_odd hcub hG hL
  have hpos : ∀ K ∈ oddComponents G Lᶜ, 1 ≤ (K ∩ missed G M).card := by
    intro K hK
    obtain ⟨w, hw, h1⟩ := Iso.exists_degreeIn_ne_one G hsub hK
    refine Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨hw, ?_⟩⟩
    have := hM w
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have hdisj : (oddComponents G Lᶜ : Set (Finset V)).PairwiseDisjoint fun K ↦ K ∩ missed G M := by
    intro K hK K' hK' hne
    refine Finset.disjoint_left.2 fun w hw hw' ↦ hne ?_
    have h3 := (Fact.comp_eq_iff (Finset.mem_filter.1 hK).1 w).2 (Finset.mem_inter.1 hw).1
    have h4 := (Fact.comp_eq_iff (Finset.mem_filter.1 hK').1 w).2 (Finset.mem_inter.1 hw').1
    exact h3.symm.trans h4
  have hsum : ∑ K ∈ oddComponents G Lᶜ, (K ∩ missed G M).card ≤ 2 := by
    rw [← Finset.card_biUnion hdisj, ← hm]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun K _ ↦ Finset.inter_subset_right)
  have hge := Finset.sum_le_sum hpos
  rw [← Finset.card_eq_sum_ones] at hge
  refine ⟨hm, by omega, fun K hK ↦ ?_⟩
  by_contra hne
  have hlt := Finset.sum_lt_sum hpos ⟨K, hK, lt_of_le_of_ne (hpos K hK) (Ne.symm hne)⟩
  rw [← Finset.card_eq_sum_ones] at hlt
  omega

/-- **Corollary 1.5** for the model. -/
theorem modelOddnessStatement (hmatch : ModelMatchingStatement) : ModelOddnessStatement := by
  intro n π hn hG hP
  have hcub : ∀ v, (permGraph π).degree v = 3 := RemovableCircuits.Path.degree_perm
  refine ⟨?_, fun L hL ↦ two_le_odd hcub hG hL,
    fun M L c hM hcard _ hML hL ↦ two_odd hcub hG hM hcard hML hL⟩
  obtain ⟨M, L, c, hM, hcard, -, hML, hL⟩ := hmatch n π hn hP
  refine ⟨L, hL, (two_odd hcub hG hM ?_ hML hL).2.1⟩
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

end Oddness
end FrankPermutation
end GraphPuzzles
