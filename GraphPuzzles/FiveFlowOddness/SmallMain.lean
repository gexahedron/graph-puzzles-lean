module

public import GraphPuzzles.FiveFlowOddness.ForestMain

@[expose] public section

/-!
# A graph with a bad cut has at least ten vertices

* `four_le_terminals`: the sign `b` sums to zero on all vertices and to `±2` on the bad cut, so
  there are at least two terminals on each shore;
* `three_le_comp`: the component of `F` of a terminal of degree two in `F` has three vertices;
* `smallStatement`: components of different terminals are disjoint and at most one terminal is
  isolated in `F`, so there are at least `4 · 3 - 2 = 10` vertices.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Small

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem degreeIn_eq_sum (G : LoopMultigraph V E) (F : Finset E) (w : V) :
    G.degreeIn F w = ∑ e ∈ F, ((if G.endAt e 0 = w then 1 else 0) +
      (if G.endAt e 1 = w then 1 else 0)) := by
  unfold LoopMultigraph.degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _

omit [DecidableEq E] in
theorem degreeIn_le_degree (G : LoopMultigraph V E) (F : Finset E) (w : V) :
    G.degreeIn F w ≤ G.degree w := by
  rw [degreeIn_eq_sum, Forest.degree_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ F)

omit [DecidableEq E] in
/-- In a cubic graph an even edge set has degree zero or two at every vertex. -/
theorem degreeIn_even (G : LoopMultigraph V E) (F : Finset E) (hdeg : ∀ w, G.degree w = 3)
    (hF : G.IsEvenEdgeSet F) (w : V) : G.degreeIn F w = 0 ∨ G.degreeIn F w = 2 := by
  have h1 : ((G.degreeIn F w : ℕ) : ZMod 2) = 0 := by
    rw [degreeIn_eq_sum, ← hF w]
    push_cast
    rfl
  have h2 : 2 ∣ G.degreeIn F w := (ZMod.natCast_eq_zero_iff _ _).mp h1
  have h3 := degreeIn_le_degree G F w
  rw [hdeg w] at h3
  omega

omit [DecidableEq V] [DecidableEq E] in
theorem fconn_symm (G : LoopMultigraph V E) (F : Finset E) {a b : V} (h : FConn G F a b) :
    FConn G F b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨e, he, h⟩ := hbc
    exact Relation.ReflTransGen.head ⟨e, he, h.symm⟩ ih

omit [DecidableEq V] [DecidableEq E] in
/-- The other end of a half-edge is adjacent to its vertex. -/
theorem fadj_rev (G : LoopMultigraph V E) (F : Finset E) {e : E} (he : e ∈ F) (i : Fin 2) :
    FAdj G F (G.endAt e i) (G.endAt e i.rev) := by
  refine ⟨e, he, ?_⟩
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The component of a terminal of degree two in `F` has at least three vertices. -/
theorem three_le_comp (G : LoopMultigraph V E) (F N : Finset E) (hdeg : ∀ w, G.degree w = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hF : G.IsEvenEdgeSet F) (hN : IsFrame G F N)
    (a : V) (ha : G.degreeIn N a = 0) (ha2 : G.degreeIn F a = 2) : 3 ≤ (comp G F a).card := by
  have hrev : ∀ (e : E) (i : Fin 2), G.endAt e i.rev ≠ G.endAt e i := by
    intro e i
    fin_cases i
    · exact (hloop e).symm
    · exact hloop e
  -- no edge of `N` has an end at `a`
  have hNa : ∀ (e : E) (i : Fin 2), G.endAt e i = a → e ∉ N := by
    intro e i hi he
    have := Finset.card_eq_zero.mp ha
    exact Finset.notMem_empty (e, i) (this ▸ by simp [he, hi])
  obtain ⟨⟨e, i⟩, ⟨f, j⟩, hne, hs⟩ := Finset.card_eq_two.mp ha2
  have he : e ∈ F ∧ G.endAt e i = a := by
    have : (e, i) ∈ ({(e, i), (f, j)} : Finset (E × Fin 2)) := by simp
    simpa [← hs] using this
  have hf : f ∈ F ∧ G.endAt f j = a := by
    have : (f, j) ∈ ({(e, i), (f, j)} : Finset (E × Fin 2)) := by simp
    simpa [← hs] using this
  have hef : e ≠ f := by
    rintro rfl
    have h2 : ∀ i j : Fin 2, i ≠ j → j = i.rev := by decide
    have hij : j = i.rev := h2 i j fun h ↦ hne (by rw [h])
    exact hrev e i (by rw [← hij, hf.2, he.2])
  have hae : FConn G F a (G.endAt e i.rev) := by
    have := fadj_rev G F he.1 i
    rw [he.2] at this
    exact Relation.ReflTransGen.single this
  have haf : FConn G F a (G.endAt f j.rev) := by
    have := fadj_rev G F hf.1 j
    rw [hf.2] at this
    exact Relation.ReflTransGen.single this
  have hea : G.endAt e i.rev ≠ a := fun h ↦ hrev e i (h.trans he.2.symm)
  have hfa : G.endAt f j.rev ≠ a := fun h ↦ hrev f j (h.trans hf.2.symm)
  -- the two neighbours are different
  have hw : G.endAt e i.rev ≠ G.endAt f j.rev := by
    intro hw
    refine hea (hN.one _ _ ?_ ha (fconn_symm G F hae))
    by_contra h0
    obtain ⟨⟨g, k⟩, hg⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hg
    have hge : g ≠ e := fun h ↦ hNa e i he.2 (h ▸ hg.1)
    have hgf : g ≠ f := fun h ↦ hNa f j hf.2 (h ▸ hg.1)
    have h3 : 3 ≤ G.degreeIn F (G.endAt e i.rev) := by
      have hc : ({(g, k), (e, i.rev), (f, j.rev)} : Finset (E × Fin 2)).card = 3 :=
        Finset.card_eq_three.mpr ⟨_, _, _, by simp [hge], by simp [hgf], by simp [hef], rfl⟩
      rw [← hc]
      refine Finset.card_le_card ?_
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · simp [hN.sub hg.1, hg.2]
      · simp [he.1]
      · simp [hf.1, hw]
    rcases degreeIn_even G F hdeg hF (G.endAt e i.rev) with h | h <;> omega
  have hc : ({a, G.endAt e i.rev, G.endAt f j.rev} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, hea.symm, hfa.symm, hw, rfl⟩
  rw [← hc]
  refine Finset.card_le_card ?_
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact hae
  · exact haf

/-- A balanced sign with sum `±2` on some vertex set has at least four terminals. -/
theorem four_le_terminals (G : LoopMultigraph V E) (F N : Finset E) (b : V → ℤ) (X : Finset V)
    (hb : IsBalanced G F N b) (hX : |∑ w ∈ X, b w| = 2) : 4 ≤ (terminals G N).card := by
  have h0 : ∑ w, b w = 0 := hb.closed Finset.univ fun e _ h ↦ by simp [Crosses] at h
  have h1 : ∑ w ∈ X, b w + ∑ w ∈ Xᶜ, b w = 0 := by rw [Finset.sum_add_sum_compl, h0]
  have habs : ∀ w, |b w| = if G.degreeIn N w = 0 then 1 else 0 := by
    intro w
    by_cases h : G.degreeIn N w = 0
    · rcases hb.pm w h with h' | h' <;> simp [h, h']
    · simp [h, hb.zero w h]
  have h2 : ∑ w ∈ X, |b w| + ∑ w ∈ Xᶜ, |b w| = ((terminals G N).card : ℤ) := by
    rw [Finset.sum_add_sum_compl, Finset.sum_congr rfl fun w _ ↦ habs w, Finset.sum_boole]
    rfl
  have h3 := Finset.abs_sum_le_sum_abs b X
  have h4 := Finset.abs_sum_le_sum_abs b Xᶜ
  have h5 : |∑ w ∈ Xᶜ, b w| = 2 := by
    rw [← hX, ← abs_neg (∑ w ∈ X, b w)]
    congr 1
    linarith
  have : (4 : ℤ) ≤ (terminals G N).card := by linarith
  exact_mod_cast this

theorem smallStatement : SmallStatement.{u, v} := by
  intro V E _ _ _ _ G F N b X hdeg hloop hF hN hiso _ hb hX
  have h4 := four_le_terminals G F N b X hb hX.two
  have hdisj : (terminals G N : Set V).PairwiseDisjoint (comp G F) := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr fun w hw hw' ↦ hxy ?_
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    refine hN.one x y ?_ ?_ (hw.trans (fconn_symm G F hw'))
    · simpa [terminals] using hx
    · simpa [terminals] using hy
  have hcard : ∑ x ∈ terminals G N, (comp G F x).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hthree : ∀ x ∈ terminals G N,
      3 ≤ (comp G F x).card + 2 * (if G.degreeIn F x = 0 then 1 else 0) := by
    intro x hx
    have hx0 : G.degreeIn N x = 0 := by simpa [terminals] using hx
    rcases degreeIn_even G F hdeg hF x with h | h
    · have : 0 < (comp G F x).card := Finset.card_pos.mpr
        ⟨x, by
          simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Relation.ReflTransGen.refl⟩
      simp only [h, ite_true]
      omega
    · have := three_le_comp G F N hdeg hloop hF hN x hx0 h
      omega
  have hsum := Finset.sum_le_sum hthree
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hi : ∑ x ∈ terminals G N, (if G.degreeIn F x = 0 then 1 else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    refine le_trans ?_ hiso
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  omega

end Small
end FiveFlowOddness
end GraphPuzzles
