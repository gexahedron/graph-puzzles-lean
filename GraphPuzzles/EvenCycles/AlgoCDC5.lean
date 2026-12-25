module

public import GraphPuzzles.EvenCycles.AlgoCDC4
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Lemma 7.2, step (iv), the mathematics: components of even sets in a cubic graph

In a loopless cubic graph every vertex of an even edge set `S` has degree `0` or `2`, so the
component of `S` containing an edge `e` is an ordinary circuit: nonempty, edge-connected and
`2`-regular on its support (`circuit_of_component`). The component is described by its
membership: the edges of `S` whose first end is reachable in `S` from the first end of `e`.
-/

namespace GraphPuzzles.EvenCycles.Algo

open CDCLean GraphPuzzles

open scoped BigOperators

variable {n m : ℕ}

section Component

variable (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)

theorem toFG_endAt (e : Fin m) (j : Fin 2) : (toFG K hloop).endAt e j = K.endAt e j := rfl

/-- An edge of `S` with an end at a vertex reachable from `u` has its first end reachable. -/
theorem reach_end0 {S : Finset (Fin m)} {u w : Fin n} {g : Fin m} (hg : g ∈ S) {j : Fin 2}
    (hj : K.endAt g j = w) (hw : (toFG K hloop).ReachableIn S u w) :
    (toFG K hloop).ReachableIn S u (K.endAt g 0) := by
  fin_cases j
  · simpa [← hj] using hw
  · have := reach_of_pair (toFG K hloop) S hg
    rw [toFG_endAt, toFG_endAt] at this
    simp only [Fin.mk_one] at hj
    rw [hj] at this
    exact hw.trans this.symm

/-- The degree in the whole graph is the degree. -/
theorem degreeIn_univ (v : Fin n) : K.degreeIn Finset.univ v = K.degree v := by
  unfold LoopMultigraph.degreeIn LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  rw [Finset.univ_product_univ, Fintype.card_subtype]
  rfl

/-- The degree in `S`, modulo two, is the sum of the incidences. -/
theorem degreeIn_cast (S : Finset (Fin m)) (v : Fin n) :
    ((K.degreeIn S v : ℕ) : CDCLean.F₂) = ∑ e ∈ S, (toFG K hloop).edgeIncidence v e := by
  unfold LoopMultigraph.degreeIn
  rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Nat.cast_sum, Fin.sum_univ_two]
  unfold FiniteGraph.edgeIncidence
  rw [toFG_endAt, toFG_endAt]
  split_ifs <;> simp

/-- **The component of an even set at an edge is an ordinary circuit.** -/
theorem circuit_of_component (hcub : ∀ v, K.degree v = 3) (S C : Finset (Fin m))
    (hS : (toFG K hloop).IsEvenEdgeSet S) (e : Fin m) (he : e ∈ S)
    (hC : ∀ f, f ∈ C ↔ f ∈ S ∧ (toFG K hloop).ReachableIn S (K.endAt e 0) (K.endAt f 0)) :
    C.Nonempty ∧ K.EdgeConnected C ∧
      ∀ v : Fin n, v ∈ K.edgeSupport C → K.degreeIn C v = 2 := by
  set u := K.endAt e 0 with hu
  have heC : e ∈ C := (hC e).2 ⟨he, SimpleGraph.Reachable.refl _⟩
  have hmem : ∀ {w : Fin n} {g : Fin m} (j : Fin 2), g ∈ S → K.endAt g j = w →
      (toFG K hloop).ReachableIn S u w → g ∈ C :=
    fun j hg hj hw => (hC _).2 ⟨hg, reach_end0 K hloop hg hj hw⟩
  refine ⟨⟨e, heC⟩, ?_, ?_⟩
  · -- edge-connectivity, by induction along a route
    refine ⟨e, heC, ?_⟩
    have claim : ∀ w, (toFG K hloop).ReachableIn S u w → ∀ g ∈ S, ∀ j : Fin 2, K.endAt g j = w →
        Relation.ReflTransGen (fun x y : Fin m ↦ x ∈ C ∧ y ∈ C ∧ K.EdgeAdjacent x y) e g := by
      intro w hw
      have hw' := (SimpleGraph.reachable_iff_reflTransGen _ _).1 hw
      induction hw' with
      | refl =>
        intro g hg j hj
        exact Relation.ReflTransGen.single
          ⟨heC, hmem j hg hj (SimpleGraph.Reachable.refl _), ⟨0, j, hj.symm⟩⟩
      | @tail b c hab hbc ih =>
        intro g hg j hj
        have hb : (toFG K hloop).ReachableIn S u b := (SimpleGraph.reachable_iff_reflTransGen _ _).2 hab
        have hc : (toFG K hloop).ReachableIn S u c := hb.trans hbc.reachable
        obtain ⟨-, h, hh, hends⟩ := ((toFG K hloop).supportGraph_adj_iff S b c).1 hbc
        rw [toFG_endAt, toFG_endAt] at hends
        rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact (ih hb h hh 0 h0).tail
            ⟨hmem 0 hh h0 hb, hmem j hg hj hc, ⟨1, j, h1.trans hj.symm⟩⟩
        · exact (ih hb h hh 1 h1).tail
            ⟨hmem 1 hh h1 hb, hmem j hg hj hc, ⟨0, j, h0.trans hj.symm⟩⟩
    intro f hf
    obtain ⟨hfS, hfr⟩ := (hC f).1 hf
    exact claim _ hfr f hfS 0 rfl
  · -- two-regularity
    intro v hv
    simp only [LoopMultigraph.edgeSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨f, hf, i, hfi⟩ := hv
    obtain ⟨hfS, hfr⟩ := (hC f).1 hf
    have hvr : (toFG K hloop).ReachableIn S u v := by
      fin_cases i
      · simpa [← hfi] using hfr
      · have := reach_of_pair (toFG K hloop) S hfS
        rw [toFG_endAt, toFG_endAt] at this
        simp only [Fin.mk_one] at hfi
        rw [hfi] at this
        exact hfr.trans this
    have hdeg : K.degreeIn C v = K.degreeIn S v := by
      unfold LoopMultigraph.degreeIn
      congr 1
      ext ⟨g, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hg, hj⟩; exact ⟨((hC g).1 hg).1, hj⟩
      · rintro ⟨hg, hj⟩; exact ⟨hmem j hg hj hvr, hj⟩
    rw [hdeg]
    have hle : K.degreeIn S v ≤ 3 := by
      rw [← hcub v, ← degreeIn_univ]
      unfold LoopMultigraph.degreeIn
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    have hpos : 1 ≤ K.degreeIn S v := by
      unfold LoopMultigraph.degreeIn
      apply Finset.card_pos.mpr
      exact ⟨(f, i), by simp [hfS, hfi]⟩
    have heven : 2 ∣ K.degreeIn S v := by
      rw [← ZMod.natCast_eq_zero_iff, degreeIn_cast K hloop S v]
      exact hS v
    omega

end Component

end GraphPuzzles.EvenCycles.Algo
