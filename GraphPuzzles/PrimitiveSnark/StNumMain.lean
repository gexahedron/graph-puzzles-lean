module

public import GraphPuzzles.PrimitiveSnark.StNumBasic

@[expose] public section

/-!
# st-numberings and Lemma 4.2

* `exists_stNumbering`: the st-numbering theorem of Lempel, Even and Cederbaum (1967) for a
  `2`-connected graph and an edge `st` with `s ≠ t` (proved in `StNumBasic.lean` by ear
  insertion; the edge `st` itself is not needed, only `s ≠ t`).
* `lemma_4_2` (Lemma 4.2 of *Graph Puzzles IV.5*): a `2`-connected cubic graph with `2s`
  vertices has a partition into two sets of `s` vertices, each inducing a connected subgraph.
  As in the paper, take the first `s` vertices of an st-numbering: from every vertex of the
  first half a path with decreasing numbers leads to `s`, and from every vertex of the second
  half a path with increasing numbers leads to `t`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph StNumAux

/-- **The st-numbering theorem** (Lempel, Even and Cederbaum 1967). -/
theorem exists_stNumbering {G : FinGraph} (hG : G.IsClosed) (h2 : TwoConnected G) {e : ℕ}
    (he : e ∈ G.Es) (hne : G.ends e 0 ≠ G.ends e 1) :
    ∃ ord : ℕ → ℕ, Set.InjOn ord G.Vs ∧ (∀ v ∈ G.Vs, ord v < G.Vs.card) ∧
      ord (G.ends e 0) = 0 ∧ ord (G.ends e 1) = G.Vs.card - 1 ∧
      ∀ v ∈ G.Vs, v ≠ G.ends e 0 → v ≠ G.ends e 1 →
        (∃ f ∈ G.Es, ∃ i, G.ends f i = v ∧ ord (G.ends f (Fin.rev i)) < ord v) ∧
        (∃ f ∈ G.Es, ∃ i, G.ends f i = v ∧ ord v < ord (G.ends f (Fin.rev i))) := by
  obtain ⟨ord, hP⟩ := exists_partialSt_full h2 (hG e he 0) (hG e he 1) hne
  exact stNumbering_of_partial hP

/-- A `2`-connected graph has an edge with two distinct ends. -/
theorem StNumAux.exists_edge_ne_of_twoConnected {G : FinGraph} (h2 : TwoConnected G) :
    ∃ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1 := by
  have hc : InducedConnected G G.Vs := h2.1
  have h3 := h2.2.1
  obtain ⟨v, hv⟩ : G.Vs.Nonempty := card_pos.1 (by omega)
  have hne : ({v} : Finset ℕ) ≠ G.Vs := by
    intro h
    rw [← h, card_singleton] at h3
    omega
  obtain ⟨e, he, hlr⟩ := hc.2 {v} (singleton_subset_iff.2 hv) (singleton_nonempty v) hne
  exact ⟨e, (mem_edgesIn.1 he).1, fun h ↦ hlr (by rw [h])⟩

/-- **Lemma 4.2.** A `2`-connected cubic graph with `2s` vertices has a balanced partition. -/
theorem lemma_4_2 {G : FinGraph} (hG : IsCubicGraph G) (h2 : TwoConnected G) {s : ℕ}
    (hs : G.Vs.card = 2 * s) :
    ∃ X ⊆ G.Vs, X.card = s ∧ InducedConnected G X ∧ InducedConnected G (G.Vs \ X) := by
  classical
  obtain ⟨e, he, hne⟩ := exists_edge_ne_of_twoConnected h2
  obtain ⟨ord, hinj, hlt, h0, h1, hwit⟩ := exists_stNumbering hG.1 h2 he hne
  have hs1 : 1 ≤ s := by have := h2.2.1; omega
  have ha : G.ends e 0 ∈ G.Vs := hG.1 e he 0
  have hb : G.ends e 1 ∈ G.Vs := hG.1 e he 1
  have himage : G.Vs.image ord = range G.Vs.card := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
      exact mem_range.2 (hlt v hv)
    · rw [card_range, card_image_of_injOn hinj]
  refine ⟨G.Vs.filter fun v ↦ ord v < s, filter_subset _ _, ?_, ?_, ?_⟩
  · -- the first half has `s` vertices
    have hXim : (G.Vs.filter fun v ↦ ord v < s).image ord = range s := by
      ext k
      simp only [mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩
        exact hv
      · intro hk
        have : k ∈ G.Vs.image ord := by rw [himage, mem_range]; omega
        obtain ⟨v, hv, rfl⟩ := mem_image.1 this
        exact ⟨v, ⟨hv, hk⟩, rfl⟩
    rw [← card_image_of_injOn (hinj.mono (filter_subset _ _)), hXim, card_range]
  · -- the first half is connected: descend to `G.ends e 0`
    refine inducedConnected_of_descent (fun v ↦ (ord v : ℤ)) (a := G.ends e 0)
      (mem_filter.2 ⟨ha, by omega⟩) ?_
    intro v hv hva
    obtain ⟨hvV, hvs⟩ := mem_filter.1 hv
    have hvb : v ≠ G.ends e 1 := by rintro rfl; omega
    obtain ⟨f, hf, i, hfi, hlt'⟩ := (hwit v hvV hva hvb).1
    refine ⟨G.ends f (Fin.rev i), mem_filter.2 ⟨hG.1 f hf _, by omega⟩, ⟨f, hf, i, hfi, rfl⟩, ?_⟩
    exact_mod_cast hlt'
  · -- the second half is connected: ascend to `G.ends e 1`
    refine inducedConnected_of_descent (fun v ↦ -(ord v : ℤ)) (a := G.ends e 1)
      (mem_sdiff.2 ⟨hb, fun h ↦ by have := (mem_filter.1 h).2; omega⟩) ?_
    intro v hv hvb
    obtain ⟨hvV, hvX⟩ := mem_sdiff.1 hv
    have hvs : ¬ ord v < s := fun h ↦ hvX (mem_filter.2 ⟨hvV, h⟩)
    have hva : v ≠ G.ends e 0 := by rintro rfl; omega
    obtain ⟨f, hf, i, hfi, hlt'⟩ := (hwit v hvV hva hvb).2
    refine ⟨G.ends f (Fin.rev i), mem_sdiff.2 ⟨hG.1 f hf _, fun h ↦ ?_⟩, ⟨f, hf, i, hfi, rfl⟩, ?_⟩
    · have := (mem_filter.1 h).2
      omega
    · rw [neg_lt_neg_iff]
      exact_mod_cast hlt'

end PrimitiveSnark
end GraphPuzzles
