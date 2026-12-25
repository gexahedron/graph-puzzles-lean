module

public import GraphPuzzles.EvenCycles.Bridge3
public import GraphPuzzles.EvenCycles.SigningProperty

@[expose] public section

/-!
# Theorem 1.1 (`thm:main`) and Corollary 1.2 (`cor:markstrom`)

For a finite connected bridgeless loopless cubic multigraph `G`:

* `lineGraph_hasSignedECD`: every signing of `L(G)` with parity `0` admits an even-cycle
  decomposition (Theorem 2.2 with `M = ∅`, the question of Máčajová and Mazák);
* `thm_main`: `L(G)` is strongly even-cycle decomposable (Theorem 1.1), by the subdivision
  argument of §2 (the direction of the Huynh–King–Oum–Verdian-Rizi equivalence that is used);
* `cor_markstrom`: `L(G)` has an even-cycle decomposition (Corollary 1.2): `L(G)` has
  `3|V(G)| = 2|E(G)|` edges.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Theorem 2.2 with `M = ∅`, for signed multisets. -/
theorem lineGraph_hasECD (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless)
    (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) : HasECD (sgOf (lineGraph G) σ) := by
  by_cases hV : Nonempty V
  · have hs : sgn (Pres.HH (frameOf G hcub hloop) (presOf G hcub σ)) = 0 := by
      rw [HH_presOf, sgn_map_emap, sgOf, sgn_map_sEdgeOf]
      exact hσ
    have h := Pres.thm22 (frameOf G hcub hloop) (presOf G hcub σ) (frameOf_cubic G hcub hloop)
      (frameOf_connected G hcub hloop hcon) (frameOf_bridgeless G hcub hloop hbr)
      (wf_presOf G hcub hloop σ) hs
    rw [HH_presOf] at h
    exact HasECD.of_map Sum.inl_injective h
  · have hV' : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (LEdge G) := ⟨fun q ↦ isEmptyElim (G.endAt (Quot.out q.1).1.1 0)⟩
    have h0 : sgOf (lineGraph G) σ = 0 := by
      simp [sgOf, Finset.univ_eq_empty]
    rw [h0]; exact hasECD_zero

/-- **Theorem 2.2 for `M = ∅`** (answer to Question 1 of Máčajová–Mazák): every signing of
`L(G)` whose values sum to `0` admits a partition of the edges into cycles of parity `0`. -/
theorem lineGraph_hasSignedECD (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless)
    (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) : HasSignedECD (lineGraph G) σ :=
  hasSignedECD_of_hasECD _ σ (lineGraph_loopless G hloop)
    (lineGraph_hasECD G hcub hloop hcon hbr σ hσ)

/-- **Theorem 1.1** (`thm:main`). For every finite connected bridgeless loopless cubic
multigraph `G`, the line graph `L(G)` is strongly even-cycle decomposable. -/
theorem thm_main (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    StronglyEvenCycleDecomposable (lineGraph G) := by
  intro ℓ hℓ hev
  apply hasEvenCycleDecomposition_of_hasECD _
    (subdivide_loopless _ ℓ (lineGraph_loopless G hloop) hℓ)
  apply hasECD_subdivide _ ℓ hℓ
  apply lineGraph_hasECD G hcub hloop hcon hbr
  rw [← Nat.cast_sum]
  exact (ZMod.natCast_eq_zero_iff_even).mpr hev

/-- The handshake identity: `∑ deg = 2 |E|`. -/
theorem sum_degree (G : LoopMultigraph V E) : ∑ v, G.degree v = 2 * Fintype.card E := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (G.vertex))
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at h
  rw [mul_comm, ← h]
  rfl

/-- `L(G)` has `3 |V(G)| = 2 |E(G)|` edges. -/
theorem card_lEdge (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3) :
    Fintype.card (LEdge G) = 2 * Fintype.card E := by
  rw [← Fintype.card_of_bijective (lEdge_bijective G hcub), ← sum_degree G, Fintype.card_prod,
    Fintype.card_fin]
  simp [hcub]

/-- **Corollary 1.2** (`cor:markstrom`, Markström's conjecture). For every finite connected
bridgeless loopless cubic multigraph `G`, the line graph `L(G)` admits an even-cycle
decomposition. -/
theorem cor_markstrom (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    HasEvenCycleDecomposition (lineGraph G) := by
  apply hasEvenCycleDecomposition_of_hasECD _ (lineGraph_loopless G hloop)
  apply lineGraph_hasECD G hcub hloop hcon hbr
  rw [Finset.sum_const, Finset.card_univ, card_lEdge G hcub, nsmul_eq_mul, mul_one]
  push_cast
  rw [show (2 : F₂) = 0 from rfl, zero_mul]

end GraphPuzzles.EvenCycles
