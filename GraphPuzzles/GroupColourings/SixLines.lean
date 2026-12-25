module

public import GraphPuzzles.GroupColourings.StartingData
public import GraphPuzzles.GroupColourings.FourFlow
public import GraphPuzzles.Matching.Fractional.MatchingPolytope
public import GraphPuzzles.Poles.ThreePole

@[expose] public section

/-!
# Fano colourings with at most six lines (Máčajová–Škoviera, MS05 Theorem 1.1)

**Theorem (MS05, Theorem 1.1).** Every bridgeless cubic graph has a Fano colouring that uses
at most six lines.

The proof formalised here is a reconstruction; it has not been checked against the original
paper, which we did not consult beyond its abstract.

1. By Edmonds' perfect matching polytope theorem, the vector `1/3` on every edge is a convex
   combination of perfect matchings; every perfect matching meets every three-edge cut in an
   odd number of edges, so every matching in the combination meets every three-edge cut in
   exactly one edge (`exists_pm_threeCut`).
2. For such a `1`-factor `M` and `F = G − M`, every edge cut of `Q = G/F` is an edge cut of `G`
   formed by edges of `M`, so the loopless part of `Q` has no edge cut of size one or three,
   and it has a nowhere-zero `ℤ₂²`-flow `ψ` by Jaeger's argument (`FourFlow.lean`).
3. The edges `e` of `M` receive the colours `(0, ψ(e))` (loops of `Q` any non-zero value), the
   edges `e⁺(v)` of the oriented circuits of `F` the colours `(1, η(v))`, where
   `η(v) − η(nx⁻¹ v) = ψ(e_v)`; such `η` exists because `ψ` is a flow.  No vertex sees the line
   `ℓ₀` of the points with first coordinate `0`, so at most six lines are used.
-/

namespace GraphPuzzles.GroupColourings

open Equiv Equiv.Perm Finset LoopMultigraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Step 1.** A `1`-factor meeting every three-edge cut in exactly one edge. -/
theorem exists_pm_threeCut (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    ∃ M : Finset E, (∀ v, G.degreeIn M v = 1) ∧
      ∀ X : Finset V, (G.dangling X).card = 3 → (M ∩ G.dangling X).card = 1 := by
  classical
  obtain ⟨C⟩ := exists_matchingCombination_third (H := G) hcubic hb
  have hodd : ∀ M, C.weight M ≠ 0 → ∀ X : Finset V, (G.dangling X).card = 3 →
      (M ∩ G.dangling X).card % 2 = 1 := by
    intro M hM X hX
    have hpm := C.valid M hM
    have h1 := card_mod_two_of_degreeIn_one (K := G) (X := X) (L := M) (fun v _ ↦ hpm v)
    have h2 := sum_degreeIn_mod_two (K := G) X Finset.univ
    rw [Finset.univ_inter, hX, Finset.sum_congr rfl (fun w _ ↦ degreeIn_univ' (H := G) w),
      Finset.sum_congr rfl (fun w _ ↦ hcubic w), Finset.sum_const, smul_eq_mul] at h2
    omega
  have hsum : ∀ X : Finset V, (G.dangling X).card = 3 →
      ∑ M, C.weight M * ((M ∩ G.dangling X).card : ℚ) = 1 := by
    intro X hX
    have hc : ∀ M : Finset E, ((M ∩ G.dangling X).card : ℚ) =
        ∑ e ∈ G.dangling X, matchingVector M e := by
      intro M
      simp only [matchingVector]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [C.marginal]
    rw [Finset.sum_const, hX]
    norm_num
  obtain ⟨M₀, -, hM₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := C.weight) (by rw [C.total]; exact one_ne_zero)
  refine ⟨M₀, C.valid M₀ hM₀, fun X hX ↦ ?_⟩
  have hterm : ∀ M ∈ (Finset.univ : Finset (Finset E)),
      0 ≤ C.weight M * ((M ∩ G.dangling X).card : ℚ) - C.weight M := by
    intro M _
    by_cases hw : C.weight M = 0
    · simp [hw]
    · have h1 : 1 ≤ (M ∩ G.dangling X).card := by
        have := hodd M hw X hX; omega
      have : (1 : ℚ) ≤ (M ∩ G.dangling X).card := by exact_mod_cast h1
      nlinarith [C.nonneg M]
  have hzero : ∑ M, (C.weight M * ((M ∩ G.dangling X).card : ℚ) - C.weight M) = 0 := by
    rw [Finset.sum_sub_distrib, hsum X hX, C.total, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hzero M₀ (Finset.mem_univ _)
  have hpos : (0 : ℚ) < C.weight M₀ := lt_of_le_of_ne (C.nonneg M₀) (Ne.symm hM₀)
  have : ((M₀ ∩ G.dangling X).card : ℚ) = 1 := by
    have : C.weight M₀ * (((M₀ ∩ G.dangling X).card : ℚ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (ne_of_gt hpos)
    · linarith
  exact_mod_cast this

/-! ### Step 2: the quotient graph -/

/-- The edges of `Q = G/F` that are not loops. -/
def QEdge (G : LoopMultigraph V E) (M : Finset E) : Type _ :=
  {e : E // e ∈ M ∧ qEnds G M e 0 ≠ qEnds G M e 1}

noncomputable instance (G : LoopMultigraph V E) (M : Finset E) : Fintype (QEdge G M) := by
  unfold QEdge; infer_instance

noncomputable instance (G : LoopMultigraph V E) (M : Finset E) : DecidableEq (QEdge G M) := by
  unfold QEdge; infer_instance

/-- The quotient graph `Q = G/F` with its loops removed. -/
noncomputable def quotientGraph (G : LoopMultigraph V E) (M : Finset E) :
    CDCLean.FiniteGraph (Circ G M) (QEdge G M) where
  endAt e i := qEnds G M e.1 i
  loopless e := e.2.2

/-- An edge of `G` outside `M` lies in one circuit of `F`. -/
theorem qEnds_eq_of_notMem (G : LoopMultigraph V E) (M : Finset E) {e : E} (he : e ∉ M) :
    qEnds G M e 0 = qEnds G M e 1 :=
  Quot.sound ⟨e, he, rfl, rfl⟩

/-- The vertices of `G` on the circuits in `S`. -/
noncomputable def pull (G : LoopMultigraph V E) (M : Finset E) (S : Finset (Circ G M)) :
    Finset V :=
  Finset.univ.filter fun v ↦ circ G M v ∈ S

/-- The edge cuts of `Q` are edge cuts of `G`. -/
theorem card_cut_quotientGraph (G : LoopMultigraph V E) (M : Finset E)
    (S : Finset (Circ G M)) :
    ((quotientGraph G M).cut S).card = (G.dangling (pull G M S)).card := by
  classical
  have hmem : ∀ e : E, e ∈ G.dangling (pull G M S) ↔
      ¬ (qEnds G M e 0 ∈ S ↔ qEnds G M e 1 ∈ S) := by
    intro e
    simp [mem_dangling, pull, qEnds]
  apply Finset.card_bij (fun e _ ↦ e.1)
  · intro e he
    rw [hmem]
    have := (Finset.mem_filter.mp he).2
    simp only [CDCLean.FiniteGraph.Crosses, quotientGraph] at this
    intro h; exact this (propext h)
  · intro e _ f _ h; exact Subtype.ext h
  · intro f hf
    rw [hmem] at hf
    have hfM : f ∈ M := by
      by_contra hfM
      exact hf (by rw [qEnds_eq_of_notMem G M hfM])
    have hne : qEnds G M f 0 ≠ qEnds G M f 1 := by
      intro h; exact hf (by rw [h])
    refine ⟨⟨f, hfM, hne⟩, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [CDCLean.FiniteGraph.Crosses, quotientGraph]
    intro h; exact hf (by rw [h])

/-- **Step 2.** `Q` has no edge cut of size one or three. -/
theorem noOddSmallCut_quotientGraph (G : LoopMultigraph V E) (hb : G.IsBridgeless)
    (M : Finset E) (hM3 : ∀ X : Finset V, (G.dangling X).card = 3 → (M ∩ G.dangling X).card = 1) :
    NoOddSmallCut (quotientGraph G M) := by
  classical
  intro S
  rw [card_cut_quotientGraph]
  refine ⟨card_dangling_ne_one hb _, fun h3 ↦ ?_⟩
  have hsub : G.dangling (pull G M S) ⊆ M := by
    intro f hf
    by_contra hfM
    rw [mem_dangling] at hf
    apply hf
    have := qEnds_eq_of_notMem G M hfM
    simp only [qEnds] at this
    simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, this]
  have := hM3 _ h3
  rw [Finset.inter_eq_right.mpr hsub, h3] at this
  exact absurd this (by decide)

/-! ### Step 3: the lift -/

namespace Frame

variable {G : LoopMultigraph V E} {M : Finset E} (Fr : Frame G M)

/-- Sums over the half-edges of `M`, counted at the vertices. -/
theorem sum_halfEdges_eq {A : Type*} [AddCommMonoid A] (S : Finset E) (hS : S ⊆ M)
    (P : V → Prop) [DecidablePred P] (g : E → A) :
    ∑ h ∈ (S ×ˢ (Finset.univ : Finset (Fin 2))).filter (fun h ↦ P (G.endAt h.1 h.2)), g h.1 =
      ∑ v ∈ Finset.univ.filter (fun v ↦ P v ∧ Fr.mE v ∈ S), g (Fr.mE v) := by
  symm
  apply Finset.sum_bij (fun v _ ↦ (Fr.mE v, Fr.mi v))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hv.2, by rw [Fr.mE_end]; exact hv.1⟩
  · intro v _ w _ h
    simp only [Prod.mk.injEq] at h
    rw [← Fr.mE_end v, ← Fr.mE_end w, h.1, h.2]
  · rintro ⟨e, i⟩ hh
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hh
    obtain ⟨h1, h2⟩ := Fr.mE_unique e (hS hh.1) i
    refine ⟨G.endAt e i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hh.2, by rw [h1]; exact hh.1⟩
    · simp only [h1, h2]
  · intro v _; rfl

end Frame

/-- The values of a flow of `Q` on the edges of `M`; loops get the value `kleinUnit`. -/
noncomputable def flowOnM (G : LoopMultigraph V E) (M : Finset E) (ψ : QEdge G M → Klein)
    (e : E) : Klein :=
  if h : e ∈ M ∧ qEnds G M e 0 ≠ qEnds G M e 1 then ψ ⟨e, h⟩ else kleinUnit

/-- A flow of `Q` sums to zero over the edges of `M` at the vertices of every circuit. -/
theorem sum_flowOnM (G : LoopMultigraph V E) (M : Finset E) (Fr : Frame G M)
    (ψ : (quotientGraph G M).NowhereZeroFlow Klein) (C : Circ G M) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C), flowOnM G M ψ.val (Fr.mE v) = 0 := by
  classical
  have h2 : ∀ x : Klein, x + x = 0 := klein_add_self_eq_zero
  have hneg : ∀ x : Klein, -x = x := klein_neg_eq_self
  have hb := Fr.sum_halfEdges_eq M (subset_refl _) (fun v ↦ circ G M v = C)
    (flowOnM G M ψ.val)
  have hfilt : (Finset.univ.filter fun v ↦ circ G M v = C ∧ Fr.mE v ∈ M) =
      Finset.univ.filter fun v ↦ circ G M v = C := by
    ext v; simp [Fr.mE_mem v]
  rw [hfilt] at hb
  rw [← hb, Finset.sum_filter, Finset.sum_product]
  let P : E → Prop := fun e ↦ e ∈ M ∧ qEnds G M e 0 ≠ qEnds G M e 1
  rw [← Finset.sum_filter_add_sum_filter_not M P]
  -- loops of `Q` contribute twice
  have hloops : ∑ e ∈ M.filter (fun e ↦ ¬ P e), ∑ i : Fin 2,
      (if circ G M (G.endAt e i) = C then flowOnM G M ψ.val e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨heM, hnP⟩ := Finset.mem_filter.mp he
    have hl : qEnds G M e 0 = qEnds G M e 1 := by
      by_contra hl; exact hnP ⟨heM, hl⟩
    simp only [qEnds] at hl
    rw [Fin.sum_univ_two, ← hl]
    split_ifs <;> simp [h2]
  rw [hloops, add_zero]
  have hnl : ∑ e ∈ M.filter P, ∑ i : Fin 2,
      (if circ G M (G.endAt e i) = C then flowOnM G M ψ.val e else 0) =
      ∑ e : QEdge G M, ((if (quotientGraph G M).endAt e 0 = C then ψ.val e else 0) +
        (if (quotientGraph G M).endAt e 1 = C then ψ.val e else 0)) := by
    symm
    apply Finset.sum_bij (fun e _ ↦ e.1)
    · intro e _; exact Finset.mem_filter.mpr ⟨e.2.1, e.2⟩
    · intro e _ f _ h; exact Subtype.ext h
    · intro e he
      exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
    · intro e _
      have hd : flowOnM G M ψ.val e.1 = ψ.val e := by
        unfold flowOnM; rw [dite_eq_left e.2]; rfl
      rw [Fin.sum_univ_two, hd]; rfl
  rw [hnl, Finset.sum_add_distrib]
  have hc := ψ.conservation C
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib] at hc
  simp only [hneg] at hc
  convert hc using 2

/-- The colours at a vertex of the lifted colouring. -/
theorem lift_triple : ∀ a d : Klein, d ≠ 0 →
    ProperTriple ((1, (a + d) 0, (a + d) 1) : F8) (1, a 0, a 1) (0, d 0, d 1) := by
  decide

theorem first_one_notMem_fanoLine_zero : ∀ k : Klein, ((1, k 0, k 1) : F8) ∉ fanoLine 0 := by
  decide

/-- **MS05, Theorem 1.1.** Every bridgeless cubic graph has a Fano colouring that uses at most
six lines. -/
theorem exists_fano_six_lines (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : ∃ c : E → F8, IsProperColouring G c ∧ numLines G c ≤ 6 := by
  classical
  obtain ⟨M, hM, hM3⟩ := exists_pm_threeCut G hcubic hb
  obtain ⟨Fr⟩ := exists_frame G hcubic M hM
  obtain ⟨ψ⟩ := kleinFlow_of_noOddSmallCut (quotientGraph G M)
    (noOddSmallCut_quotientGraph G hb M hM3)
  let φ := flowOnM G M ψ.val
  have hφ0 : ∀ e, φ e ≠ 0 := by
    intro e
    simp only [φ, flowOnM]
    split
    · exact ψ.nowhereZero _
    · exact kleinUnit_ne_zero
  obtain ⟨η, hη⟩ := exists_potential_perm Fr.nx (circ G M) (fun v w h ↦ Fr.sameCycle_of_circ h)
    (fun v ↦ φ (Fr.mE v)) (sum_flowOnM G M Fr ψ)
  let x : V → F8 := fun v ↦ (1, η v 0, η v 1)
  let y : V → F8 := fun v ↦ (0, φ (Fr.mE v) 0, φ (Fr.mE v) 1)
  have hy : ∀ v, y (Fr.m v) = y v := by intro v; simp only [y, Fr.mE_m]
  have hp : ∀ v, ProperTriple (x v) (x (Fr.nx.symm v)) (y v) := by
    intro v
    have hv : η v = η (Fr.nx.symm v) + φ (Fr.mE v) := by rw [← hη v]; abel
    have := lift_triple (η (Fr.nx.symm v)) (φ (Fr.mE v)) (hφ0 _)
    simp only [x, y]
    rw [hv]
    exact this
  refine ⟨Fr.colouring x y, Fr.isProperColouring_colouring x y hy hp, ?_⟩
  have hnot : ∀ v, colourSet G (Fr.colouring x y) v ≠ fanoLine 0 := by
    intro v h
    have hmem : x v ∈ colourSet G (Fr.colouring x y) v :=
      Finset.mem_image.mpr ⟨Fr.hOut v, Finset.mem_univ _, Fr.colouring_hOut x y v⟩
    rw [h] at hmem
    exact first_one_notMem_fanoLine_zero (η v) hmem
  have hsub : Finset.univ.image (colourSet G (Fr.colouring x y)) ⊆
      (Finset.univ.image fanoLine).erase (fanoLine 0) := by
    intro t ht
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_erase.mpr ⟨hnot v, colourSet_mem_fanoLines G hcubic
      (Fr.isProperColouring_colouring x y hy hp) v⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩),
    card_fanoLines] at this
  exact this

end GraphPuzzles.GroupColourings
