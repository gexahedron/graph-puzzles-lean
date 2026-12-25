module

public import GraphPuzzles.PrimitiveSnark.Defs
public import GraphPuzzles.FinGraph.FinGraphIsoColour

@[expose] public section

/-!
# Primitive snarks: the Parity Lemma and invariance under isomorphism

* **Parity Lemma** (Section 2 of the paper): in a colouring of a `k`-pole, every nonzero colour
  occurs on a number of free ends congruent to `k` modulo two; and `|V(M)| ≡ k (mod 2)`.
  Free ends are counted as numbered ends of edges (so an isolated edge contributes its two
  ends).
* The notions of `Defs.lean` are invariant under isomorphisms `FinGraph.Iso`: snarks,
  colourability, connectivity, `2`-connectivity, bridgelessness, girth five, bicriticality,
  irreducibility and primitivity; induced connectivity and cycles of vertex sets transport
  along the vertex map.
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph

section junction
variable {M N P M' G G' : FinGraph} {k : ℕ}

namespace IsoAux

/-- The ends of the edges of `F` are either at vertices or free: `2 |F|` ends in all. -/
theorem sum_endsIn_add_card_freeEnds (M : FinGraph) (F : Finset ℕ) (hF : F ⊆ M.Es) :
    ∑ e ∈ F, M.endsIn M.Vs e + ((freeEnds M).filter fun h ↦ h.1 ∈ F).card = 2 * F.card := by
  have h1 : ((freeEnds M).filter fun h ↦ h.1 ∈ F) =
      (F ×ˢ (univ : Finset (Fin 2))).filter fun h ↦ ¬ M.ends h.1 h.2 ∈ M.Vs := by
    ext ⟨e, i⟩
    simp only [freeEnds, halfEdges, mem_filter, mem_product, mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, h⟩, he⟩
      exact ⟨he, h⟩
    · rintro ⟨he, h⟩
      exact ⟨⟨hF he, h⟩, he⟩
  have h2 : ∑ e ∈ F, M.endsIn M.Vs e =
      ((F ×ˢ (univ : Finset (Fin 2))).filter fun h ↦ M.ends h.1 h.2 ∈ M.Vs).card := by
    rw [card_filter, sum_product]
    apply sum_congr rfl
    intro e _
    unfold FinGraph.endsIn
    rw [card_filter]
  rw [h1, h2, card_filter_add_card_filter_not, card_product, card_univ, Fintype.card_fin,
    mul_comm]

end IsoAux

/-- **`|V(M)| ≡ k (mod 2)`** for a `k`-pole `M`: `3 |V| + k = 2 |E|`. -/
theorem card_Vs_mod_two (hM : IsKPole M k) : M.Vs.card % 2 = k % 2 := by
  have h1 : ∑ v ∈ M.Vs, M.degIn M.Es v = 3 * M.Vs.card := by
    have h3 : ∀ v ∈ M.Vs, M.degIn M.Es v = 3 := hM.1
    rw [Finset.sum_congr rfl h3]
    simp [mul_comm]
  rw [sum_degIn_eq] at h1
  have h2 := IsoAux.sum_endsIn_add_card_freeEnds M M.Es (Subset.refl _)
  have h3 : ((freeEnds M).filter fun h ↦ h.1 ∈ M.Es) = freeEnds M := by
    apply filter_true_of_mem
    intro h hh
    simp only [freeEnds, halfEdges, mem_filter, mem_product] at hh
    exact hh.1.1
  rw [h3, hM.2] at h2
  omega

/-- **Parity Lemma.** In a colouring of a `k`-pole, the number of free ends of every nonzero
colour is congruent to `k` modulo two. -/
theorem parity_lemma (hM : IsKPole M k) {c : ℕ → Color} (hc : M.IsColouring c) {κ : Color}
    (hκ : κ ≠ 0) :
    ((freeEnds M).filter fun h ↦ c h.1 = κ).card % 2 = k % 2 := by
  set F := M.Es.filter fun e ↦ c e = κ with hF
  have h1 : ∑ v ∈ M.Vs, M.degIn F v = M.Vs.card := by
    rw [Finset.sum_congr rfl (fun v hv ↦ hc.degIn_color hM.1 hv hκ)]
    simp
  rw [sum_degIn_eq] at h1
  have h2 := IsoAux.sum_endsIn_add_card_freeEnds M F (filter_subset _ _)
  have h3 : ((freeEnds M).filter fun h ↦ h.1 ∈ F) = (freeEnds M).filter fun h ↦ c h.1 = κ := by
    ext h
    simp only [mem_filter, hF, freeEnds, halfEdges, mem_product]
    tauto
  rw [h3] at h2
  have h4 := card_Vs_mod_two hM
  omega

/-- Isomorphic graphs have the same number of vertices. -/
theorem Iso.card_Vs (f : Iso G G') : G.Vs.card = G'.Vs.card := by
  rw [f.Vs_eq_image, f.card_image_fv (Subset.refl _)]

namespace IsoAux

theorem image_pair (f : Iso G G') {x y : ℕ} (hx : x ∈ G'.Vs) (hy : y ∈ G'.Vs) :
    ({f.gv x, f.gv y} : Finset ℕ).image f.fv = {x, y} := by
  rw [image_insert, image_singleton, f.fv_gv x hx, f.fv_gv y hy]

theorem isBicritical (f : Iso G G') (h : G.IsBicritical) : G'.IsBicritical := by
  intro x hx y hy hxy
  have hne : f.gv x ≠ f.gv y := fun h ↦ hxy (by rw [← f.fv_gv x hx, ← f.fv_gv y hy, h])
  have hcol := h _ (f.gv_mem x hx) _ (f.gv_mem y hy) hne
  have hpair : ({f.gv x, f.gv y} : Finset ℕ) ⊆ G.Vs := by
    intro v hv
    rw [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact f.gv_mem x hx
    · exact f.gv_mem y hy
  have := (f.pole (sdiff_subset : G.Vs \ {f.gv x, f.gv y} ⊆ G.Vs)).colourable hcol
  rwa [← f.sdiff_image hpair, image_pair f hx hy] at this

end IsoAux

/-- Bicriticality is invariant under isomorphism. -/
theorem Iso.isBicritical_iff (hG : IsCubicGraph G) (f : Iso G G') :
    G.IsBicritical ↔ G'.IsBicritical :=
  have _ := hG
  ⟨IsoAux.isBicritical f, IsoAux.isBicritical f.symm⟩

namespace IsoAux

theorem image_fv_subset (f : Iso G G') {X : Finset ℕ} (hX : X ⊆ G.Vs) : X.image f.fv ⊆ G'.Vs := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
  exact f.fv_mem w (hX hw)

theorem image_gv_subset (f : Iso G G') {X : Finset ℕ} (hX : X ⊆ G'.Vs) : X.image f.gv ⊆ G.Vs :=
  image_fv_subset f.symm hX

theorem image_gv_image (f : Iso G G') {X : Finset ℕ} (hX : X ⊆ G'.Vs) :
    (X.image f.gv).image f.fv = X :=
  f.symm.image_symm_image hX

/-- Reversing the numbering of the ends does not change whether they lie on the same side. -/
theorem sw_iff (b : Bool) (P : Fin 2 → Prop) : (P (sw b 0) ↔ P (sw b 1)) ↔ (P 0 ↔ P 1) := by
  have s0 : sw true 0 = 1 := by decide
  have s1 : sw true 1 = 0 := by decide
  cases b
  · exact Iff.rfl
  · rw [s0, s1]
    exact Iff.comm

theorem inducedConnected (f : Iso G G') {X : Finset ℕ} (hX : X ⊆ G.Vs)
    (h : InducedConnected G X) : InducedConnected G' (X.image f.fv) := by
  refine ⟨h.1.image _, fun Y' hY' hne hneq ↦ ?_⟩
  have hY'V : Y' ⊆ G'.Vs := hY'.trans (image_fv_subset f hX)
  have hYY : (Y'.image f.gv).image f.fv = Y' := image_gv_image f hY'V
  have hYX : Y'.image f.gv ⊆ X := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (hY' hw)
    rw [f.gv_fv u (hX hu)]
    exact hu
  have hYV : Y'.image f.gv ⊆ G.Vs := hYX.trans hX
  obtain ⟨e, he, hcross⟩ :=
    h.2 _ hYX (hne.image _) (fun hEq ↦ hneq (by rw [← hYY, hEq]))
  refine ⟨f.fe e, ?_, fun hiff ↦ hcross ?_⟩
  · rw [f.edgesIn_image hX]
    exact mem_image_of_mem _ he
  · have heE := edgesIn_subset X he
    have h0 := f.ends_mem_image_iff hYV heE 0
    have h1 := f.ends_mem_image_iff hYV heE 1
    rw [hYY] at h0 h1
    have key := (sw_iff (f.flip e) (fun i ↦ G'.ends (f.fe e) i ∈ Y')).mpr hiff
    exact h0.symm.trans (key.trans h1)

theorem erase_image (f : Iso G G') {v : ℕ} (hv : v ∈ G'.Vs) :
    (G.Vs.erase (f.gv v)).image f.fv = G'.Vs.erase v := by
  rw [← sdiff_singleton_eq_erase, ← sdiff_singleton_eq_erase,
    ← f.sdiff_image (singleton_subset_iff.mpr (f.gv_mem v hv)), image_singleton, f.fv_gv v hv]

theorem connected (f : Iso G G') (h : Connected G) : Connected G' := by
  have := inducedConnected f (Subset.refl _) h
  rwa [← f.Vs_eq_image] at this

theorem twoConnected (f : Iso G G') (h : TwoConnected G) : TwoConnected G' := by
  refine ⟨connected f h.1, ?_, fun v hv ↦ ?_⟩
  · rw [← Iso.card_Vs f]
    exact h.2.1
  · have := inducedConnected f (erase_subset _ _) (h.2.2 _ (f.gv_mem v hv))
    rwa [erase_image f hv] at this

theorem bridgeless (f : Iso G G') (h : Bridgeless G) : Bridgeless G' := by
  intro X hX
  have := h _ (image_gv_subset f hX)
  rwa [← f.card_bd_image (image_gv_subset f hX), image_gv_image f hX] at this

theorem isCubicGraph (f : Iso G G') (h : IsCubicGraph G) : IsCubicGraph G' :=
  ⟨f.isClosed h.1, f.isCubic h.2⟩

/-- The parallel-edge condition of `IsSimple` does not depend on the numbering of the ends. -/
theorem par_of_sw (b c : Bool) (x y : Fin 2 → ℕ)
    (h : (x (sw b 0) = y (sw c 0) ∧ x (sw b 1) = y (sw c 1)) ∨
      (x (sw b 0) = y (sw c 1) ∧ x (sw b 1) = y (sw c 0))) :
    (x 0 = y 0 ∧ x 1 = y 1) ∨ (x 0 = y 1 ∧ x 1 = y 0) := by
  have s0 : sw true 0 = 1 := by decide
  have s1 : sw true 1 = 0 := by decide
  have f0 : ∀ i, sw false i = i := fun _ ↦ rfl
  cases b <;> cases c <;> simp only [s0, s1, f0] at h <;> tauto

theorem ne_of_sw (b : Bool) (x : Fin 2 → ℕ) (h : x (sw b 0) = x (sw b 1)) : x 0 = x 1 := by
  have s0 : sw true 0 = 1 := by decide
  have s1 : sw true 1 = 0 := by decide
  cases b
  · exact h
  · rw [s0, s1] at h
    exact h.symm

/-- Simplicity transports along isomorphisms of graphs without free ends. -/
theorem isSimple (f : Iso G G') (hG : G.IsClosed) (h : IsSimple G) : IsSimple G' := by
  have hend : ∀ e ∈ G'.Es, ∀ i,
      G'.ends e i = f.fv (G.ends (f.ge e) (sw (f.flip (f.ge e)) i)) := by
    intro e he i
    have := f.map_ends (f.ge e) (f.ge_mem e he) (sw (f.flip (f.ge e)) i)
      (hG _ (f.ge_mem e he) _)
    rw [sw_sw, f.fe_ge e he] at this
    exact this.symm
  have hinj : ∀ e ∈ G'.Es, ∀ e' ∈ G'.Es, ∀ i j, G'.ends e i = G'.ends e' j →
      G.ends (f.ge e) (sw (f.flip (f.ge e)) i) = G.ends (f.ge e') (sw (f.flip (f.ge e')) j) := by
    intro e he e' he' i j hij
    rw [hend e he, hend e' he'] at hij
    exact f.fv_inj (hG _ (f.ge_mem e he) _) (hG _ (f.ge_mem e' he') _) hij
  refine ⟨fun e he hloop ↦ h.1 _ (f.ge_mem e he) ?_, fun e he e' he' hne hpar ↦ ?_⟩
  · exact ne_of_sw (f.flip (f.ge e)) (G.ends (f.ge e)) (hinj e he e he 0 1 hloop)
  · have hne' : f.ge e ≠ f.ge e' := fun heq ↦ hne (by rw [← f.fe_ge e he, heq, f.fe_ge e' he'])
    refine h.2 _ (f.ge_mem e he) _ (f.ge_mem e' he') hne' ?_
    refine par_of_sw (f.flip (f.ge e)) (f.flip (f.ge e')) (G.ends (f.ge e)) (G.ends (f.ge e')) ?_
    rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨hinj e he e' he' 0 0 h0, hinj e he e' he' 1 1 h1⟩
    · exact Or.inr ⟨hinj e he e' he' 0 1 h0, hinj e he e' he' 1 0 h1⟩

theorem isJunctionOf (f : Iso G G') {M N : FinGraph} (h : IsJunctionOf G M N) :
    IsJunctionOf G' M N := by
  obtain ⟨σ, ⟨φ⟩⟩ := h
  exact ⟨σ, ⟨f.symm.trans φ⟩⟩

theorem isReduction (f : Iso G G') {R : FinGraph} (h : IsReduction G R) : IsReduction G' R := by
  obtain ⟨k, M, N, hM, hN, hJ, hnc, σ', hR⟩ := h
  exact ⟨k, M, N, hM, hN, isJunctionOf f hJ, hnc, σ', hR⟩

theorem irreducible (f : Iso G G') (h : Irreducible G) : Irreducible G' := by
  intro R hR
  rw [← Iso.card_Vs f]
  exact h R (isReduction f.symm hR)

/-- A decomposition of `G` is a decomposition of every graph isomorphic to `G`, with the same
parts, complements and factors. -/
def transportDecomp (f : Iso G G') (D : Decomposition G) : Decomposition G' where
  k := D.k
  M := D.M
  N := D.N
  M' := D.M'
  N' := D.N'
  σ := D.σ
  σ₁ := D.σ₁
  σ₂ := D.σ₂
  pole_M := D.pole_M
  pole_N := D.pole_N
  pole_M' := D.pole_M'
  pole_N' := D.pole_N'
  iso := D.iso.map fun φ ↦ f.symm.trans φ
  col_M := D.col_M
  col_N := D.col_N
  col_M' := D.col_M'
  col_N' := D.col_N'
  snark₁ := D.snark₁
  snark₂ := D.snark₂
  card₁ := by rw [← Iso.card_Vs f]; exact D.card₁
  card₂ := by rw [← Iso.card_Vs f]; exact D.card₂

theorem primitive (f : Iso G G') (h : Primitive G) : Primitive G' := by
  refine ⟨irreducible f h.1, fun D hD ↦ h.2 (transportDecomp f.symm D) ?_⟩
  obtain ⟨⟨h1, h2⟩, hadm⟩ := hD
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show D.factor₁.Vs.card < G.Vs.card
    rw [Iso.card_Vs f]
    exact h1
  · show D.factor₂.Vs.card < G.Vs.card
    rw [Iso.card_Vs f]
    exact h2
  · rcases hadm with hb | hnt
    · exact Or.inl hb
    · exact Or.inr fun ht ↦ hnt (twoConnected f ht)

end IsoAux

theorem Iso.isSnark_iff (f : Iso G G') : IsSnark G ↔ IsSnark G' :=
  ⟨fun h ↦ ⟨IsoAux.isCubicGraph f h.1, fun hc ↦ h.2 (f.symm.colourable hc)⟩,
    fun h ↦ ⟨IsoAux.isCubicGraph f.symm h.1, fun hc ↦ h.2 (f.colourable hc)⟩⟩

theorem Iso.colourable_iff (f : Iso G G') : G.Colourable ↔ G'.Colourable :=
  ⟨f.colourable, f.symm.colourable⟩

theorem Iso.twoConnected_iff (f : Iso G G') : TwoConnected G ↔ TwoConnected G' :=
  ⟨IsoAux.twoConnected f, IsoAux.twoConnected f.symm⟩

theorem Iso.connected_iff (f : Iso G G') : Connected G ↔ Connected G' :=
  ⟨IsoAux.connected f, IsoAux.connected f.symm⟩

/-- Simplicity is invariant under isomorphisms of graphs without free ends.  (Without that
hypothesis it is not: an isomorphism only sees the ends at vertices, see
`Iso.isSimple_iff_counterexample`.) -/
theorem Iso.isSimple_iff_of_isClosed (hG : G.IsClosed) (f : Iso G G') :
    IsSimple G ↔ IsSimple G' :=
  ⟨IsoAux.isSimple f hG, IsoAux.isSimple f.symm (f.isClosed hG)⟩

/-- The contract statement `Iso.isSimple_iff` without a closedness hypothesis is false: an
isolated edge whose two free ends carry different labels is isomorphic to one whose free ends
carry the same label, and only the second is a "loop" for `IsSimple`. -/
theorem Iso.isSimple_iff_counterexample :
    ¬ ∀ (G G' : FinGraph), Iso G G' → (IsSimple G ↔ IsSimple G') := by
  intro hall
  let G₁ : FinGraph := ⟨∅, {0}, fun _ i ↦ i.val⟩
  let G₂ : FinGraph := ⟨∅, {0}, fun _ _ ↦ 0⟩
  let φ : Iso G₁ G₂ :=
    { fv := id, gv := id, fe := id, ge := id, flip := fun _ ↦ false
      fv_mem := fun _ h ↦ absurd h (Finset.notMem_empty _)
      gv_mem := fun _ h ↦ absurd h (Finset.notMem_empty _)
      gv_fv := fun _ _ ↦ rfl
      fv_gv := fun _ _ ↦ rfl
      fe_mem := fun _ h ↦ h
      ge_mem := fun _ h ↦ h
      ge_fe := fun _ _ ↦ rfl
      fe_ge := fun _ _ ↦ rfl
      ends_iff := fun _ _ _ ↦ iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _)
      map_ends := fun _ _ _ h ↦ absurd h (Finset.notMem_empty _) }
  have h₁ : IsSimple G₁ := by
    refine ⟨fun e _ ↦ by simp [G₁], fun e he e' he' hne ↦ ?_⟩
    simp only [G₁, Finset.mem_singleton] at he he'
    exact absurd (he.trans he'.symm) hne
  have h₂ : ¬ IsSimple G₂ := fun h ↦ h.1 0 (Finset.mem_singleton_self 0) rfl
  exact h₂ ((hall G₁ G₂ φ).mp h₁)

theorem Iso.bridgeless_iff (f : Iso G G') : Bridgeless G ↔ Bridgeless G' :=
  ⟨IsoAux.bridgeless f, IsoAux.bridgeless f.symm⟩

theorem Iso.girth5_iff (f : Iso G G') : G.Girth5 ↔ G'.Girth5 :=
  ⟨f.girth5, f.symm.girth5⟩

theorem Iso.irreducible_iff (f : Iso G G') : Irreducible G ↔ Irreducible G' :=
  ⟨IsoAux.irreducible f, IsoAux.irreducible f.symm⟩

theorem Iso.primitive_iff (f : Iso G G') : Primitive G ↔ Primitive G' :=
  ⟨IsoAux.primitive f, IsoAux.primitive f.symm⟩

theorem Iso.inducedConnected_image (hG : IsCubicGraph G) (f : Iso G G') {X : Finset ℕ}
    (hX : X ⊆ G.Vs) : InducedConnected G X ↔ InducedConnected G' (X.image f.fv) := by
  have _ := hG
  refine ⟨IsoAux.inducedConnected f hX, fun h ↦ ?_⟩
  have := IsoAux.inducedConnected f.symm (IsoAux.image_fv_subset f hX) h
  rwa [f.image_symm_image hX] at this

theorem Iso.hasCycle_image (hG : IsCubicGraph G) (f : Iso G G') {X : Finset ℕ} (hX : X ⊆ G.Vs) :
    G.HasCycle X ↔ G'.HasCycle (X.image f.fv) :=
  have _ := hG
  (f.hasCycle_image_iff hX).symm

theorem Iso.image_sdiff (f : Iso G G') {X : Finset ℕ} (hX : X ⊆ G.Vs) :
    (G.Vs \ X).image f.fv = G'.Vs \ X.image f.fv :=
  (f.sdiff_image hX).symm

end junction

end PrimitiveSnark
end GraphPuzzles
