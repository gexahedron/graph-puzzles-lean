module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.RemovableCircuits.TaitMain

@[expose] public section

/-!
# Pfaffian orientations and Tait colourings along isomorphisms

* `pfaffianIsoStatement`: a Pfaffian orientation is carried by an isomorphism.
* `taitIsoStatement`: a Tait colouring is carried back by an isomorphism.
* `taitOfColourableStatement`: a proper colouring of the model is a Tait colouring of its graph.
* `revColourStatement`: reversing the direction of one rim preserves colourability.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Bridge

open LoopMultigraph RemovableCircuits

universe u v u' v'

/-! ### Isomorphisms -/

section Iso

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  {V' : Type u'} {E' : Type v'} [Fintype V'] [Fintype E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

/-- The orientation of `H` that corresponds to the orientation `o` of `G`: the tail of an edge
goes to the tail of its image, whether or not the numbered ends are exchanged. -/
def mapOrientation (f : EndpointIso G H) (o : E → Bool) (e' : E') : Bool :=
  decide (f.endEquiv (f.edgeEquiv.symm e') (if o (f.edgeEquiv.symm e') then 1 else 0) = 1)

theorem end_tail : ∀ (s : Fin 2 ≃ Fin 2) (b : Bool),
    (if decide (s (if b then 1 else 0) = 1) then (1 : Fin 2) else 0) = s (if b then 1 else 0) := by
  decide

theorem end_head : ∀ (s : Fin 2 ≃ Fin 2) (b : Bool),
    (if decide (s (if b then 1 else 0) = 1) then (0 : Fin 2) else 1) = s (if b then 0 else 1) := by
  decide

theorem endAt_symm (f : EndpointIso G H) (e' : E') (i : Fin 2) :
    f.vertexEquiv.symm (H.endAt e' (f.endEquiv (f.edgeEquiv.symm e') i)) =
      G.endAt (f.edgeEquiv.symm e') i := by
  rw [Equiv.symm_apply_eq, f.map_endAt, Equiv.apply_symm_apply]

theorem tail_symm (f : EndpointIso G H) (o : E → Bool) (e' : E') :
    f.vertexEquiv.symm (tail H (mapOrientation f o) e') = tail G o (f.edgeEquiv.symm e') := by
  unfold tail mapOrientation
  rw [end_tail, endAt_symm]

theorem head_symm (f : EndpointIso G H) (o : E → Bool) (e' : E') :
    f.vertexEquiv.symm (head H (mapOrientation f o) e') = head G o (f.edgeEquiv.symm e') := by
  unfold head mapOrientation
  rw [end_head, endAt_symm]

/-- A listing of a matching of `H` gives a listing of the corresponding matching of `G`. -/
theorem listing_symm (f : EndpointIso G H) (o : E → Bool) (M : Finset E') {N : ℕ}
    (τ : Fin (2 * N) ≃ V') (h : IsMatchingListing H (mapOrientation f o) M τ) :
    IsMatchingListing G o (f.symm.mapEdges M) (τ.trans f.vertexEquiv.symm) := by
  intro k
  obtain ⟨e', he', h0, h1⟩ := h k
  refine ⟨f.edgeEquiv.symm e', (f.symm.mem_mapEdges M e').mpr he', ?_, ?_⟩
  · rw [Equiv.trans_apply, h0, tail_symm]
  · rw [Equiv.trans_apply, h1, head_symm]

theorem matching_symm [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
    (f : EndpointIso G H) (M : Finset E') (h : H.IsPerfectMatching M) :
    G.IsPerfectMatching (f.symm.mapEdges M) := by
  intro v
  have := f.symm.degreeIn_mapEdges M (f.vertexEquiv v)
  rw [show f.symm.vertexEquiv (f.vertexEquiv v) = v from f.vertexEquiv.symm_apply_apply v] at this
  rw [this]
  exact h _

end Iso

/-- **A Pfaffian orientation is carried by an isomorphism.** -/
theorem pfaffianIsoStatement : PfaffianIsoStatement.{u, v, u', v'} := by
  intro V E _ _ _ _ V' E' _ _ _ _ G H f ⟨o, N, ν, h⟩
  refine ⟨mapOrientation f o, N, f.vertexEquiv.symm.trans ν, fun M M' τ τ' hM hM' hτ hτ' ↦ ?_⟩
  exact h _ _ _ _ (matching_symm f M hM) (matching_symm f M' hM')
    (listing_symm f o M τ hτ) (listing_symm f o M' τ' hτ')

/-- **A Tait colouring is carried back by an isomorphism.** -/
theorem taitIsoStatement : TaitIsoStatement.{u, v, u', v'} := by
  intro V E _ _ _ _ V' E' _ _ _ _ G H f ⟨c, hc⟩
  refine ⟨fun e ↦ c (f.edgeEquiv e), fun e e' hne i j hij ↦ ?_⟩
  refine hc _ _ (fun h ↦ hne (f.edgeEquiv.injective h)) (f.endEquiv e i) (f.endEquiv e' j) ?_
  rw [← f.map_endAt, ← f.map_endAt, hij]

/-! ### The model -/

variable {n : ℕ}

/-- The edges at a vertex of the model. -/
theorem edge_at (π : Equiv.Perm (Fin n)) (x : Bool × Fin n) (e : PermEdge n) (i : Fin 2)
    (h : (permGraph π).endAt e i = x) :
    e = Sum.inl x ∨ e = Sum.inl (x.1, (finRotate n).symm x.2) ∨ e = Sum.inr (lab π x) := by
  subst h
  rcases e with ⟨b, j⟩ | j <;> fin_cases i
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ?_)
    change Sum.inl (b, j) = Sum.inl (b, (finRotate n).symm (finRotate n j))
    rw [Equiv.symm_apply_apply]
  · exact Or.inr (Or.inr rfl)
  · refine Or.inr (Or.inr ?_)
    change Sum.inr j = Sum.inr (π.symm (π j))
    rw [Equiv.symm_apply_apply]

/-- **A proper colouring of the model is a Tait colouring of its graph.** -/
theorem taitOfColourableStatement : TaitOfColourableStatement := by
  rintro n π - ⟨col, h⟩
  refine ⟨col, fun e e' hne i j hij ↦ ?_⟩
  have h1 := edge_at π _ e i rfl
  have h2 := edge_at π _ e' j hij.symm
  generalize (permGraph π).endAt e i = x at h1 h2
  have a := h.rim x
  have b := h.out x
  have c := h.into x
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | assumption
    | exact Ne.symm ‹_›

theorem rotate_rev_rotate (i : Fin n) : finRotate n (Fin.rev (finRotate n i)) = Fin.rev i := by
  have hi := i.isLt
  apply Fin.ext
  simp only [Tait.rotate_val, Fin.val_rev]
  split_ifs <;> omega

theorem symm_rev (i : Fin n) : (finRotate n).symm (Fin.rev i) = Fin.rev (finRotate n i) := by
  rw [Equiv.symm_apply_eq, rotate_rev_rotate]

/-- The colouring after the reversal of the rim `b`; the spoke `j` gets the colour of `σ j`. -/
def revCol (b : Bool) (σ : Fin n → Fin n) (col : PermEdge n → Fin 3) : PermEdge n → Fin 3 :=
  Sum.elim (fun x ↦ if x.1 = b then col (Sum.inl (x.1, Fin.rev (finRotate n x.2)))
    else col (Sum.inl x)) fun j ↦ col (Sum.inr (σ j))

/-- Reversal of one rim, for two arrangements whose labels correspond by `σ`. -/
theorem revCol_isColouring {π ρ : Equiv.Perm (Fin n)} (b : Bool) (σ : Fin n → Fin n)
    (hb : ∀ i, σ (lab π (b, i)) = lab ρ (b, Fin.rev i))
    (hb' : ∀ c i, c ≠ b → σ (lab π (c, i)) = lab ρ (c, i))
    {col : PermEdge n → Fin 3} (h : Tait.IsColouring ρ col) :
    Tait.IsColouring π (revCol b σ col) := by
  refine Tait.isColouring_of ?_
  rintro ⟨c, i⟩
  by_cases hc : c = b
  · subst hc
    simp only [revCol, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, hb]
    refine ⟨?_, ?_, ?_⟩
    · have := h.rim (c, Fin.rev (finRotate n i))
      rw [symm_rev] at this
      exact this.symm
    · have := h.into (c, Fin.rev i)
      rwa [symm_rev] at this
    · exact h.out (c, Fin.rev (finRotate n i))
  · simp only [revCol, Sum.elim_inl, Sum.elim_inr, hc, ↓reduceIte, hb' c _ hc]
    refine ⟨?_, h.out (c, i), ?_⟩
    · have := h.rim (c, finRotate n i)
      rwa [Equiv.symm_apply_apply] at this
    · have := h.into (c, finRotate n i)
      rwa [Equiv.symm_apply_apply] at this

/-- **Reversing the direction of one rim does not change the graph.** -/
theorem revColourStatement : RevColourStatement := by
  intro n π _
  constructor
  · rintro ⟨col, h⟩
    refine ⟨_, revCol_isColouring false Fin.rev ?_ ?_ h⟩
    · intro i
      simp [lab]
    · intro c i hc
      cases c
      · exact absurd rfl hc
      · simp [lab, Equiv.Perm.mul_def]
  · rintro ⟨col, h⟩
    refine ⟨_, revCol_isColouring true id ?_ ?_ h⟩
    · intro i
      simp [lab, Equiv.Perm.mul_def]
    · intro c i hc
      cases c
      · simp [lab]
      · exact absurd rfl hc

end Bridge
end PfaffianPermutation
end GraphPuzzles
