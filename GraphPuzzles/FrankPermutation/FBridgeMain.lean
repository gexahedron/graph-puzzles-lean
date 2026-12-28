module

public import GraphPuzzles.FrankPermutation.FBridgeBasic
public import GraphPuzzles.BergeFulkersonPermutation.DisplayOdd

@[expose] public section

/-!
# Isomorphisms and displays

* `pairIsoStatement`, `colourIsoStatement`, `matchingIsoStatement`, `signedIsoStatement`: the
  notions of `GraphPuzzles/Frank/Defs.lean` are carried by an isomorphism.
* `displayModelStatement`: a simple cubic graph with a display is a model `permGraph π`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FBridge

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v u' v'

/-- Frank pairs and Frank covers are carried by an isomorphism. -/
theorem pairIsoStatement : PairIsoStatement.{u, v, u', v'} := by
  intro V E _ _ _ _ V' E' _ _ _ _ G H f
  constructor
  · rintro ⟨o₁, o₂, h₁, h₂, h⟩
    refine ⟨mapOrientation f o₁, mapOrientation f o₂, isStrong_map f h₁, isStrong_map f h₂,
      fun e' ↦ ?_⟩
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    exact (h e).imp (isDeletable_map f) (isDeletable_map f)
  · rintro k ⟨o, hs, h⟩
    refine ⟨fun i ↦ mapOrientation f (o i), fun i ↦ isStrong_map f (hs i), fun e' ↦ ?_⟩
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    obtain ⟨i, hi⟩ := h e
    exact ⟨i, isDeletable_map f hi⟩

/-- Colourability is carried by an isomorphism. -/
theorem colourIsoStatement : ColourIsoStatement.{u, v, u', v'} := by
  intro V E _ _ _ _ V' E' _ _ _ _ G H f ⟨c, hc⟩
  refine ⟨fun e ↦ c (f.symm.edgeEquiv e), fun e e' hne i j hij ↦ ?_⟩
  refine hc _ _ (fun h ↦ hne (f.symm.edgeEquiv.injective h)) (f.symm.endEquiv e i)
    (f.symm.endEquiv e' j) ?_
  rw [← f.symm.map_endAt, ← f.symm.map_endAt, hij]

section Matching

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {V' : Type u'} {E' : Type v'} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

theorem isMatching_map (f : EndpointIso G H) (M : Finset E) :
    IsMatching H (f.mapEdges M) ↔ IsMatching G M := by
  unfold IsMatching
  rw [← f.vertexEquiv.forall_congr_right]
  simp only [f.degreeIn_mapEdges]

theorem isPerfectMatching_map (f : EndpointIso G H) (M : Finset E) :
    H.IsPerfectMatching (f.mapEdges M) ↔ G.IsPerfectMatching M := by
  unfold IsPerfectMatching
  rw [← f.vertexEquiv.forall_congr_right]
  simp only [f.degreeIn_mapEdges]

omit [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E'] in
theorem isBipartition_map (f : EndpointIso G H) (M : Finset E) (c : V → Bool) :
    IsBipartition H (f.mapEdges M) (c ∘ f.vertexEquiv.symm) ↔ IsBipartition G M c := by
  unfold IsBipartition
  rw [← f.edgeEquiv.forall_congr_right]
  refine forall_congr' fun e ↦ ?_
  rw [f.mem_mapEdges]
  rcases edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> rw [h0, h1] <;>
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact imp_congr_right fun _ ↦ ne_comm

omit [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E'] in
theorem disjoint_map (f : EndpointIso G H) (M L : Finset E) :
    Disjoint (f.mapEdges M) (f.mapEdges L) ↔ Disjoint M L :=
  Finset.disjoint_map _

end Matching

/-- Matchings, bipartitions and odd components correspond under an isomorphism. -/
theorem matchingIsoStatement : MatchingIsoStatement.{u, v, u', v'} := by
  intro V E _ _ _ _ V' E' _ _ _ _ G H f
  refine ⟨fun M ↦ ⟨isMatching_map f M, Finset.card_map _, ?_, isBipartition_map f M⟩,
    disjoint_map f, fun L ↦ ⟨isPerfectMatching_map f L, ?_, ?_, fun K ↦ ?_⟩⟩
  · ext x
    obtain ⟨x, rfl⟩ := f.vertexEquiv.surjective x
    simp [missed, f.degreeIn_mapEdges]
  · ext e
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e
    rw [Finset.mem_compl, f.mem_mapEdges, f.mem_mapEdges, Finset.mem_compl]
  · rw [oddComponents_map, Finset.card_map]
  · rw [oddComponents_map]
    exact Finset.mem_map' (Finset.mapEmbedding f.vertexEquiv.toEmbedding).toEmbedding

section Signed

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {V' : Type u'} {E' : Type v'} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

theorem isSignedPair_map (f : EndpointIso G H) {M L : Finset E} {c : V → Bool} {F U : E → ℤ}
    (h : IsSignedPair G M L c F U) :
    IsSignedPair H (f.mapEdges M) (f.mapEdges L) (c ∘ f.vertexEquiv.symm) (mapSigned f F)
      (mapSigned f U) := by
  obtain ⟨hM, hcard, hc, hd, hL, hF0, hF1, hFd, hU0, hUL, hUR⟩ := h
  refine ⟨(isMatching_map f M).mpr hM, ?_, (isBipartition_map f M c).mpr hc,
    (disjoint_map f M L).mpr hd, (isPerfectMatching_map f L).mpr hL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EndpointIso.mapEdges, Finset.card_map, hcard, Fintype.card_congr f.vertexEquiv]
  · intro e'
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    rw [f.mem_mapEdges]
    intro he
    rcases edge_cases f e with ⟨-, -, hw⟩ | ⟨-, -, hw⟩ <;> rw [hw, hF0 e he]
    rfl
  · intro e'
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    rw [f.mem_mapEdges]
    intro he
    have := hF1 e he
    rcases edge_cases f e with ⟨-, -, hw⟩ | ⟨-, -, hw⟩ <;> rw [hw] <;> omega
  · intro x
    obtain ⟨x, rfl⟩ := f.vertexEquiv.surjective x
    rw [divergence_map, hFd]
  · intro e'
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    rw [f.mem_mapEdges]
    intro he
    rcases edge_cases f e with ⟨-, -, hw⟩ | ⟨-, -, hw⟩ <;> rw [hw, hU0 e he]
    rfl
  · intro e'
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    rw [f.mem_mapEdges]
    intro he
    have hne := hc e (Finset.disjoint_right.mp hd he)
    rcases edge_cases f e with ⟨h0, -, hw⟩ | ⟨h0, -, hw⟩ <;> rw [hw, h0, hUL e he] <;>
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    revert hne
    cases c (G.endAt e 0) <;> cases c (G.endAt e 1) <;> simp
  · intro e'
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    rw [f.mem_mapEdges, f.mem_mapEdges]
    intro he he'
    have hne := hc e he
    rcases edge_cases f e with ⟨h0, -, hw⟩ | ⟨h0, -, hw⟩ <;> rw [hw, h0, hUR e he he'] <;>
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    revert hne
    cases c (G.endAt e 0) <;> cases c (G.endAt e 1) <;> simp

omit [DecidableEq V] [DecidableEq V'] in
theorem pathClass_map (f : EndpointIso G H) (M : Finset E) (idx : E → Fin 3) (odd : E → Bool)
    (j : Fin 3) (b : Bool) :
    pathClass (f.mapEdges M) (idx ∘ f.edgeEquiv.symm) (odd ∘ f.edgeEquiv.symm) j b =
      f.mapEdges (pathClass M idx odd j b) := by
  ext e
  obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e
  rw [f.mem_mapEdges]
  simp only [pathClass, Finset.mem_filter, Finset.mem_univ, true_and, f.mem_mapEdges,
    Function.comp_apply, Equiv.symm_apply_apply]

theorem isTheta_map (f : EndpointIso G H) {M : Finset E} {p q : V} {idx : E → Fin 3}
    {odd : E → Bool} {c : V → Bool} (h : IsTheta G M p q idx odd c) :
    IsTheta H (f.mapEdges M) (f.vertexEquiv p) (f.vertexEquiv q) (idx ∘ f.edgeEquiv.symm)
      (odd ∘ f.edgeEquiv.symm) (c ∘ f.vertexEquiv.symm) where
  matching := (isMatching_map f M).mpr h.matching
  card := by
    rw [EndpointIso.mapEdges, Finset.card_map, h.card, Fintype.card_congr f.vertexEquiv]
  bip := (isBipartition_map f M c).mpr h.bip
  ne := fun hpq ↦ h.ne (f.vertexEquiv.injective hpq)
  inner := by
    intro x hp hq
    obtain ⟨x, rfl⟩ := f.vertexEquiv.surjective x
    obtain ⟨i, hi⟩ := h.inner x (fun hx ↦ hp (congrArg _ hx)) fun hx ↦ hq (congrArg _ hx)
    refine ⟨i, fun j b ↦ ?_⟩
    rw [pathClass_map, f.degreeIn_mapEdges, hi]
  ends := by
    intro x hx j b
    obtain ⟨x, rfl⟩ := f.vertexEquiv.surjective x
    rw [pathClass_map, f.degreeIn_mapEdges]
    exact h.ends x (hx.imp (fun h ↦ f.vertexEquiv.injective h) fun h ↦ f.vertexEquiv.injective h)
      j b

end Signed

/-- Admissible signed pairs and theta matchings are carried by an isomorphism. -/
theorem signedIsoStatement : SignedIsoStatement.{u, v, u', v'} := by
  intro V E _ _ _ _ V' E' _ _ _ _ G H f
  constructor
  · rintro ⟨M, L, c, F, U, h, hf, hg⟩
    refine ⟨_, _, _, _, _, isSignedPair_map f h, ?_, ?_⟩
    · rw [mapSigned_f]
      exact cutCondition_map f hf
    · rw [mapSigned_g]
      exact cutCondition_map f hg
  · rintro ⟨M, p, q, idx, odd, c, h⟩
    exact ⟨_, _, _, _, _, _, isTheta_map f h⟩

/-- An isomorphism carries a simple graph to a simple graph. -/
theorem isSimple_map {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    {G : LoopMultigraph V E} {H : LoopMultigraph V' E'} (f : EndpointIso G H)
    (h : G.IsSimple) : H.IsSimple := by
  constructor
  · intro e'
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    have hl := h.loopless e
    rcases edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> rw [h0, h1]
    · exact fun he ↦ hl (f.vertexEquiv.injective he)
    · exact fun he ↦ hl (f.vertexEquiv.injective he).symm
  · intro e' d' hj
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    obtain ⟨d, rfl⟩ := f.edgeEquiv.surjective d'
    refine congrArg _ (h.no_parallel e d ?_)
    unfold LoopMultigraph.Joins at hj ⊢
    rcases edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;>
      rcases edge_cases f d with ⟨k0, k1, -⟩ | ⟨k0, k1, -⟩ <;>
      rw [h0, h1, k0, k1] at hj <;>
      simp only [EmbeddingLike.apply_eq_iff_eq] at hj <;> tauto

/-- With rims of length two the rim edges are parallel. -/
theorem not_isSimple_two (π : Equiv.Perm (Fin 2)) : ¬ (permGraph π).IsSimple := by
  intro h
  have := h.no_parallel (.inl (false, 0)) (.inl (false, 1)) (Or.inr ⟨rfl, rfl⟩)
  simp at this

/-- A simple cubic graph with a display is a model with rims of length at least three. -/
theorem displayModelStatement : DisplayModelStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hs
  obtain ⟨n, π, f, hn, -⟩ := BergeFulkersonPermutation.DisplayOdd.exists_iso D h3 hs.loopless
  refine ⟨n, π, ?_, ⟨f⟩, ?_, fun hP ⟨g⟩ ↦ hP ⟨Bridge.isoTrans f g⟩⟩
  · rcases Nat.lt_or_ge 2 n with h | h
    · exact h
    · obtain rfl : n = 2 := by omega
      exact absurd (isSimple_map f hs) (not_isSimple_two π)
  · rw [Fintype.card_congr f.vertexEquiv, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

end FBridge
end FrankPermutation
end GraphPuzzles
