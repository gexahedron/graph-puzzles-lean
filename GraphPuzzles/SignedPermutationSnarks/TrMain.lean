module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import GraphPuzzles.SignedFlowSix.ExtBasic

@[expose] public section

/-!
# Transport of flows, colourings and cyclic connectivity

Flows with contributions in a commutative ring are transported along an isomorphism combined
with a switching by one argument, `transport`; it is applied over `ZMod 5` and over `ℝ`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Tr

open LoopMultigraph SignedFlowSix RemovableCircuits

section Generic

variable {R : Type} [CommRing R]

/-- The factor of a switching at a vertex. -/
def sw (R : Type) [CommRing R] (b : Bool) : R := if b then -1 else 1

theorem sumAtIn_eq (S : SG) (φ : S.E → Fin 2 → R) (v : S.V) :
    sumAtIn S φ v =
      ∑ h : S.E × Fin 2, if S.graph.endAt h.1 h.2 = v then φ h.1 h.2 else 0 := by
  rw [sumAtIn, Finset.sum_filter]

/-- The switched contributions, moved along the isomorphism `F`. -/
def push {S T : SG} (X : S.V → Bool) (F : EndpointIso S.graph T.graph)
    (φ : S.E → Fin 2 → R) (e' : T.E) (i : Fin 2) : R :=
  let h := F.halfEdgeEquiv.symm (e', i)
  sw R (X (S.graph.endAt h.1 h.2)) * φ h.1 h.2

theorem push_apply {S T : SG} (X : S.V → Bool) (F : EndpointIso S.graph T.graph)
    (φ : S.E → Fin 2 → R) (e : S.E) (i : Fin 2) :
    push X F φ (F.edgeEquiv e) (F.endEquiv e i) = sw R (X (S.graph.endAt e i)) * φ e i := by
  have h : F.halfEdgeEquiv.symm (F.edgeEquiv e, F.endEquiv e i) = (e, i) :=
    F.halfEdgeEquiv.symm_apply_apply (e, i)
  simp only [push, h]

theorem sumAtIn_push {S T : SG} (X : S.V → Bool) (F : EndpointIso S.graph T.graph)
    (φ : S.E → Fin 2 → R) (v : S.V) :
    sumAtIn T (push X F φ) (F.vertexEquiv v) = sw R (X v) * sumAtIn S φ v := by
  rw [sumAtIn_eq, sumAtIn_eq, Finset.mul_sum]
  refine (Equiv.sum_comp F.halfEdgeEquiv _).symm.trans (Finset.sum_congr rfl ?_)
  rintro ⟨e, i⟩ -
  change (if T.graph.endAt (F.edgeEquiv e) (F.endEquiv e i) = F.vertexEquiv v then
    push X F φ (F.edgeEquiv e) (F.endEquiv e i) else 0) = _
  rw [push_apply, ← F.map_endAt]
  simp only [F.vertexEquiv.injective.eq_iff]
  by_cases h : S.graph.endAt e i = v
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, mul_zero]

/-- Transport of a flow along an isomorphism and a switching. The value at the end number `0`
of an edge changes at most by its sign. -/
theorem transport {S T : SG} (h : SwitchIso S T) :
    ∃ g : S.E ≃ T.E, ∀ φ : S.E → Fin 2 → R, IsFlowIn S φ →
      ∃ ψ : T.E → Fin 2 → R, IsFlowIn T ψ ∧
        ∀ e, ψ (g e) 0 = φ e 0 ∨ ψ (g e) 0 = -φ e 0 := by
  obtain ⟨X, F', hF⟩ := h
  let F : EndpointIso S.graph T.graph := F'
  have hneg : ∀ e, T.neg (F.edgeEquiv e) =
      xor (S.neg e) (xor (X (S.graph.endAt e 0)) (X (S.graph.endAt e 1))) := hF
  refine ⟨F.edgeEquiv, fun φ hφ ↦ ⟨push X F φ, ⟨fun e' ↦ ?_, fun w ↦ ?_⟩, fun e ↦ ?_⟩⟩
  · obtain ⟨e, rfl⟩ := F.edgeEquiv.surjective e'
    have h0 := push_apply X F φ e 0
    have h1 := push_apply X F φ e 1
    rw [hφ.ends e] at h1
    unfold sgnIn at *
    rw [hneg e]
    rcases Ext.perm_two (F.endEquiv e) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at h0 <;>
      rw [b] at h1 <;> rw [h0, h1] <;>
      cases S.neg e <;> cases X (S.graph.endAt e 0) <;> cases X (S.graph.endAt e 1) <;>
      simp [sw]
  · obtain ⟨v, rfl⟩ := F.vertexEquiv.surjective w
    rw [sumAtIn_push, hφ.vertex, mul_zero]
  · have h0 := push_apply X F φ e 0
    have h1 := push_apply X F φ e 1
    rw [hφ.ends e] at h1
    unfold sgnIn at h1
    rcases Ext.perm_two (F.endEquiv e) with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a] at h0
      rw [h0]
      cases X (S.graph.endAt e 0) <;> simp [sw]
    · rw [b] at h1
      rw [h1]
      cases S.neg e <;> cases X (S.graph.endAt e 1) <;> simp [sw]

end Generic

/-- `SG.IsFlow` is the case `R = ℝ` of `IsFlowIn`. -/
theorem isFlow_iff (S : SG) (φ : S.E → Fin 2 → ℝ) : S.IsFlow φ ↔ IsFlowIn S φ :=
  ⟨fun h ↦ ⟨h.ends, h.vertex⟩, fun h ↦ ⟨h.ends, h.vertex⟩⟩

theorem f5_of_switchIso {S T : SG} (h : SwitchIso S T) (hS : HasF5Flow S) : HasF5Flow T := by
  obtain ⟨g, hg⟩ := transport (R := ZMod 5) h
  obtain ⟨φ, hφ, hne⟩ := hS
  obtain ⟨ψ, hψ, hv⟩ := hg φ hφ
  refine ⟨ψ, hψ, fun e' ↦ ?_⟩
  obtain ⟨e, rfl⟩ := g.surjective e'
  rcases hv e with h | h <;> rw [h]
  · exact hne e
  · exact neg_ne_zero.2 (hne e)

theorem nz_of_switchIso {S T : SG} (h : SwitchIso S T) {k : ℕ} (hS : S.HasNZFlow k) :
    T.HasNZFlow k := by
  obtain ⟨g, hg⟩ := transport (R := ℝ) h
  obtain ⟨hk, φ, hφ, hne⟩ := hS
  obtain ⟨ψ, hψ, hv⟩ := hg φ ((isFlow_iff S φ).1 hφ)
  refine ⟨hk, ψ, (isFlow_iff T ψ).2 hψ, fun e' ↦ ?_⟩
  obtain ⟨e, rfl⟩ := g.surjective e'
  obtain ⟨⟨z, hz⟩, hb⟩ := hne e
  rcases hv e with h | h <;> rw [h]
  · exact ⟨⟨z, hz⟩, hb⟩
  · rw [abs_neg]
    exact ⟨⟨-z, by rw [hz, Int.cast_neg]⟩, hb⟩

theorem circ_of_switchIso {S T : SG} (h : SwitchIso S T) {r : ℝ} (hS : S.HasCircularFlow r) :
    T.HasCircularFlow r := by
  obtain ⟨g, hg⟩ := transport (R := ℝ) h
  obtain ⟨hr, φ, hφ, hne⟩ := hS
  obtain ⟨ψ, hψ, hv⟩ := hg φ ((isFlow_iff S φ).1 hφ)
  refine ⟨hr, ψ, (isFlow_iff T ψ).2 hψ, fun e' ↦ ?_⟩
  obtain ⟨e, rfl⟩ := g.surjective e'
  rcases hv e with h | h <;> rw [h]
  · exact hne e
  · rw [abs_neg]
    exact hne e

/-- Switching-isomorphic signed graphs have the same flows. -/
theorem isoFlowStatement : IsoFlowStatement := fun _ _ h ↦
  ⟨⟨f5_of_switchIso h, f5_of_switchIso (Ext.SwitchIso.symm h)⟩,
    fun _ ↦ ⟨nz_of_switchIso h, nz_of_switchIso (Ext.SwitchIso.symm h)⟩,
    fun _ ↦ ⟨circ_of_switchIso h, circ_of_switchIso (Ext.SwitchIso.symm h)⟩⟩

/-- An integer flow gives a nowhere-zero flow with real contributions. -/
theorem intFlowStatement : IntFlowStatement := by
  rintro S k hk ⟨ψ, hψ, hb⟩
  refine ⟨hk, fun e i ↦ (ψ e i : ℝ), ⟨fun e ↦ ?_, fun v ↦ ?_⟩, fun e ↦ ⟨⟨_, rfl⟩, ?_, ?_⟩⟩
  · rw [hψ.ends e]
    unfold sgnIn SG.sgn
    cases S.neg e <;> simp
  · have h := congrArg (Int.cast : ℤ → ℝ) (hψ.vertex v)
    unfold sumAtIn at h
    unfold SG.sumAt
    rw [Int.cast_sum, Int.cast_zero] at h
    exact h
  · have h : ((1 : ℤ) : ℝ) ≤ ((|ψ e 0| : ℤ) : ℝ) := Int.cast_le.2 (hb e).1
    rwa [Int.cast_one, Int.cast_abs] at h
  · have h : ((|ψ e 0| : ℤ) : ℝ) ≤ (((k : ℤ) - 1 : ℤ) : ℝ) := Int.cast_le.2 (hb e).2
    rwa [Int.cast_abs, Int.cast_sub, Int.cast_one, Int.cast_natCast] at h

/-- **Lemma 2.2.** -/
theorem oneNegativeStatement : OneNegativeStatement := by
  rintro S ⟨e₀, he⟩ ⟨k, -, φ, hφ, hne⟩
  have hsum : ∑ v, S.sumAt φ v = ∑ h : S.E × Fin 2, φ h.1 h.2 :=
    Finset.sum_fiberwise Finset.univ (fun h : S.E × Fin 2 ↦ S.graph.endAt h.1 h.2) _
  rw [Finset.sum_eq_zero fun v _ ↦ hφ.vertex v, Fintype.sum_prod_type] at hsum
  simp only [Fin.sum_univ_two] at hsum
  rw [Finset.sum_eq_single e₀] at hsum
  · have h1 := hφ.ends e₀
    have hn : S.neg e₀ = true := (he e₀).2 rfl
    simp only [SG.sgn, hn, ↓reduceIte] at h1
    have h0 : φ e₀ 0 = 0 := by linarith
    have h2 := (hne e₀).2.1
    rw [h0, abs_zero] at h2
    linarith
  · intro e _ hee
    have hn : S.neg e = false := by
      rw [← Bool.not_eq_true, he e]
      exact hee
    have h1 := hφ.ends e
    simp only [SG.sgn, hn, Bool.false_eq_true, ↓reduceIte] at h1
    linarith
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem colour_of_iso {S T : SG} (F : EndpointIso S.graph T.graph)
    (h : ∃ col, T.IsProperEdgeColouring col) : ∃ col, S.IsProperEdgeColouring col := by
  obtain ⟨col, hc⟩ := h
  refine ⟨fun e ↦ col (F.edgeEquiv e), fun a b hab hv ↦ ?_⟩
  refine hc (F.halfEdgeEquiv a) (F.halfEdgeEquiv b) (F.halfEdgeEquiv.injective.ne hab) ?_
  exact (F.map_endAt a.1 a.2).symm.trans ((congrArg F.vertexEquiv hv).trans
    (F.map_endAt b.1 b.2))

/-- The ends of the edges of a transported circuit are the images of the ends of the edges
of the circuit. -/
theorem ends_ordinaryCircuit {S T : SG} (F : EndpointIso S.graph T.graph)
    (C : S.graph.OrdinaryCircuit) (P : T.V → Prop)
    (h : ∀ e ∈ C.edges, ∀ i, P (F.vertexEquiv (S.graph.endAt e i))) :
    ∀ e ∈ (F.ordinaryCircuit C).edges, ∀ i, P (T.graph.endAt e i) := by
  intro e' he' i
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
  have h1 := h e he ((F.endEquiv e).symm i)
  rw [F.map_endAt, Equiv.apply_symm_apply] at h1
  exact h1

theorem cyc5_of_iso {S T : SG} (F : EndpointIso S.graph T.graph) (hS : IsCyc5 S) :
    IsCyc5 T := by
  rintro X ⟨C, hC⟩ ⟨D, hD⟩
  let Y : Finset S.V := Finset.univ.filter fun v ↦ F.vertexEquiv v ∈ X
  have hY : ∀ v, v ∈ Y ↔ F.vertexEquiv v ∈ X := fun v ↦ by simp [Y]
  have hs : ∀ w, F.vertexEquiv (F.symm.vertexEquiv w) = w := F.vertexEquiv.apply_symm_apply
  have key := hS Y
    ⟨F.symm.ordinaryCircuit C, ends_ordinaryCircuit F.symm C (· ∈ Y) fun e he i ↦ by
      rw [hY, hs]; exact hC e he i⟩
    ⟨F.symm.ordinaryCircuit D, ends_ordinaryCircuit F.symm D (· ∉ Y) fun e he i ↦ by
      rw [hY, hs]; exact hD e he i⟩
  refine key.trans (Finset.card_le_card_of_injOn F.edgeEquiv ?_ F.edgeEquiv.injective.injOn)
  intro e he
  have h0 := F.map_endAt e 0
  have h1 := F.map_endAt e 1
  simp only [cutEdges, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hY,
    h0, h1] at he ⊢
  rcases Ext.perm_two (F.endEquiv e) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at he
  · exact he
  · tauto

/-- Isomorphisms of signed graphs preserve uncolourability and cyclic connectivity. -/
theorem isoInvStatement : IsoInvStatement := by
  rintro S T ⟨F, -⟩
  exact ⟨not_congr ⟨colour_of_iso F.symm, colour_of_iso F⟩, cyc5_of_iso F⟩

end Tr
end SignedPermutationSnarks
end GraphPuzzles
