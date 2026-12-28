module

public import GraphPuzzles.SignedFlowSix.Statements

@[expose] public section

/-!
# Isomorphism and switching (lane `ext`)

`Rel S T X f g` is an explicit form of `SwitchIso`. It is an equivalence relation, and being
cubic and `NoSmallBalancedCut` are invariant under it.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Ext

open LoopMultigraph

/-- The ends of `e'` in `T` are the images under `f` of the ends of `e` in `S`, in some order. -/
def EndsTo (S T : SG) (f : S.V → T.V) (e : S.E) (e' : T.E) : Prop :=
  (T.graph.endAt e' 0 = f (S.graph.endAt e 0) ∧ T.graph.endAt e' 1 = f (S.graph.endAt e 1)) ∨
  (T.graph.endAt e' 0 = f (S.graph.endAt e 1) ∧ T.graph.endAt e' 1 = f (S.graph.endAt e 0))

/-- An isomorphism `(f, g)` of the underlying graphs which carries the signature of `S`,
switched at `X`, to the signature of `T`. -/
def Rel (S T : SG) (X : S.V → Bool) (f : S.V ≃ T.V) (g : S.E ≃ T.E) : Prop :=
  ∀ e, EndsTo S T f e (g e) ∧
    T.neg (g e) = xor (S.neg e) (xor (X (S.graph.endAt e 0)) (X (S.graph.endAt e 1)))

theorem perm_two (p : Fin 2 ≃ Fin 2) : (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0) := by
  have h : p 0 ≠ p 1 := p.injective.ne (by decide)
  generalize p 0 = a at *
  generalize p 1 = b at *
  revert a b
  decide

theorem endsTo_of_iso {S T : SG} (f : EndpointIso S.graph T.graph) (e : S.E) :
    EndsTo S T f.vertexEquiv e (f.edgeEquiv e) := by
  have h0 := f.map_endAt e 0
  have h1 := f.map_endAt e 1
  rcases perm_two (f.endEquiv e) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a] at h0; rw [b] at h1; exact Or.inl ⟨h0.symm, h1.symm⟩
  · rw [a] at h0; rw [b] at h1; exact Or.inr ⟨h1.symm, h0.symm⟩

theorem exists_iso {S T : SG} (f : S.V ≃ T.V) (g : S.E ≃ T.E)
    (h : ∀ e, EndsTo S T f e (g e)) :
    ∃ F : EndpointIso S.graph T.graph, F.edgeEquiv = g := by
  classical
  have h' : ∀ e, ∃ p : Fin 2 ≃ Fin 2, ∀ i,
      f (S.graph.endAt e i) = T.graph.endAt (g e) (p i) := by
    intro e
    rcases h e with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨Equiv.refl _, fun i ↦ ?_⟩
      fin_cases i
      · exact a.symm
      · exact b.symm
    · refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
      fin_cases i
      · exact b.symm
      · exact a.symm
  choose p hp using h'
  exact ⟨⟨f, g, p, hp⟩, rfl⟩

theorem switchIso_iff {S T : SG} : SwitchIso S T ↔ ∃ X f g, Rel S T X f g := by
  constructor
  · rintro ⟨X, F, hF⟩
    exact ⟨X, F.vertexEquiv, F.edgeEquiv, fun e ↦ ⟨endsTo_of_iso (S := S.switch X) F e, hF e⟩⟩
  · rintro ⟨X, f, g, h⟩
    obtain ⟨F, hF⟩ := exists_iso (S := S.switch X) (T := T) f g fun e ↦ (h e).1
    exact ⟨X, F, fun e ↦ by rw [hF]; exact (h e).2⟩

theorem signIso_iff {S T : SG} : SignIso S T ↔ ∃ f g, Rel S T (fun _ ↦ false) f g := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F.vertexEquiv, F.edgeEquiv, fun e ↦ ⟨endsTo_of_iso F e, by simp [hF e]⟩⟩
  · rintro ⟨f, g, h⟩
    obtain ⟨F, hF⟩ := exists_iso (S := S) (T := T) f g fun e ↦ (h e).1
    exact ⟨F, fun e ↦ by rw [hF, (h e).2]; simp⟩

theorem Rel.symm {S T : SG} {X : S.V → Bool} {f : S.V ≃ T.V} {g : S.E ≃ T.E}
    (h : Rel S T X f g) : Rel T S (fun v ↦ X (f.symm v)) f.symm g.symm := by
  intro e'
  obtain ⟨e, rfl⟩ := g.surjective e'
  obtain ⟨h1, h2⟩ := h e
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
  · refine ⟨Or.inl ⟨by simp [a], by simp [b]⟩, ?_⟩
    simp only [h2, a, b, Equiv.symm_apply_apply]
    cases S.neg e <;> cases X (S.graph.endAt e 0) <;> cases X (S.graph.endAt e 1) <;> rfl
  · refine ⟨Or.inr ⟨by simp [b], by simp [a]⟩, ?_⟩
    simp only [h2, a, b, Equiv.symm_apply_apply]
    cases S.neg e <;> cases X (S.graph.endAt e 0) <;> cases X (S.graph.endAt e 1) <;> rfl

theorem Rel.trans {S T U : SG} {X : S.V → Bool} {f : S.V ≃ T.V} {g : S.E ≃ T.E}
    {Y : T.V → Bool} {f' : T.V ≃ U.V} {g' : T.E ≃ U.E}
    (h : Rel S T X f g) (h' : Rel T U Y f' g') :
    Rel S U (fun v ↦ xor (X v) (Y (f v))) (f.trans f') (g.trans g') := by
  intro e
  obtain ⟨h1, h2⟩ := h e
  obtain ⟨k1, k2⟩ := h' (g e)
  constructor
  · unfold EndsTo at *
    simp only [Equiv.trans_apply]
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at k1
    · exact k1
    · exact k1.symm
  · simp only [Equiv.trans_apply, k2, h2]
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
    cases S.neg e <;> cases X (S.graph.endAt e 0) <;> cases X (S.graph.endAt e 1) <;>
      cases Y (f (S.graph.endAt e 0)) <;> cases Y (f (S.graph.endAt e 1)) <;> rfl

theorem SwitchIso.symm {S T : SG} (h : SwitchIso S T) : SwitchIso T S := by
  obtain ⟨X, f, g, h⟩ := switchIso_iff.1 h
  exact switchIso_iff.2 ⟨_, _, _, h.symm⟩

theorem SwitchIso.trans {S T U : SG} (h : SwitchIso S T) (h' : SwitchIso T U) :
    SwitchIso S U := by
  obtain ⟨X, f, g, h⟩ := switchIso_iff.1 h
  obtain ⟨Y, f', g', h'⟩ := switchIso_iff.1 h'
  exact switchIso_iff.2 ⟨_, _, _, h.trans h'⟩

theorem SignIso.switchIso {S T : SG} (h : SignIso S T) : SwitchIso S T := by
  obtain ⟨f, g, h⟩ := signIso_iff.1 h
  exact switchIso_iff.2 ⟨_, _, _, h⟩

theorem SignIso.symm {S T : SG} (h : SignIso S T) : SignIso T S := by
  obtain ⟨f, g, h⟩ := signIso_iff.1 h
  exact signIso_iff.2 ⟨_, _, h.symm⟩

theorem SignIso.trans {S T U : SG} (h : SignIso S T) (h' : SignIso T U) : SignIso S U := by
  obtain ⟨f, g, h⟩ := signIso_iff.1 h
  obtain ⟨f', g', h'⟩ := signIso_iff.1 h'
  exact signIso_iff.2 ⟨_, _, h.trans h'⟩

theorem SwitchIso.card_eq {S T : SG} (h : SwitchIso S T) :
    Fintype.card S.V = Fintype.card T.V := by
  obtain ⟨X, f, g, h⟩ := switchIso_iff.1 h
  exact Fintype.card_congr f

/-- The degree as a sum over the edges. -/
theorem degree_eq_sum (S : SG) (v : S.V) :
    S.graph.degree v = ∑ e, ((if S.graph.endAt e 0 = v then 1 else 0) +
      (if S.graph.endAt e 1 = v then 1 else 0)) := by
  have h : S.graph.degree v = Fintype.card {h : S.E × Fin 2 // S.graph.endAt h.1 h.2 = v} :=
    Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

theorem cubic_of_switchIso {S T : SG} (h : SwitchIso S T) (hS : S.IsCubic) : T.IsCubic := by
  obtain ⟨X, f, g, h⟩ := switchIso_iff.1 h
  intro w
  obtain ⟨v, rfl⟩ := f.surjective w
  rw [← hS v, degree_eq_sum, degree_eq_sum, ← g.sum_comp]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases (h e).1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b, f.injective.eq_iff]
  exact add_comm _ _

theorem xor_move : ∀ n x y a b : Bool, xor n (xor x y) = xor a b →
    n = xor (xor x a) (xor y b) := by decide

theorem xor_move' : ∀ n x y a b : Bool, xor n (xor x y) = xor b a →
    n = xor (xor x a) (xor y b) := by decide

theorem noSmall_of_switchIso {S T : SG} (h : SwitchIso S T) (hS : NoSmallBalancedCut S) :
    NoSmallBalancedCut T := by
  obtain ⟨X, f, g, h⟩ := switchIso_iff.1 h
  intro Y hY1 hY2 ⟨c, hc⟩
  let Z : Finset S.V := Y.map f.symm.toEmbedding
  have hZ : ∀ v, v ∈ Z ↔ f v ∈ Y := by
    intro v
    simp only [Z, Finset.mem_map_equiv, Equiv.symm_symm]
  have hZc : Z.card = Y.card := Finset.card_map _
  have h1 := hS Z (by omega) (fun hu ↦ hY2 (by
      ext w
      obtain ⟨v, rfl⟩ := f.surjective w
      rw [← hZ, hu]; simp))
    ⟨fun v ↦ xor (X v) (c (f v)), fun e h0 h1 ↦ by
      rw [hZ] at h0 h1
      have h3 := hc (g e)
      rw [(h e).2] at h3
      rcases (h e).1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h3
      · exact xor_move _ _ _ _ _ (h3 h0 h1)
      · exact xor_move' _ _ _ _ _ (h3 h1 h0)⟩
  have h2 : (S.boundary Z).map g.toEmbedding = T.boundary Y := by
    ext e'
    obtain ⟨e, rfl⟩ := g.surjective e'
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, SG.boundary, Finset.mem_filter,
      Finset.mem_univ, true_and, hZ]
    rcases (h e).1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exact not_congr iff_comm
  rw [← h2, Finset.card_map]
  exact h1

theorem vertex_inj {k : ℕ} (P : Fin k → TT) {i : Fin k} {a b : (P i).S.V}
    (h : (⟨i, a⟩ : Σ i, (P i).S.V) = ⟨i, b⟩) : a = b := eq_of_heq (Sigma.mk.inj h).2

theorem edge_inj {k : ℕ} (P : Fin k → TT) {i : Fin k} {a b : (P i).S.E}
    (h : (⟨i, a⟩ : Σ i, (P i).S.E) = ⟨i, b⟩) : a = b := eq_of_heq (Sigma.mk.inj h).2

end Ext
end SignedFlowSix
end GraphPuzzles
