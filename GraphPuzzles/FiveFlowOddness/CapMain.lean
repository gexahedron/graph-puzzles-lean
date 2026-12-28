module

public import GraphPuzzles.FiveFlowOddness.CapBasic

@[expose] public section

/-! # Replaced graphs are bridgeless -/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Cap

open LoopMultigraph SixFlow

universe u v

theorem capBridgelessOneStatement : CapBridgelessOneStatement.{u, v} := by
  intro V E _ _ _ _ G X hG e c hc
  rcases e with e | n
  swap
  · exact n.elim0
  let c' : V → Bool := fun w ↦ if h : w ∈ X then c (.inl ⟨w, h⟩) else c (.inr 0)
  have hc' : ∀ (f : KeptEdge G X) (i : Fin 2),
      c ((capGraph G X (att1 (E := E)) (noTree (k := 1))).endAt (.inl f) i) =
        c' (G.endAt f.1 i) := by
    intro f i
    by_cases h : G.endAt f.1 i ∈ X
    · rw [end_of_mem _ _ _ _ _ _ h]; simp [c', h]
    · rw [end_of_not_mem _ _ _ _ _ _ h]; simp [c', h, att1]
  rw [hc', hc']
  refine hG e.1 c' fun f hf ↦ ?_
  by_cases hm : Meets G X f
  · have h := hc (.inl ⟨f, hm⟩) fun h ↦ hf (congrArg Subtype.val (Sum.inl.inj h))
    rwa [hc', hc'] at h
  · unfold Meets at hm
    push Not at hm
    simp [c', hm.1, hm.2]

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {X : Finset V} {k j : ℕ} {att : E → Fin k}
  {tree : Fin j → Fin 2 → Fin k}

omit [DecidableEq E] in
theorem meets_of_port {f : E} (hf : f ∈ ports G X) : Meets G X f := by
  have h : Crosses G X f := by simpa [ports] using hf
  exact h.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.2

omit [DecidableEq E] in
/-- A replaced graph is bridgeless if every colour that all cut edges but `e` carry to the new
vertices, and that is constant along the new edges but `e`, is the colour of all new
vertices. -/
theorem bridgeless_of_reach (hX : GoodShore G X)
    (hr : ∀ (e : KeptEdge G X ⊕ Fin j) (d : Fin k → Bool) (b : Bool),
      (∀ f (hf : f ∈ ports G X), .inl ⟨f, meets_of_port hf⟩ ≠ e → d (att f) = b) →
      (∀ n, .inr n ≠ e → d (tree n 0) = d (tree n 1)) → ∀ t, d t = b) :
    (capGraph G X att tree).IsBridgeless := by
  intro e c hc
  let c' : V → Bool := fun w ↦ if h : w ∈ X then c (.inl ⟨w, h⟩) else true
  have hc' : ∀ (f : KeptEdge G X) (i : Fin 2), G.endAt f.1 i ∈ X →
      c ((capGraph G X att tree).endAt (.inl f) i) = c' (G.endAt f.1 i) := by
    intro f i h
    rw [end_of_mem _ _ _ _ _ _ h]; simp [c', h]
  have hin : ∀ f (hf : Inside G X f), .inl ⟨f, .inl hf.1⟩ ≠ e →
      c' (G.endAt f 0) = c' (G.endAt f 1) := by
    intro f hf hne
    have h := hc _ hne
    rwa [hc' _ _ hf.1, hc' _ _ hf.2] at h
  by_cases hI : ∃ e₀ : KeptEdge G X, e = .inl e₀ ∧ Inside G X e₀.1
  · obtain ⟨e₀, rfl, hI⟩ := hI
    rw [hc' _ _ hI.1, hc' _ _ hI.2]
    exact hX.noBridge e₀.1 hI c' fun f hf hfi ↦
      hin f hfi fun h ↦ hf (congrArg Subtype.val (Sum.inl.inj h))
  · have hconn := hX.conn c' fun f h0 h1 ↦ hin f ⟨h0, h1⟩ fun h ↦ hI ⟨_, h.symm, h0, h1⟩
    obtain ⟨b, hb⟩ : ∃ b, ∀ a ∈ X, c' a = b := by
      rcases X.eq_empty_or_nonempty with h | ⟨a, ha⟩
      · exact ⟨true, by simp [h]⟩
      · exact ⟨c' a, fun a' ha' ↦ hconn a' ha' a ha⟩
    have hnew : ∀ t, c (.inr t) = b := by
      refine hr e (fun t ↦ c (.inr t)) b (fun f hf hne ↦ ?_) fun n hn ↦ hc _ hn
      have h := hc _ hne
      have hcr : Crosses G X f := by simpa [ports] using hf
      rcases hcr with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [hc' _ _ h0, end_of_not_mem _ _ _ _ _ _ h1, hb _ h0] at h
        exact h.symm
      · rw [hc' ⟨f, meets_of_port hf⟩ 1 h1, end_of_not_mem _ _ _ _ _ _ h0, hb _ h1] at h
        exact h
    have hall : ∀ z, c z = b := by
      rintro (⟨a, ha⟩ | t)
      · have := hb a ha
        simpa [c', ha] using this
      · exact hnew t
    rw [hall, hall]

/-- Of two cut edges one is different from `e`. -/
theorem exists_other {P : E → Prop} [DecidablePred P] (e : KeptEdge G X ⊕ Fin j)
    (h : 2 ≤ ((ports G X).filter P).card) :
    ∃ f, ∃ hf : f ∈ ports G X, P f ∧ .inl ⟨f, meets_of_port hf⟩ ≠ e := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  rw [Finset.mem_filter] at ha hb
  by_cases hae : .inl ⟨a, meets_of_port ha.1⟩ = e
  · refine ⟨b, hb.1, hb.2, fun hbe ↦ hab ?_⟩
    exact congrArg Subtype.val (Sum.inl.inj (hae.trans hbe.symm))
  · exact ⟨a, ha.1, ha.2, hae⟩

end

theorem capBridgelessTwoStatement : CapBridgelessTwoStatement.{u, v} := by
  intro V E _ _ _ _ G X hX S h0 h1
  constructor <;>
  · refine bridgeless_of_reach hX fun e d b hd _ t ↦ ?_
    obtain ⟨f, hf, hfS, hfe⟩ := exists_other e h0
    obtain ⟨f', hf', hfS', hfe'⟩ := exists_other e h1
    have e0 := hd f hf hfe
    have e1 := hd f' hf' hfe'
    simp only [att2, hfS, hfS', ite_true, ite_false] at e0 e1
    fin_cases t
    · exact e0
    · exact e1

theorem capBridgelessThreeStatement : CapBridgelessThreeStatement.{u, v} := by
  intro V E _ _ _ _ G X hX S T hST h0 h2 h1
  refine bridgeless_of_reach hX fun e d b hd hn t ↦ ?_
  obtain ⟨f, hf, hfS, hfe⟩ := exists_other e h0
  obtain ⟨f', hf', hfT, hfe'⟩ := exists_other e h2
  obtain ⟨g, hg⟩ := Finset.card_pos.mp h1
  rw [Finset.mem_filter] at hg
  have hfS' : f' ∉ S := fun h ↦ Finset.disjoint_left.mp hST h hfT
  have e0 := hd f hf hfe
  have e2 := hd f' hf' hfe'
  simp only [att3, hfS, hfS', hfT, ite_true, ite_false] at e0 e2
  have e1 : d 1 = b := by
    by_cases hge : .inl ⟨g, meets_of_port hg.1⟩ = e
    · have h := hn 0 (by rw [← hge]; exact Sum.inr_ne_inl)
      simp only [tree2, ite_true, one_ne_zero, ite_false] at h
      rw [← h, e0]
    · have h := hd g hg.1 hge
      simpa only [att3, hg.2.1, hg.2.2, ite_false] using h
  fin_cases t
  · exact e0
  · exact e1
  · exact e2

end Cap
end FiveFlowOddness
end GraphPuzzles
