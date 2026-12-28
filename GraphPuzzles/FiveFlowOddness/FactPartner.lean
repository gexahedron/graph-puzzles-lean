module

public import GraphPuzzles.FiveFlowOddness.FactBasic

@[expose] public section

/-!
# Every cut edge of an even edge set has a partner inside the shore
-/

namespace GraphPuzzles.FiveFlowOddness.Fact

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X : Finset V}

omit [DecidableEq E] in
theorem innerEnd_mem {e : E} (he : e ∈ ports G X) : innerEnd G X e ∈ X := by
  have h := (Finset.mem_filter.1 he).2
  unfold innerEnd
  unfold Crosses at h
  split_ifs with h0
  · exact h0
  · tauto

omit [DecidableEq E] in
/-- A cut edge of `F` with its two ends named. -/
theorem crosses_innerEnd {e : E} {K : Finset V} (hKX : K ⊆ X) (he : e ∈ ports G X)
    (hK : innerEnd G X e ∈ K) : Crosses G K e := by
  have h := (Finset.mem_filter.1 he).2
  unfold innerEnd at hK
  unfold Crosses at h ⊢
  split_ifs at hK with h0
  · exact .inl ⟨hK, fun h1 ↦ by have := hKX h1; tauto⟩
  · exact .inr ⟨fun h1 ↦ h0 (hKX h1), hK⟩

theorem exists_partner (h : FactorPortsEvenStatement.{u, v}) (hF : G.IsEvenEdgeSet F)
    {a : E} (ha : a ∈ ports G X) (haF : a ∈ F) :
    ∃ a' ∈ ports G X, a' ∈ F ∧ a' ≠ a ∧ InConn G F X (innerEnd G X a) (innerEnd G X a') := by
  classical
  let K : Finset V := X.filter fun w ↦ InConn G F X (innerEnd G X a) w
  have hKX : K ⊆ X := Finset.filter_subset _ _
  have haK : innerEnd G X a ∈ K := Finset.mem_filter.2 ⟨innerEnd_mem ha, .refl⟩
  have hev := h V E G F K hF
  have hamem : a ∈ (ports G K).filter fun e ↦ e ∈ F :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, crosses_innerEnd hKX ha haK⟩, haF⟩
  have hcard : 1 < ((ports G K).filter fun e ↦ e ∈ F).card := by
    have := Finset.card_pos.2 ⟨a, hamem⟩
    rw [Nat.even_iff] at hev
    omega
  obtain ⟨a', ha', hne⟩ := Finset.exists_mem_ne hcard a
  obtain ⟨hp, ha'F⟩ := Finset.mem_filter.1 ha'
  have hc := (Finset.mem_filter.1 hp).2
  have key : ∀ x y : V, x ∈ K → y ∉ K → y ∈ X →
      ¬ ((G.endAt a' 0 = x ∧ G.endAt a' 1 = y) ∨ (G.endAt a' 0 = y ∧ G.endAt a' 1 = x)) := by
    intro x y hx hy hyX hxy
    have hxX := hKX hx
    refine hy (Finset.mem_filter.2 ⟨hyX, (Finset.mem_filter.1 hx).2.tail ⟨a', ha'F, ?_, hxy⟩⟩)
    unfold Inside
    rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> exact ⟨by assumption, by assumption⟩
  rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have h1X : G.endAt a' 1 ∉ X := fun hX ↦ key _ _ h0 h1 hX (.inl ⟨rfl, rfl⟩)
    refine ⟨a', Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl ⟨hKX h0, h1X⟩⟩, ha'F, hne, ?_⟩
    rw [show innerEnd G X a' = G.endAt a' 0 from ite_eq_left (hKX h0)]
    exact (Finset.mem_filter.1 h0).2
  · have h0X : G.endAt a' 0 ∉ X := fun hX ↦ key _ _ h1 h0 hX (.inr ⟨rfl, rfl⟩)
    refine ⟨a', Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr ⟨h0X, hKX h1⟩⟩, ha'F, hne, ?_⟩
    rw [show innerEnd G X a' = G.endAt a' 1 from ite_eq_right h0X]
    exact (Finset.mem_filter.1 h1).2

end GraphPuzzles.FiveFlowOddness.Fact
