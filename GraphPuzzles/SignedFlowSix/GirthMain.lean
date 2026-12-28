module

public import GraphPuzzles.SignedFlowSix.GirthCover

@[expose] public section

/-! # Connected bipartite cubic graphs of large girth -/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Girth

open LoopMultigraph

/-- `u` and `w` are the two ends of an edge. -/
def Adj (S : SG) (u w : S.V) : Prop :=
  ∃ e i j, S.graph.endAt e i = u ∧ S.graph.endAt e j = w

/-- `w` can be reached from `u`. -/
def Reach (S : SG) (u w : S.V) : Prop := Relation.ReflTransGen (Adj S) u w

theorem reach_end {S : SG} {v : S.V} {e : S.E} {i : Fin 2} (h : Reach S v (S.graph.endAt e i))
    (j : Fin 2) : Reach S v (S.graph.endAt e j) :=
  h.tail ⟨e, i, j, rfl, rfl⟩

open Classical in
/-- The connected component of `v`. -/
noncomputable def component (S : SG) (v : S.V) : SG where
  V := {w : S.V // Reach S v w}
  E := {e : S.E // Reach S v (S.graph.endAt e 0)}
  graph := ⟨fun e i ↦ ⟨S.graph.endAt e.1 i, reach_end e.2 i⟩⟩
  neg := fun e ↦ S.neg e.1

theorem component_degree (S : SG) (v : S.V) (w : (component S v).V) :
    (component S v).graph.degree w = S.graph.degree w.1 := by
  unfold degree
  refine Fintype.card_of_bijective
    (f := fun h : (component S v).graph.halfEdgesAt w ↦
      (⟨(h.1.1.1, h.1.2), congrArg Subtype.val h.2⟩ : S.graph.halfEdgesAt w.1)) ⟨?_, ?_⟩
  · rintro ⟨⟨p, i⟩, hp⟩ ⟨⟨q, j⟩, hq⟩ h
    have h' := congrArg Subtype.val h
    rw [Prod.mk.injEq] at h'
    exact Subtype.ext (Prod.ext (Subtype.ext h'.1) h'.2)
  · rintro ⟨⟨e, i⟩, h⟩
    have h1 : S.graph.endAt e i = w.1 := h
    have h2 : Reach S v (S.graph.endAt e i) := h1 ▸ w.2
    exact ⟨⟨(⟨e, reach_end h2 0⟩, i), Subtype.ext h⟩, rfl⟩

theorem component_connected (S : SG) (v : S.V) : (component S v).IsConnected := by
  intro c hc
  have key : ∀ (w : S.V) (hw : Reach S v w), c ⟨w, hw⟩ = c ⟨v, Relation.ReflTransGen.refl⟩ := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail hu ha ih =>
      obtain ⟨e, i, j, rfl, rfl⟩ := ha
      rw [← ih]
      have h := hc ⟨e, reach_end hu 0⟩
      have h' : ∀ k l : Fin 2, c ⟨S.graph.endAt e k, reach_end hu k⟩ =
          c ⟨S.graph.endAt e l, reach_end hu l⟩ := by
        rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
        exact ⟨⟨rfl, h⟩, h.symm, rfl⟩
      exact h' j i
  intro u w
  exact (key u.1 u.2).trans (key w.1 w.2).symm

theorem good_component {S : SG} {g : ℕ} (h : Good S g) (v : S.V) : Good (component S v) g where
  cubic := fun w ↦ (component_degree S v w).trans (h.cubic w.1)
  bipartite := by
    obtain ⟨c, hc⟩ := h.bipartite
    exact ⟨fun w ↦ c w.1, fun p ↦ hc p.1⟩
  colouring := by
    obtain ⟨col, hcol⟩ := h.colouring
    refine ⟨fun p ↦ col p.1, ?_⟩
    rintro ⟨p, i⟩ ⟨q, j⟩ hne hv
    refine hcol (p.1, i) (q.1, j) ?_ (congrArg Subtype.val hv)
    intro heq
    rw [Prod.mk.injEq] at heq
    exact hne (Prod.ext (Subtype.ext heq.1) heq.2)
  girth := by
    intro C
    obtain ⟨D, hD⟩ := circuit_map (A := (component S v).graph) (B := S.graph)
      ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
      (fun _ _ ↦ rfl) C
    have h1 := h.girth D
    have h2 := Finset.card_le_card hD
    rw [Finset.card_map] at h2
    exact h1.trans h2
  nonempty := ⟨⟨v, Relation.ReflTransGen.refl⟩⟩

/-- Connected bipartite cubic graphs of arbitrarily large girth with a proper
3-edge-colouring. -/
theorem highGirth : HighGirthStatement := by
  intro g
  obtain ⟨S, hS⟩ := exists_good (g + 2)
  obtain ⟨v⟩ := hS.nonempty
  have hT := good_component hS v
  have hlt : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  refine ⟨component S v, hT.cubic, component_connected S v,
    simple_of_girth fun C ↦ le_trans (by omega) (hT.girth C), hT.bipartite, hT.colouring,
    fun C ↦ le_trans (by omega) (hT.girth C), hT.nonempty⟩

end Girth
end SignedFlowSix
end GraphPuzzles
