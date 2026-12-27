module

public import GraphPuzzles.RemovableCircuits.BridgeModel

@[expose] public section

/-!
# 2-connected and bridgeless subcubic graphs

For a connected loopless graph with at least three vertices and all degrees at most three the two
notions agree: at a cut vertex one of the two sides would receive at most one edge.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Bridge

open LoopMultigraph

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- A 2-connected graph has no bridge. -/
theorem isBridgeless_of_isTwoConnected {G : LoopMultigraph V E} (hG : IsTwoConnected G) :
    G.IsBridgeless := by
  intro e c hc
  by_contra hne
  obtain ⟨h3, -, hdel⟩ := hG
  have hxy : G.endAt e 0 ≠ G.endAt e 1 := fun h ↦ hne (by rw [h])
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ({G.endAt e 0, G.endAt e 1} : Finset V) := by
    by_contra hall
    push Not at hall
    have h1 := Finset.card_le_card (fun z _ ↦ hall z : (Finset.univ : Finset V) ⊆ _)
    have h2 := Finset.card_le_two (a := G.endAt e 0) (b := G.endAt e 1)
    rw [Finset.card_univ] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have h0 := hdel (G.endAt e 0) c (fun f hf _ ↦ hc f fun h ↦ hf (by rw [h])) z _ hz.1 hxy.symm
  have h1 := hdel (G.endAt e 1) c (fun f _ hf ↦ hc f fun h ↦ hf (by rw [h])) z _ hz.2 hxy
  exact hne (h1.symm.trans h0)

omit [DecidableEq E] in
/-- A connected bridgeless loopless graph with all degrees at most three has no cut vertex. -/
theorem isTwoConnected_of_isBridgeless {G : LoopMultigraph V E} (h3 : 3 ≤ Fintype.card V)
    (hdeg : ∀ v, G.degree v ≤ 3) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hconn : G.IsConnected) (hG : G.IsBridgeless) : IsTwoConnected G := by
  refine ⟨h3, hconn, fun v c hc x y hx hy ↦ ?_⟩
  -- some colour is received by at most one far end of the edges at `v`
  obtain ⟨b, hb⟩ : ∃ b : Bool, (Finset.univ.filter fun h : G.halfEdgesAt v ↦
      c (G.endAt h.1.1 (Fin.rev h.1.2)) = b).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have h1 := hall true
    have h2 := hall false
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (G.halfEdgesAt v)))
      (fun h ↦ c (G.endAt h.1.1 (Fin.rev h.1.2)) = true)
    simp only [Bool.not_eq_true] at hs
    have hd : Fintype.card (G.halfEdgesAt v) ≤ 3 := hdeg v
    rw [Finset.card_univ] at hs
    omega
  let c' : V → Bool := fun w ↦ if w = v then !b else c w
  -- an edge not respected by `c'` is the edge at `v` with far colour `b`
  have hbad : ∀ e, c' (G.endAt e 0) ≠ c' (G.endAt e 1) →
      ∃ h : G.halfEdgesAt v, h.1.1 = e ∧ c (G.endAt h.1.1 (Fin.rev h.1.2)) = b := by
    intro e he
    by_cases h0 : G.endAt e 0 = v
    · have h1 : G.endAt e 1 ≠ v := fun h ↦ hloop e (h0.trans h.symm)
      refine ⟨⟨(e, 0), h0⟩, rfl, ?_⟩
      simp only [c', h0, h1, ite_true, ite_false] at he
      change c (G.endAt e 1) = b
      revert he
      cases c (G.endAt e 1) <;> cases b <;> simp
    · by_cases h1 : G.endAt e 1 = v
      · refine ⟨⟨(e, 1), h1⟩, rfl, ?_⟩
        simp only [c', h0, h1, ite_true, ite_false] at he
        change c (G.endAt e 0) = b
        revert he
        cases c (G.endAt e 0) <;> cases b <;> simp
      · exfalso
        simp only [c', h0, h1, ite_false] at he
        exact he (hc e h0 h1)
  have hall : ∀ e, c' (G.endAt e 0) = c' (G.endAt e 1) := by
    intro e
    refine hG e c' fun f hf ↦ ?_
    by_contra hne
    by_cases he : c' (G.endAt e 0) = c' (G.endAt e 1)
    · obtain ⟨h, rfl, hh⟩ := hbad f hne
      exact hne (hG _ c' fun f' hf' ↦ by
        by_contra hne'
        obtain ⟨h', rfl, hh'⟩ := hbad f' hne'
        exact hf' (congrArg (fun z : G.halfEdgesAt v ↦ z.1.1)
          (Finset.card_le_one.mp hb h' (by simpa using hh') h (by simpa using hh))))
    · obtain ⟨h, rfl, hh⟩ := hbad f hne
      obtain ⟨h', rfl, hh'⟩ := hbad e he
      exact hf (congrArg (fun z : G.halfEdgesAt v ↦ z.1.1)
        (Finset.card_le_one.mp hb h (by simpa using hh) h' (by simpa using hh')))
  have := hconn c' hall x y
  simpa only [c', hx, hy, ite_false] using this

omit [DecidableEq E] in
/-- For a connected graph on at least three vertices with all degrees at most three and no
loops, 2-connected is the same as bridgeless. -/
theorem isTwoConnected_iff (G : LoopMultigraph V E) (h3 : 3 ≤ Fintype.card V)
    (hdeg : ∀ v, G.degree v ≤ 3) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hconn : G.IsConnected) : IsTwoConnected G ↔ G.IsBridgeless :=
  ⟨isBridgeless_of_isTwoConnected, isTwoConnected_of_isBridgeless h3 hdeg hloop hconn⟩

end Bridge
end RemovableCircuits
end GraphPuzzles
