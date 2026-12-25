module

public import GraphPuzzles.FlowPolynomial.Fragment

@[expose] public section

/-!
# Lemma bridges, both directions

For a connected multipole `P = (G, att)` with at least one dangling edge, `A(P)` and `B(P)` are
connected, and `B(P)` has a bridge iff `A(P)` has one.  The direction "`A(P)` has a bridge ⇒
`B(P)` has one" is `not_bridgeless_graphB` (`Multipole.lean`); connectivity of `A(P)` and `B(P)`
is `connected_graphA` (`Fragment.lean`) and `connected_graphB`.

The converse is proved with colourings.  A bridge `x` of `B(P)` is witnessed by a two-colouring
`c` of `V ⊕ V`, constant along every edge but `x` and not along `x`.  The colouring of `A(P)`
that gives `v` the sum (exclusive or) of the colours of its two copies, and the hub the colour
`false`, is constant along every edge of `A(P)` except the image of `x` (the edge `e` if `x` is
a copy of the internal edge `e`, the dangling edge `d` if `x` is the joined edge `d`), and not
along that one.  Neither connectivity nor cubicity is needed for this direction.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE uD

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} {D : Type uD}
variable [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]

theorem xor_ne_of (a b c d : Bool) (h1 : a ≠ b) (h2 : c = d) : xor a c ≠ xor b d := by
  revert a b c d; decide

/-- If `A(P)` is bridgeless, so is `B(P)`. -/
theorem bridgeless_graphB_of_graphA (G : LoopMultigraph V E) (att : D → V)
    (h : (graphA G att).IsBridgeless) : (graphB G att).IsBridgeless := by
  intro x c hc
  by_contra hx
  let c' : V ⊕ Unit → Bool :=
    Sum.elim (fun v ↦ xor (c (Sum.inl v)) (c (Sum.inr v))) (fun _ ↦ false)
  -- the edges of `B(P)` other than `x` are monochromatic
  have hcopy1 : ∀ e : E, Sum.inl e ≠ x →
      c (Sum.inl (G.endAt e 0)) = c (Sum.inl (G.endAt e 1)) := fun e he ↦ by
    simpa using hc (Sum.inl e) he
  have hcopy2 : ∀ e : E, Sum.inr (Sum.inl e) ≠ x →
      c (Sum.inr (G.endAt e 0)) = c (Sum.inr (G.endAt e 1)) := fun e he ↦ by
    simpa using hc (Sum.inr (Sum.inl e)) he
  have hjoin : ∀ d : D, Sum.inr (Sum.inr d) ≠ x →
      c (Sum.inl (att d)) = c (Sum.inr (att d)) := fun d hd ↦ by
    simpa using hc (Sum.inr (Sum.inr d)) hd
  rcases x with e₀ | e₀ | d₀
  · -- a bridge in the first copy
    have hne : c (Sum.inl (G.endAt e₀ 0)) ≠ c (Sum.inl (G.endAt e₀ 1)) := by simpa using hx
    refine xor_ne_of _ _ _ _ hne (hcopy2 e₀ (by simp)) ?_
    have := h (Sum.inl e₀) c' fun f hf ↦ ?_
    · simpa [c'] using this
    rcases f with e | d
    · simp only [glue_inl, Sum.elim_inl, c']
      rw [hcopy1 e (by simpa using hf), hcopy2 e (by simp)]
    · simp [c', hjoin d (by simp)]
  · -- a bridge in the second copy
    have hne : c (Sum.inr (G.endAt e₀ 0)) ≠ c (Sum.inr (G.endAt e₀ 1)) := by simpa using hx
    have := h (Sum.inl e₀) c' fun f hf ↦ ?_
    · have h' : xor (c (Sum.inl (G.endAt e₀ 0))) (c (Sum.inr (G.endAt e₀ 0))) =
          xor (c (Sum.inl (G.endAt e₀ 1))) (c (Sum.inr (G.endAt e₀ 1))) := by simpa [c'] using this
      rw [Bool.xor_comm (c (Sum.inl _)), Bool.xor_comm (c (Sum.inl (G.endAt e₀ 1)))] at h'
      exact xor_ne_of _ _ _ _ hne (hcopy1 e₀ (by simp)) h'
    rcases f with e | d
    · simp only [glue_inl, Sum.elim_inl, c']
      rw [hcopy1 e (by simp), hcopy2 e (by simpa using hf)]
    · simp [c', hjoin d (by simp)]
  · -- a bridge among the joined dangling edges
    have hne : c (Sum.inl (att d₀)) ≠ c (Sum.inr (att d₀)) := by simpa using hx
    have := h (Sum.inr d₀) c' fun f hf ↦ ?_
    · have h' : xor (c (Sum.inl (att d₀))) (c (Sum.inr (att d₀))) = false := by
        simpa [c'] using this
      exact hne (by simpa using h')
    rcases f with e | d
    · simp only [glue_inl, Sum.elim_inl, c']
      rw [hcopy1 e (by simp), hcopy2 e (by simp)]
    · simp [c', hjoin d (by simpa using hf)]

/-- **Lemma bridges** (paper form): for a connected multipole with at least one dangling edge,
`A(P)` and `B(P)` are connected, and `B(P)` has a bridge iff `A(P)` has one.  (Cubicity is not
needed.) -/
theorem lemma_bridges_full (G : LoopMultigraph V E) (att : D → V) (hG : G.IsConnected)
    (hD : Nonempty D) :
    (graphA G att).IsConnected ∧ (graphB G att).IsConnected ∧
      (¬ (graphB G att).IsBridgeless ↔ ¬ (graphA G att).IsBridgeless) := by
  obtain ⟨d₀⟩ := hD
  exact ⟨connected_graphA G att hG d₀, connected_graphB G att hG d₀,
    ⟨fun h hA ↦ h (bridgeless_graphB_of_graphA G att hA), not_bridgeless_graphB G att⟩⟩

end GraphPuzzles.FlowPolynomial
