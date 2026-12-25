module

public import GraphPuzzles.FlowPolynomial.Poly
public import GraphPuzzles.GoldenIdentity.Basic

@[expose] public section

/-!
# Suppressing vertices of degree two

Contracting an edge whose tail has degree two does not change the flow polynomial: by
deletion–contraction, the deleted graph has a vertex with a single dart.  Contracting a set `S`
of such edges at once (`flowPoly_suppress`) moves every vertex by a map `ψ` constant along the
edges of `S`; a rank function, decreasing along these edges, rules out cycles of tails.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial

set_option linter.unusedSectionVars false

universe uV uE

variable {V : Type uV} [Fintype V] [DecidableEq V]

/-- One step: contracting an edge whose tail carries exactly one other dart. -/
theorem flowPoly_contract_of_two {E : Type uE} [Fintype E] [DecidableEq E]
    (G : LoopMultigraph V E) (s : E) (hne : G.endAt s 0 ≠ G.endAt s 1) (d : HalfEdge E)
    (hd : d.1 ≠ s) (hdv : G.vertex d = G.endAt s 0)
    (htwo : ∀ h : HalfEdge E, G.vertex h = G.endAt s 0 → h = (s, 0) ∨ h = d) :
    flowPoly G = flowPoly (contractEdge G s) := by
  rw [flowPoly_delete_contract G s hne]
  have : flowPoly (deleteEdge G s) = 0 := by
    apply GoldenIdentity.flowPoly_eq_zero_of_lonely _ (⟨d.1, hd⟩, d.2)
    intro h hh
    have hv : G.vertex (h.1.1, h.2) = G.endAt s 0 := by
      rw [← hdv]; exact hh
    rcases htwo _ hv with h1 | h1
    · exact absurd (congrArg Prod.fst h1) h.1.2
    · obtain ⟨⟨x, hx⟩, j⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rfl
  rw [this, sub_zero]

/-- The graph with the edges of `S` removed and the vertices moved by `ψ`. -/
def suppress {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E) (S : Finset E) (ψ : V → V) :
    LoopMultigraph V {x // x ∉ S} := ⟨fun x i ↦ ψ (G.endAt x.1 i)⟩

/-- The hypotheses of the suppression: every edge of `S` has a tail (its end `0`) with one other
dart, tails are distinct, a rank decreases along the edges of `S`, `ψ` is constant along them and
fixes the other vertices carrying darts. -/
structure SuppressHyp {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E) (S : Finset E) (ψ : V → V)
    (ρ : V → ℕ) : Prop where
  other : ∀ s ∈ S, ∃ d : HalfEdge E, d.1 ≠ s ∧ G.vertex d = G.endAt s 0 ∧
    ∀ h : HalfEdge E, G.vertex h = G.endAt s 0 → h = (s, 0) ∨ h = d
  tail : ∀ s ∈ S, ∀ s' ∈ S, G.endAt s 0 = G.endAt s' 0 → s = s'
  rank : ∀ s ∈ S, ρ (G.endAt s 1) < ρ (G.endAt s 0)
  move : ∀ s ∈ S, ψ (G.endAt s 0) = ψ (G.endAt s 1)
  fix : ∀ h : HalfEdge E, (∀ s ∈ S, G.endAt s 0 ≠ G.vertex h) → ψ (G.vertex h) = G.vertex h

theorem suppress_empty {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (ψ : V → V) (hfix : ∀ h : HalfEdge E, ψ (G.vertex h) = G.vertex h) :
    flowPoly G = flowPoly (suppress G ∅ ψ) := by
  refine flowPoly_eq_of_relabel (Relabel.ofEdgeEquiv
    ⟨fun x ↦ ⟨x, by simp⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩ fun e i ↦ ?_)
  exact hfix (e, i)

theorem suppress_step {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (S : Finset E) (ψ : V → V) (ρ : V → ℕ) (hS : SuppressHyp G S ψ ρ) (s₀ : E) (hs₀ : s₀ ∈ S) :
    SuppressHyp (contractEdge G s₀) (S.subtype (· ≠ s₀)) ψ ρ := by
  have hcv : ∀ y, contractVertex G s₀ y = if y = G.endAt s₀ 0 then G.endAt s₀ 1 else y := fun _ ↦ rfl
  have hψcv : ∀ y, ψ (contractVertex G s₀ y) = ψ y := by
    intro y; rw [hcv]; split_ifs with h
    · rw [h]; exact (hS.move s₀ hs₀).symm
    · rfl
  have hrk₀ := hS.rank s₀ hs₀
  have hT : G.endAt s₀ 0 ≠ G.endAt s₀ 1 := fun h ↦ by rw [h] at hrk₀; exact lt_irrefl _ hrk₀
  obtain ⟨d₀, hd₀, hd₀v, hd₀two⟩ := hS.other s₀ hs₀
  have hend : ∀ (x : {x // x ≠ s₀}) i, (contractEdge G s₀).endAt x i =
      contractVertex G s₀ (G.endAt x.1 i) := fun _ _ ↦ rfl
  have hts : ∀ s ∈ S, s ≠ s₀ → G.endAt s 0 ≠ G.endAt s₀ 0 := fun s hs hne h ↦
    hne (hS.tail s hs s₀ hs₀ h)
  have hvtx : ∀ h : HalfEdge {x // x ≠ s₀}, (contractEdge G s₀).vertex h =
      contractVertex G s₀ (G.vertex (h.1.1, h.2)) := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, hsne⟩ hs
    rw [Finset.mem_subtype] at hs
    have hts' := hts s hs hsne
    obtain ⟨ds, hds, hdsv, hdstwo⟩ := hS.other s hs
    rw [hend, hcv, ite_eq_right hts']
    by_cases hth : G.endAt s 0 = G.endAt s₀ 1
    · -- the tail of `s` is the head of `s₀`: the other dart is `d₀`
      have hd₀s : d₀.1 ≠ s := by
        intro h
        rcases d₀ with ⟨x, j⟩
        change x = s at h
        subst h
        fin_cases j
        · exact hts' hd₀v
        · have hr := hS.rank x hs
          have hv : G.endAt x 1 = G.endAt s₀ 0 := hd₀v
          rw [hv, hth] at hr
          omega
      refine ⟨(⟨d₀.1, hd₀⟩, d₀.2), fun h ↦ hd₀s (congrArg Subtype.val h), ?_, ?_⟩
      · rw [hvtx, hcv]; simp only [Prod.mk.eta, hd₀v]; exact hth.symm
      · intro h hh
        rw [hvtx, hcv] at hh
        split_ifs at hh with h1
        · rcases hd₀two _ h1 with h2 | h2
          · exact absurd (congrArg Prod.fst h2) h.1.2
          · right
            obtain ⟨⟨x, hx⟩, j⟩ := h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            rfl
        · rcases hdstwo _ hh with h2 | h2
          · left
            obtain ⟨⟨x, hx⟩, j⟩ := h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            rfl
          · -- `ds` is `(s₀, 1)`, which is not a dart of the contraction
            exfalso
            have hs01 : G.vertex (s₀, 1) = G.endAt s 0 := hth.symm
            rcases hdstwo _ hs01 with h3 | h3
            · exact hsne (congrArg Prod.fst h3).symm
            · rw [← h3] at h2
              exact h.1.2 (congrArg Prod.fst h2)
    · have hds0 : ds.1 ≠ s₀ := by
        intro h
        rcases ds with ⟨x, j⟩
        change x = s₀ at h
        subst h
        fin_cases j
        · exact hts' hdsv.symm
        · exact hth hdsv.symm
      refine ⟨(⟨ds.1, hds0⟩, ds.2), fun h ↦ hds (congrArg Subtype.val h), ?_, ?_⟩
      · rw [hvtx, hcv]
        simp only [Prod.mk.eta, hdsv, ite_eq_right hts']
      · intro h hh
        rw [hvtx, hcv] at hh
        split_ifs at hh with h1
        · exact absurd hh.symm hth
        · rcases hdstwo _ hh with h2 | h2
          · left
            obtain ⟨⟨x, hx⟩, j⟩ := h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            rfl
          · right
            obtain ⟨⟨x, hx⟩, j⟩ := h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            rfl
  · rintro ⟨s, hsne⟩ hs ⟨s', hsne'⟩ hs' h
    rw [Finset.mem_subtype] at hs hs'
    rw [hend, hend, hcv, hcv, ite_eq_right (hts s hs hsne), ite_eq_right (hts s' hs' hsne')] at h
    exact Subtype.ext (hS.tail s hs s' hs' h)
  · rintro ⟨s, hsne⟩ hs
    rw [Finset.mem_subtype] at hs
    rw [hend, hend, hcv, hcv, ite_eq_right (hts s hs hsne)]
    have hr := hS.rank s hs
    split_ifs with h
    · rw [h] at hr; exact lt_trans hrk₀ hr
    · exact hr
  · rintro ⟨s, hsne⟩ hs
    rw [Finset.mem_subtype] at hs
    rw [hend, hend, hψcv, hψcv]
    exact hS.move s hs
  · intro h hh
    rw [hvtx, hψcv]
    by_cases h1 : G.vertex (h.1.1, h.2) = G.endAt s₀ 0
    · -- the vertex moves to `G.endAt s₀ 1`, which is not a tail
      rw [hcv, ite_eq_left h1, h1]
      have hnt : ∀ s ∈ S, G.endAt s 0 ≠ G.vertex (s₀, 1) := by
        intro s hs hs1
        by_cases hss : s = s₀
        · subst hss; exact hT hs1
        · have := hh ⟨s, hss⟩ (by rw [Finset.mem_subtype]; exact hs)
          apply this
          rw [hend, hvtx, hcv, hcv, ite_eq_right (hts s hs hss), ite_eq_left h1]
          exact hs1
      rw [hS.move s₀ hs₀]
      exact hS.fix (s₀, 1) hnt
    · rw [hcv, ite_eq_right h1]
      apply hS.fix
      intro s hs hs1
      by_cases hss : s = s₀
      · subst hss; exact h1 hs1.symm
      · apply hh ⟨s, hss⟩ (by rw [Finset.mem_subtype]; exact hs)
        rw [hend, hvtx, hcv, hcv, ite_eq_right (hts s hs hss), ite_eq_right h1]
        exact hs1

/-- **Suppression of vertices of degree two.** -/
theorem flowPoly_suppress (ψ : V → V) (ρ : V → ℕ) :
    ∀ (n : ℕ) (E : Type uE) [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
      (S : Finset E), S.card = n → SuppressHyp G S ψ ρ →
        flowPoly G = flowPoly (suppress G S ψ) := by
  intro n
  induction n with
  | zero =>
    intro E _ _ G S hn hS
    rw [Finset.card_eq_zero] at hn
    subst hn
    exact suppress_empty G ψ fun h ↦ hS.fix h (by simp)
  | succ n ih =>
    intro E _ _ G S hn hS
    obtain ⟨s₀, hs₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hrk₀ := hS.rank s₀ hs₀
    have hne : G.endAt s₀ 0 ≠ G.endAt s₀ 1 := fun h ↦ by rw [h] at hrk₀; exact lt_irrefl _ hrk₀
    obtain ⟨d₀, hd₀, hd₀v, hd₀two⟩ := hS.other s₀ hs₀
    rw [flowPoly_contract_of_two G s₀ hne d₀ hd₀ hd₀v hd₀two]
    have hcard : (S.subtype (· ≠ s₀)).card = n := by
      rw [Finset.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem hs₀, hn]
      rfl
    rw [ih _ _ _ hcard (suppress_step G S ψ ρ hS s₀ hs₀)]
    have hψcv : ∀ y, ψ (contractVertex G s₀ y) = ψ y := by
      intro y; unfold contractVertex; split_ifs with h
      · rw [h]; exact (hS.move s₀ hs₀).symm
      · rfl
    refine flowPoly_eq_of_relabel (Relabel.ofEdgeEquiv
      { toFun := fun y ↦ ⟨y.1.1, fun h ↦ y.2 (by rw [Finset.mem_subtype]; exact h)⟩
        invFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (h ▸ hs₀)⟩, fun h ↦ x.2 (by
          rw [Finset.mem_subtype] at h; exact h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } fun y i ↦ ?_)
    show ψ (G.endAt y.1.1 i) = ψ (contractVertex G s₀ (G.endAt y.1.1 i))
    rw [hψcv]

end GraphPuzzles.AK18
