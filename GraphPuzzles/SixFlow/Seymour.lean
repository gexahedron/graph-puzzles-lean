module

public import GraphPuzzles.SixFlow.SeymourLemma
public import GraphPuzzles.Graph.Bridgeless
public import CDCLean.GeneralGraph

@[expose] public section

/-!
# Seymour's 6-flow theorem

Every bridgeless finite graph (loops and multiple edges allowed) has a nowhere-zero 6-flow
(Seymour, *Nowhere-zero 6-flows*, JCTB 30 (1981) 130–135).

Seymour reduces to 3-edge-connected graphs: a minimal counterexample has no cut of size 0 or 2,
since the two sides of a small cut can be merged (for an empty cut) or one of the two cut edges
can be contracted (for a 2-cut): a flow of the smaller graph extends, and the value on the
contracted edge equals, up to sign, the value on the other cut edge. For 3-edge-connected graphs
Seymour's lemma (`exists_pairFlow_of_threeEdgeConnected`) gives a nowhere-zero
`ℤ₂ × ℤ₃`-flow, which becomes an integer 6-flow by Tutte's lifting theorem
(`exists_sixFlow_of_pairFlow`).

Both reductions are done by identifying two vertices `u ≠ w` (`contract`), with the vertex type
`{x // x ≠ w}`; identification preserves bridgelessness (a 2-colouring pulls back).

The last part transports the theorem to `CDCLean.FiniteGraph` and proves the statement
`CDCLean.FiniteGraph.SeymourSixFlowStatement` of the `cdc_lean` package.
-/

namespace GraphPuzzles.SixFlow

open scoped BigOperators
open GraphPuzzles.LoopMultigraph

universe u v

section Contraction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {A : Type*} [AddCommGroup A]

/-- The graph obtained by mapping the vertices along `r`. -/
def mapVertices {V' : Type*} [Fintype V'] (G : LoopMultigraph V E) (r : V → V') :
    LoopMultigraph V' E :=
  ⟨fun f i ↦ r (G.endAt f i)⟩

variable {G : LoopMultigraph V E}

/-- The divergence in the image graph is the sum of the divergences over the fibre. -/
theorem div_mapVertices {V' : Type*} [Fintype V'] [DecidableEq V'] (r : V → V') (F : E → A)
    (y : V') : div (mapVertices G r) F y = ∑ x ∈ Finset.univ.filter (fun x ↦ r x = y), div G F x := by
  simp only [div, mapVertices]
  rw [Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;>
    rw [Finset.sum_ite_eq] <;> simp <;> exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

omit [DecidableEq V] in
/-- Identifying vertices preserves bridgelessness. -/
theorem isBridgeless_mapVertices {V' : Type*} [Fintype V'] (hG : G.IsBridgeless) (r : V → V') :
    (mapVertices G r).IsBridgeless :=
  fun e c hc ↦ hG e (c ∘ r) hc

/-- The map identifying `w` with `u`. -/
def contract (u w : V) (huw : u ≠ w) (x : V) : {x : V // x ≠ w} :=
  if h : x = w then ⟨u, huw⟩ else ⟨x, h⟩

omit [Fintype V] in
theorem contract_eq_iff {u w : V} (huw : u ≠ w) (x y : V) (hy : y ≠ w) :
    contract u w huw x = ⟨y, hy⟩ ↔ (x = y ∨ (x = w ∧ y = u)) := by
  by_cases h : x = w
  · have hc : contract u w huw x = ⟨u, huw⟩ := dite_eq_left h
    rw [hc]
    constructor
    · intro h'
      rw [Subtype.mk.injEq] at h'
      exact Or.inr ⟨h, h'.symm⟩
    · rintro (h' | ⟨-, h'⟩)
      · exact absurd (h'.symm.trans h) hy
      · exact Subtype.ext h'.symm
  · have hc : contract u w huw x = ⟨x, h⟩ := dite_eq_right h
    rw [hc]
    constructor
    · intro h'
      rw [Subtype.mk.injEq] at h'
      exact Or.inl h'
    · rintro (h' | ⟨h', -⟩)
      · exact Subtype.ext h'
      · exact absurd h' h

theorem div_contract_of_ne {u w : V} (huw : u ≠ w) (F : E → A) {x : V} (hxu : x ≠ u)
    (hxw : x ≠ w) : div G F x = div (mapVertices G (contract u w huw)) F ⟨x, hxw⟩ := by
  rw [div_mapVertices]
  have : Finset.univ.filter (fun y ↦ contract u w huw y = ⟨x, hxw⟩) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [contract_eq_iff]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact h
      · exact absurd h hxu
    · exact Or.inl
  rw [this, Finset.sum_singleton]

theorem div_contract_self {u w : V} (huw : u ≠ w) (F : E → A) :
    div G F u + div G F w = div (mapVertices G (contract u w huw)) F ⟨u, huw⟩ := by
  rw [div_mapVertices]
  have : Finset.univ.filter (fun y ↦ contract u w huw y = ⟨u, huw⟩) = {u, w} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [contract_eq_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h, rfl⟩
  rw [this, Finset.sum_pair huw]

theorem contract_lt_card (w : V) : Fintype.card {x : V // x ≠ w} < Fintype.card V :=
  Fintype.card_subtype_lt (p := fun x ↦ x ≠ w) (x := w) (fun h ↦ h rfl)

/-- Changing the value on one edge. -/
theorem div_update [DecidableEq E] (F : E → A) (e : E) (t : A) (x : V) :
    div G (Function.update F e t) x = div G (Function.update F e 0) x +
      ((if G.endAt e 0 = x then t else 0) - (if G.endAt e 1 = x then t else 0)) := by
  have hsplit : Function.update F e t = Function.update F e 0 + Pi.single e t := by
    funext f
    by_cases hf : f = e
    · subst hf; simp
    · simp [hf]
  rw [hsplit, div_add]
  congr 1
  unfold div
  congr 1
  · rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hf
      simp [hf]
    · simp
  · rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hf
      simp [hf]
    · simp

/-- The value on a loop does not affect the divergence. -/
theorem div_update_loop [DecidableEq E] (F : E → A) {e : E} (he : G.endAt e 0 = G.endAt e 1)
    (t : A) (x : V) : div G (Function.update F e t) x = div G F x := by
  have h1 := div_update (G := G) F e t x
  have h2 := div_update (G := G) F e (F e) x
  rw [Function.update_eq_self] at h2
  rw [h1, h2, he, sub_self, sub_self]

end Contraction

section Reduction

variable {E : Type v} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
/-- A bridgeless graph has no cut with exactly one edge. -/
theorem cutCard_ne_one {V : Type u} [Fintype V] [DecidableEq V] {G : LoopMultigraph V E}
    (hG : G.IsBridgeless) (X : Finset V) : cutCard G X ≠ 1 := by
  intro h
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
  have hcross : ∀ f, Crosses G X f ↔ f = e := fun f ↦ by
    have := congrArg (f ∈ ·) he
    simpa using this
  have := hG e (fun v ↦ decide (v ∈ X)) (fun f hf ↦ by
    have := (hcross f).not.mpr hf
    rw [crosses_iff_ne] at this
    by_cases h0 : G.endAt f 0 ∈ X <;> by_cases h1 : G.endAt f 1 ∈ X <;> simp_all)
  have hc := (hcross e).mpr rfl
  rw [crosses_iff_ne] at hc
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp_all

omit [DecidableEq E] in
/-- The sum of the divergences over `X` is determined by the edges crossing `X`. -/
theorem sum_div_cut {V : Type u} [Fintype V] [DecidableEq V] {G : LoopMultigraph V E}
    {A : Type*} [AddCommGroup A] (F : E → A) (X : Finset V) {s : Finset E}
    (hs : ∀ f, Crosses G X f → f ∈ s) :
    ∑ x ∈ X, div G F x =
      (∑ f ∈ s, if G.endAt f 0 ∈ X ∧ G.endAt f 1 ∉ X then F f else 0) -
        ∑ f ∈ s, if G.endAt f 0 ∉ X ∧ G.endAt f 1 ∈ X then F f else 0 := by
  rw [sum_div_eq_cross]
  congr 1
  · refine (Finset.sum_subset (Finset.subset_univ s) fun f _ hf ↦ ?_).symm
    rw [ite_eq_right fun h ↦ hf (hs f (Or.inl h))]
  · refine (Finset.sum_subset (Finset.subset_univ s) fun f _ hf ↦ ?_).symm
    rw [ite_eq_right fun h ↦ hf (hs f (Or.inr h))]

/-- **Seymour's theorem**, group form: every bridgeless graph has a nowhere-zero
`ℤ₂ × ℤ₃`-flow. -/
theorem exists_pairFlow_of_isBridgeless {V : Type u} [Fintype V] [DecidableEq V]
    (G : LoopMultigraph V E) (hG : G.IsBridgeless) :
    ∃ F : E → ZMod 2 × ZMod 3, IsFlow G F ∧ ∀ e, F e ≠ 0 := by
  suffices h : ∀ n, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : LoopMultigraph V E),
      Fintype.card V = n → G.IsBridgeless →
        ∃ F : E → ZMod 2 × ZMod 3, IsFlow G F ∧ ∀ e, F e ≠ 0 from h _ V G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G hn hG
  by_cases h3 : IsThreeEdgeConnected G
  · exact exists_pairFlow_of_threeEdgeConnected h3
  simp only [IsThreeEdgeConnected, not_forall, not_le] at h3
  obtain ⟨X, ⟨u, huX⟩, ⟨w, hwX⟩, hcut⟩ := h3
  have hne1 := cutCard_ne_one hG X
  have huw : u ≠ w := fun h ↦ hwX (h ▸ huX)
  rcases (by omega : cutCard G X = 0 ∨ cutCard G X = 2) with h0 | h2
  · -- An empty cut: identify `u ∈ X` with `w ∉ X`.
    have hlt := contract_lt_card (V := V) w
    obtain ⟨F, hF, hnz⟩ := ih _ (hn ▸ hlt) {x : V // x ≠ w}
      (mapVertices G (contract u w huw)) rfl (isBridgeless_mapVertices hG _)
    refine ⟨F, ?_, hnz⟩
    have hother : ∀ x, x ≠ u → x ≠ w → div G F x = 0 := fun x hxu hxw ↦ by
      rw [div_contract_of_ne huw F hxu hxw, hF]
    have hpair : div G F u + div G F w = 0 := by
      rw [div_contract_self huw F, hF]
    have hnone : ∀ f, Crosses G X f → f ∈ (∅ : Finset E) := by
      intro f hf
      have : (Finset.univ.filter (Crosses G X)) = ∅ := Finset.card_eq_zero.mp h0
      have hmem : f ∈ Finset.univ.filter (Crosses G X) := by simp [hf]
      rw [this] at hmem
      exact hmem
    have hsum := sum_div_cut (G := G) F X hnone
    simp only [Finset.sum_empty, sub_zero] at hsum
    rw [← Finset.add_sum_erase X _ huX, Finset.sum_eq_zero (fun x hx ↦ hother x
      (Finset.ne_of_mem_erase hx) (fun h ↦ hwX (h ▸ Finset.mem_of_mem_erase hx))),
      add_zero] at hsum
    have hw0 : div G F w = 0 := by rw [hsum, zero_add] at hpair; exact hpair
    intro x
    by_cases hxu : x = u
    · rw [hxu, hsum]
    by_cases hxw : x = w
    · rw [hxw, hw0]
    exact hother x hxu hxw
  · -- A 2-cut `{e, e'}`: contract `e`.
    obtain ⟨e, e', hee', hcut2⟩ := Finset.card_eq_two.mp h2
    have hcross : ∀ f, Crosses G X f → f ∈ ({e, e'} : Finset E) := fun f hf ↦ by
      rw [← hcut2]; simp [hf]
    have hecross : Crosses G X e := by
      have : e ∈ Finset.univ.filter (Crosses G X) := by rw [hcut2]; simp
      simpa using this
    have he'cross : Crosses G X e' := by
      have : e' ∈ Finset.univ.filter (Crosses G X) := by rw [hcut2]; simp
      simpa using this
    set a := G.endAt e 0 with ha
    set b := G.endAt e 1 with hb
    have hab : a ≠ b := by
      intro h
      rw [crosses_iff_ne, ← ha, ← hb, h] at hecross
      tauto
    have hlt := contract_lt_card (V := V) b
    obtain ⟨F', hF', hnz'⟩ := ih _ (hn ▸ hlt) {x : V // x ≠ b}
      (mapVertices G (contract a b hab)) rfl (isBridgeless_mapVertices hG _)
    let G' := mapVertices G (contract a b hab)
    have hloop : G'.endAt e 0 = G'.endAt e 1 := by
      show contract a b hab (G.endAt e 0) = contract a b hab (G.endAt e 1)
      rw [← ha, ← hb]
      unfold contract
      rw [dite_eq_right hab, dite_eq_left rfl]
    let s := div G (Function.update F' e 0) a
    let F := Function.update F' e (-s)
    have hG'F : ∀ y, div G' F y = 0 := fun y ↦ by
      rw [div_update_loop F' hloop, hF']
    have hother : ∀ x, x ≠ a → x ≠ b → div G F x = 0 := fun x hxa hxb ↦ by
      rw [div_contract_of_ne hab F hxa hxb]
      exact hG'F _
    have hFa : div G F a = 0 := by
      rw [div_update F' e (-s) a, ← ha, ← hb, ite_eq_left rfl, ite_eq_right (Ne.symm hab), sub_zero]
      exact add_neg_cancel s
    have hpair : div G F a + div G F b = 0 := by
      rw [div_contract_self hab F]
      exact hG'F _
    have hFb : div G F b = 0 := by rw [hFa, zero_add] at hpair; exact hpair
    have hflow : IsFlow G F := by
      intro x
      by_cases hxa : x = a
      · rw [hxa, hFa]
      by_cases hxb : x = b
      · rw [hxb, hFb]
      exact hother x hxa hxb
    refine ⟨F, hflow, fun f ↦ ?_⟩
    by_cases hfe : f = e
    · subst hfe
      intro hzero
      have hsum := sum_div_cut (G := G) F X hcross
      rw [Finset.sum_eq_zero (fun x _ ↦ hflow x), Finset.sum_pair hee',
        Finset.sum_pair hee'] at hsum
      have hFe' : F e' ≠ 0 := by
        simp only [F, Function.update_of_ne (Ne.symm hee')]
        exact hnz' e'
      rw [hzero] at hsum
      rw [crosses_iff_ne] at he'cross
      by_cases h0 : G.endAt e' 0 ∈ X <;> by_cases h1 : G.endAt e' 1 ∈ X <;>
        simp only [h0, h1, and_true, and_false, not_true, not_false_iff,
          ite_true, ite_eq_right, ite_self, add_zero, zero_add, sub_zero, zero_sub] at hsum <;>
        first
          | exact hFe' hsum.symm
          | exact hFe' (neg_eq_zero.mp hsum.symm)
          | tauto
    · simp only [F, Function.update_of_ne hfe]
      exact hnz' f

/-- **Seymour's 6-flow theorem** for graphs with loops and multiple edges. -/
theorem exists_sixFlow_of_isBridgeless {V : Type u} [Fintype V] [DecidableEq V]
    (G : LoopMultigraph V E) (hG : G.IsBridgeless) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 6 := by
  obtain ⟨F, hF, hnz⟩ := exists_pairFlow_of_isBridgeless G hG
  exact exists_sixFlow_of_pairFlow hF hnz

end Reduction

/-! ### The statement of `cdc_lean` -/

/-- The loop multigraph underlying a loopless `cdc_lean` graph. -/
def ofFiniteGraph {V E : Type*} [Fintype V] [Fintype E] (G : CDCLean.FiniteGraph V E) :
    LoopMultigraph V E :=
  ⟨G.endAt⟩

theorem isBridgeless_ofFiniteGraph {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : CDCLean.FiniteGraph V E} (hG : G.Bridgeless) :
    (ofFiniteGraph G).IsBridgeless := by
  intro e c hc
  by_contra hne
  apply hG (Finset.univ.filter fun v ↦ c v = true)
  have : CDCLean.FiniteGraph.cut G (Finset.univ.filter fun v ↦ c v = true) = {e} := by
    ext f
    simp only [CDCLean.FiniteGraph.cut, CDCLean.FiniteGraph.Crosses, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hf
      by_contra hfe
      have := hc f hfe
      exact hf (by simp only [ofFiniteGraph] at this; rw [this])
    · intro hfe h
      rw [hfe] at h
      apply hne
      simp only [ofFiniteGraph]
      cases h0 : c (G.endAt e 0) <;> cases h1 : c (G.endAt e 1) <;> simp_all
  rw [this, Finset.card_singleton]

/-- **Seymour's 6-flow theorem**, in the form stated by the `cdc_lean` package. -/
theorem seymourSixFlowStatement : CDCLean.FiniteGraph.SeymourSixFlowStatement.{u, v} := by
  intro V E _ _ _ _ G hG
  obtain ⟨φ, hφ, hb⟩ := exists_sixFlow_of_isBridgeless (ofFiniteGraph G)
    (isBridgeless_ofFiniteGraph hG)
  refine ⟨⟨φ, fun v ↦ hφ v, fun e ↦ ?_⟩⟩
  have h := hb e
  rw [Int.abs_eq_natAbs] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end GraphPuzzles.SixFlow
