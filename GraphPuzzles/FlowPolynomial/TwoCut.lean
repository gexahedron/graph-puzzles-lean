module

public import GraphPuzzles.FlowPolynomial.IsoTools

@[expose] public section

/-!
# Lemma sign-and-cut: two-edge cuts

Let `G` be a bridgeless cubic multigraph, `c` a two-colouring of its vertices and `e₁ ≠ e₂` two
edges such that every other edge has both ends of one colour while `e₁` and `e₂` join the two
colours (`IsTwoCut`).  The two sides with the halves of `e₁`, `e₂` as dangling edges are
`2`-poles `P_X`, `P_Y`, and `G` is their join (`isoJoin`); closing each side by an edge between
its two terminals gives `G₁`, `G₂` (`closeTwo`), and

* `(q - 1) F_G = F_{G₁} F_{G₂}` and `|E(G)| = |E(G₁)| + |E(G₂)|` (`flowPoly_twoCut`,
  `card_edges_twoCut`), the case `|S| = 2` of (eq:cut);
* `G₁`, `G₂` are cubic, bridgeless (their flow polynomials do not vanish, by Wakelin's theorem
  for `G`) and smaller than `G`;
* `Q(G) = Q(G₁) Q(G₂)`, so `Δ(G) = 0` forces `Δ(G₁) = Δ(G₂) = 0` (`gap_eq_zero_of_twoCut`);
* `G` is the `2`-sum of `G₁` and `G₂` along the new edges (`isoTwoSum`), so `G` is planar when
  `G₁`, `G₂` are (`isPlanar_of_twoCut_sides`, by the planarity lane's `isPlanar_twoSum`).

A connected bridgeless multigraph that is not `3`-edge-connected has such a cut
(`exists_twoCut`).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

set_option linter.unusedSectionVars false

universe u v

section Generic

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
  [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]

/-- The edges of the join of two `2`-poles and of the `2`-sum of their closures. -/
def joinTwoSumEdges : E₁ ⊕ (E₂ ⊕ Fin 2) ≃ (E₁ ⊕ Unit) ⊕ (E₂ ⊕ Unit) where
  toFun x := match x with
    | Sum.inl e => Sum.inl (Sum.inl e)
    | Sum.inr (Sum.inl e) => Sum.inr (Sum.inl e)
    | Sum.inr (Sum.inr k) => if k = 0 then Sum.inl (Sum.inr ()) else Sum.inr (Sum.inr ())
  invFun y := match y with
    | Sum.inl (Sum.inl e) => Sum.inl e
    | Sum.inl (Sum.inr _) => Sum.inr (Sum.inr 0)
    | Sum.inr (Sum.inl e) => Sum.inr (Sum.inl e)
    | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr 1)
  left_inv x := by
    rcases x with e | e | k
    · rfl
    · rfl
    · rcases fin2_cases k with rfl | rfl <;> rfl
  right_inv y := by
    rcases y with (e | _) | (e | _) <;> rfl

/-- **The join of two `2`-poles is the `2`-sum of their closures** along the closing edges. -/
def isoJoinTwoSum (G₁ : LoopMultigraph V₁ E₁) (att₁ : Fin 2 → V₁) (G₂ : LoopMultigraph V₂ E₂)
    (att₂ : Fin 2 → V₂) :
    EndpointIso (glue G₁ att₁ (rJoin G₂ att₂))
      (Planarity.twoSum (closeTwo G₁ att₁) (Sum.inr ()) (closeTwo G₂ att₂) (Sum.inr ())) :=
  EndpointIso.ofEnds (Equiv.sumCongr (Equiv.sumEmpty V₁ Empty).symm (Equiv.sumEmpty V₂ Empty).symm)
    joinTwoSumEdges (fun _ ↦ false) fun x i ↦ by
      rcases x with e | e | k
      · simp [joinTwoSumEdges, Planarity.twoSum]
      · simp [joinTwoSumEdges, Planarity.twoSum, rJoin, place]
      · rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;>
          simp [joinTwoSumEdges, Planarity.twoSum, rJoin, place]

end Generic

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The two cut edges. -/
def cutEdge (e₁ e₂ : E) : Fin 2 → E := ![e₁, e₂]

/-- A two-edge cut: `e₁ ≠ e₂` join the two colours of `c`, every other edge is monochromatic. -/
structure IsTwoCut (G : LoopMultigraph V E) (c : V → Bool) (e₁ e₂ : E) : Prop where
  ne : e₁ ≠ e₂
  const : ∀ g, g ≠ e₁ → g ≠ e₂ → c (G.endAt g 0) = c (G.endAt g 1)
  cross : ∀ k, c (G.endAt (cutEdge e₁ e₂ k) 0) ≠ c (G.endAt (cutEdge e₁ e₂ k) 1)

/-- The vertices of `G` are those of the two sides. -/
noncomputable def colourEquiv (c : V → Bool) : {x // c x = true} ⊕ {x // c x = false} ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · have := a.2; rw [h, b.2] at this; exact absurd this (by decide)
      · have := a.2; rw [h, b.2] at this; exact absurd this (by decide)
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro x
      cases hx : c x
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩)

theorem bridgeless_of_evR_ne_zero {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    [DecidableEq E'] (H : LoopMultigraph V' E') (h : evR (flowPoly H) aG ≠ 0) :
    H.IsBridgeless := by
  by_contra hb
  rw [flowPoly_eq_zero_of_not_bridgeless hb] at h
  exact h (by simp [evR])

/-- The end of the `k`-th cut edge of colour `true`. -/
def side (G : LoopMultigraph V E) (c : V → Bool) (e₁ e₂ : E) (k : Fin 2) : Fin 2 :=
  if c (G.endAt (cutEdge e₁ e₂ k) 0) = true then 0 else 1

theorem cutEdge_eq (e₁ e₂ : E) (k : Fin 2) : cutEdge e₁ e₂ k = e₁ ∨ cutEdge e₁ e₂ k = e₂ := by
  rcases fin2_cases k with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

namespace IsTwoCut

variable {G : LoopMultigraph V E} {c : V → Bool} {e₁ e₂ : E} (T : IsTwoCut G c e₁ e₂)
include T

noncomputable section

theorem c_side (k : Fin 2) : c (G.endAt (cutEdge e₁ e₂ k) (side G c e₁ e₂ k)) = true := by
  have := T.cross k
  unfold side
  split_ifs with h
  · exact h
  · simp only [Bool.not_eq_true] at h
    rw [h] at this
    simpa using this.symm

theorem c_side_rev (k : Fin 2) :
    c (G.endAt (cutEdge e₁ e₂ k) (Fin.rev (side G c e₁ e₂ k))) = false := by
  have := T.cross k
  unfold side
  split_ifs with h
  · rw [h] at this
    simpa using this.symm
  · simpa using h

theorem c_one (g : E) (h1 : g ≠ e₁) (h2 : g ≠ e₂) (i : Fin 2) :
    c (G.endAt g i) = c (G.endAt g 0) := by
  rcases fin2_cases i with rfl | rfl
  · rfl
  · exact (T.const g h1 h2).symm

/-- The side of colour `true`. -/
def sideX : LoopMultigraph {x // c x = true} {e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = true} :=
  ⟨fun e i ↦ ⟨G.endAt e.1 i, by rw [T.c_one e.1 e.2.1 e.2.2.1]; exact e.2.2.2⟩⟩

/-- The side of colour `false`. -/
def sideY : LoopMultigraph {x // c x = false} {e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = false} :=
  ⟨fun e i ↦ ⟨G.endAt e.1 i, by rw [T.c_one e.1 e.2.1 e.2.2.1]; exact e.2.2.2⟩⟩

/-- The terminals on the side of colour `true`. -/
def attX (k : Fin 2) : {x // c x = true} :=
  ⟨G.endAt (cutEdge e₁ e₂ k) (side G c e₁ e₂ k), T.c_side k⟩

/-- The terminals on the side of colour `false`. -/
def attY (k : Fin 2) : {x // c x = false} :=
  ⟨G.endAt (cutEdge e₁ e₂ k) (Fin.rev (side G c e₁ e₂ k)), T.c_side_rev k⟩

/-- The first closed side `G₁`. -/
abbrev G₁ := closeTwo T.sideX T.attX
/-- The second closed side `G₂`. -/
abbrev G₂ := closeTwo T.sideY T.attY

/-- The edges of `G` are those of the two sides and the two cut edges. -/
def edgeEquiv : {e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = true} ⊕
    ({e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = false} ⊕ Fin 2) ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim Subtype.val (cutEdge e₁ e₂))) (by
    constructor
    · rintro (a | a | k) (b | b | k') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · have := a.2.2.2; rw [h, b.2.2.2] at this; exact absurd this (by decide)
      · rcases cutEdge_eq e₁ e₂ k' with h' | h'
        · exact absurd (h.trans h') a.2.1
        · exact absurd (h.trans h') a.2.2.1
      · have := a.2.2.2; rw [h, b.2.2.2] at this; exact absurd this (by decide)
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
      · rcases cutEdge_eq e₁ e₂ k' with h' | h'
        · exact absurd (h.trans h') a.2.1
        · exact absurd (h.trans h') a.2.2.1
      · rcases cutEdge_eq e₁ e₂ k with h' | h'
        · exact absurd (h.symm.trans h') b.2.1
        · exact absurd (h.symm.trans h') b.2.2.1
      · rcases cutEdge_eq e₁ e₂ k with h' | h'
        · exact absurd (h.symm.trans h') b.2.1
        · exact absurd (h.symm.trans h') b.2.2.1
      · congr 2
        rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases k' with rfl | rfl
        · rfl
        · exact absurd h T.ne
        · exact absurd h.symm T.ne
        · rfl
    · intro e
      by_cases h1 : e = e₁
      · exact ⟨Sum.inr (Sum.inr 0), h1.symm⟩
      by_cases h2 : e = e₂
      · exact ⟨Sum.inr (Sum.inr 1), h2.symm⟩
      cases hx : c (G.endAt e 0)
      · exact ⟨Sum.inr (Sum.inl ⟨e, h1, h2, hx⟩), rfl⟩
      · exact ⟨Sum.inl ⟨e, h1, h2, hx⟩, rfl⟩)

/-- **`G` is the join of its two sides.** -/
def isoJoin : EndpointIso (glue T.sideX T.attX (rJoin T.sideY T.attY)) G :=
  EndpointIso.ofEnds (colourEquiv c) T.edgeEquiv
    (Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ false) fun k ↦ decide (side G c e₁ e₂ k = 1)))
    fun x i ↦ by
      rcases x with e | e | k
      · rfl
      · rfl
      · simp only [edgeEquiv, colourEquiv, Equiv.ofBijective_apply, Sum.elim_inr]
        unfold side
        by_cases h : c (G.endAt (cutEdge e₁ e₂ k) 0) = true
        · rcases fin2_cases i with rfl | rfl <;>
            simp [h, side, attX, attY, rJoin, place]
        · rcases fin2_cases i with rfl | rfl <;>
            simp [h, side, attX, attY, rJoin, place]

/-- **`G` is the `2`-sum of `G₁` and `G₂`.** -/
def isoTwoSum : EndpointIso G (Planarity.twoSum T.G₁ (Sum.inr ()) T.G₂ (Sum.inr ())) :=
  EndpointIso.comp (EndpointIso.symm T.isoJoin) (isoJoinTwoSum T.sideX T.attX T.sideY T.attY)

/-- **Equation (two-cut)**: `(q - 1) F_G = F_{G₁} F_{G₂}`. -/
theorem flowPoly_twoCut : (X - 1) * flowPoly G = flowPoly T.G₁ * flowPoly T.G₂ := by
  rw [← flowPoly_eq_of_relabel (Relabel.ofEndpointIso T.isoJoin),
    flowPoly_join_two T.sideY T.attY (by simp) _ T.sideX T.attX rfl, flowPoly_graphA_two,
    flowPoly_graphA_two]

theorem card_edges_twoCut :
    Fintype.card E = Fintype.card {e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = true} +
      Fintype.card {e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = false} + 2 := by
  rw [← Fintype.card_congr T.edgeEquiv]
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

theorem card_vert_twoCut :
    Fintype.card V = Fintype.card {x // c x = true} + Fintype.card {x // c x = false} := by
  rw [← Fintype.card_congr (colourEquiv c), Fintype.card_sum]

theorem card_G₁_lt : Fintype.card ({x // c x = true} ⊕ Empty) < Fintype.card V := by
  have := T.card_vert_twoCut
  have hY : 0 < Fintype.card {x // c x = false} := Fintype.card_pos_iff.mpr ⟨T.attY 0⟩
  simp only [Fintype.card_sum, Fintype.card_empty, add_zero]
  omega

theorem card_G₂_lt : Fintype.card ({x // c x = false} ⊕ Empty) < Fintype.card V := by
  have := T.card_vert_twoCut
  have hX : 0 < Fintype.card {x // c x = true} := Fintype.card_pos_iff.mpr ⟨T.attX 0⟩
  simp only [Fintype.card_sum, Fintype.card_empty, add_zero]
  omega

theorem cubic_G₁ (hcub : ∀ x, G.degree x = 3) : ∀ x, T.G₁.degree x = 3 := by
  rintro (x | x)
  · rw [degree_closeTwo_inl, ← degree_join_inl T.sideX T.attX T.sideY T.attY,
      ← EndpointIso.degree_eq T.isoJoin]
    exact hcub _
  · exact x.elim

theorem cubic_G₂ (hcub : ∀ x, G.degree x = 3) : ∀ x, T.G₂.degree x = 3 := by
  rintro (x | x)
  · rw [degree_closeTwo_inl, ← degree_join_inr T.sideX T.attX T.sideY T.attY,
      ← EndpointIso.degree_eq T.isoJoin]
    exact hcub _
  · exact x.elim

theorem evR_twoCut (q : ℝ) :
    (q - 1) * evR (flowPoly G) q = evR (flowPoly T.G₁) q * evR (flowPoly T.G₂) q := by
  have := congrArg (fun P ↦ evR P q) T.flowPoly_twoCut
  simpa [evR_mul, evR_X_sub_one] using this

theorem bridgeless_G₁ (hb : G.IsBridgeless) : T.G₁.IsBridgeless := by
  refine bridgeless_of_evR_ne_zero _ fun h ↦ ?_
  have := T.evR_twoCut aG
  rw [h, zero_mul] at this
  rcases mul_eq_zero.mp this with h' | h'
  · linarith [aG_lt_one]
  · exact evR_aG_ne_zero G hb h'

theorem bridgeless_G₂ (hb : G.IsBridgeless) : T.G₂.IsBridgeless := by
  refine bridgeless_of_evR_ne_zero _ fun h ↦ ?_
  have := T.evR_twoCut aG
  rw [h, mul_zero] at this
  rcases mul_eq_zero.mp this with h' | h'
  · linarith [aG_lt_one]
  · exact evR_aG_ne_zero G hb h'

/-- `Q(G) = Q(G₁) Q(G₂)`, in the form `(a - 1)² L(G) = L(G₁) L(G₂)`, `(a - 1)² R(G) = R(G₁) R(G₂)`. -/
theorem gapL_twoCut : (aG - 1) ^ 2 * gapL G = gapL T.G₁ * gapL T.G₂ := by
  unfold gapL
  have hb := T.evR_twoCut bG
  rw [bG_sub_one] at hb
  have hE := T.card_edges_twoCut
  simp only [Fintype.card_sum, Fintype.card_unit]
  rw [hE]
  linear_combination (-phi) ^ (Fintype.card {e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = true} +
    Fintype.card {e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = false} + 2) * hb

theorem gapR_twoCut : (aG - 1) ^ 2 * gapR G = gapR T.G₁ * gapR T.G₂ := by
  unfold gapR
  have ha := T.evR_twoCut aG
  rw [← mul_pow, ha, mul_pow]

/-- **`Δ(G) = 0` gives `Δ(G₁) = Δ(G₂) = 0`.** -/
theorem gap_eq_zero_of_twoCut (hcub : ∀ x, G.degree x = 3) (hb : G.IsBridgeless)
    (h : gap G = 0) : gap T.G₁ = 0 ∧ gap T.G₂ = 0 := by
  have hb₁ := T.bridgeless_G₁ hb
  have hb₂ := T.bridgeless_G₂ hb
  have hLR : gapL G = gapR G := by unfold gap at h; linarith
  have key : gapL T.G₁ * gapL T.G₂ = gapR T.G₁ * gapR T.G₂ := by
    rw [← T.gapL_twoCut, ← T.gapR_twoCut, hLR]
  obtain ⟨h₁, h₂⟩ := eq_of_mul_eq_of_le (gapR_pos _ hb₁) (gapR_pos _ hb₂)
    (gapR_le_gapL _ (T.cubic_G₁ hcub) hb₁) (gapR_le_gapL _ (T.cubic_G₂ hcub) hb₂) key
  unfold gap
  exact ⟨by rw [h₁]; ring, by rw [h₂]; ring⟩

/-- **The planar case of the two-cut step**: `G` is planar when `G₁` and `G₂` are. -/
theorem isPlanar_of_twoCut_sides (hb : G.IsBridgeless) (h₁ : Planarity.IsPlanar T.G₁)
    (h₂ : Planarity.IsPlanar T.G₂) : Planarity.IsPlanar G :=
  (Planarity.isPlanar_congr T.isoTwoSum).mpr
    (Planarity.isPlanar_twoSum h₁ h₂ (T.bridgeless_G₁ hb (Sum.inr ())))

end

end IsTwoCut

/-- A connected bridgeless multigraph that is not `3`-edge-connected has a two-edge cut. -/
theorem exists_twoCut {G : LoopMultigraph V E} (hconn : G.IsConnected) (hb : G.IsBridgeless)
    (h3 : ¬ Planarity.IsThreeEdgeConnected G) : ∃ c e₁ e₂, IsTwoCut G c e₁ e₂ := by
  unfold Planarity.IsThreeEdgeConnected at h3
  push Not at h3
  obtain ⟨e, f, c, hc, u, w, huw⟩ := h3
  have hall : ∀ g, (∀ g', g' ≠ g → c (G.endAt g' 0) = c (G.endAt g' 1)) → False := by
    intro g hg
    have hgc := hb g c hg
    refine huw (hconn c (fun g' ↦ ?_) u w)
    by_cases h : g' = g
    · rw [h]; exact hgc
    · exact hg g' h
  have hce : c (G.endAt e 0) ≠ c (G.endAt e 1) := by
    intro he
    refine hall f fun g hgf ↦ ?_
    by_cases hge : g = e
    · rw [hge]; exact he
    · exact hc g hge hgf
  have hcf : c (G.endAt f 0) ≠ c (G.endAt f 1) := by
    intro hf
    refine hall e fun g hge ↦ ?_
    by_cases hgf : g = f
    · rw [hgf]; exact hf
    · exact hc g hge hgf
  have hef : e ≠ f := by
    rintro rfl
    exact hall e fun g hge ↦ hc g hge hge
  refine ⟨c, e, f, hef, hc, fun k ↦ ?_⟩
  rcases fin2_cases k with rfl | rfl
  · exact hce
  · exact hcf

end GraphPuzzles.FlowPolynomial
