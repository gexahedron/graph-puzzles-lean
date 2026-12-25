module

public import GraphPuzzles.GoldenIdentity.Flip
public import GraphPuzzles.GoldenIdentity.Tutte

@[expose] public section

/-!
# Tutte's relation for an edge of a planar graph

For a planar rotation `ρ` of `G` and a dart `x` satisfying `FlipHyp` (both ends of the edge
`e` of `x` have degree three and the ten darts around `e` are distinct), we cut `G` along the
five local edges `e, h₁, h₂, h₃, h₄`: the rest is a four-terminal graph `K` with terminals the far
ends of `h₁, h₂, h₃, h₄`, and

* `G` is `K` glued to the H-cap `rH`,
* `G - e` is `K` glued to `r12`,
* `G' - e` (`G'` the flip) is `K` glued to `r23`,

while `ρ` makes `K` a planar piece.  Tutte's relation for planar pieces then gives
`(Q² - 3Q + 1) ∣ Q F_G - (Q - 1) F_{G' - e} + F_{G - e}` (`tutte_flip`).
-/

namespace GraphPuzzles.GoldenIdentity

open GraphPuzzles LoopMultigraph FlowPolynomial Equiv Polynomial Function
open GraphPuzzles.Planarity hiding deleteEdge

set_option linter.unusedSectionVars false

/-! ### Relabelling helpers -/

section Helpers

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
  [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
  {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂}

/-- A relabelling with prescribed reversals, whose vertex map has a left inverse on the ends. -/
def relabelOfLeftInverseFlip (τ : E₁ ≃ E₂) (σ : V₁ → V₂) (ψ : V₂ → V₁) (fl : E₁ → Bool)
    (hψ : ∀ e i, ψ (σ (G₁.endAt e i)) = G₁.endAt e i)
    (h : ∀ e i, G₂.endAt (τ e) i = σ (G₁.endAt e (if fl e then Fin.rev i else i))) :
    Relabel G₁ G₂ where
  edge := τ
  vert := σ
  flip := fl
  endAt_edge := h
  inj e i e' i' hσ := by rw [← hψ e i, ← hψ e' i', hσ]

/-- Reversing a relabelling whose vertex map has an inverse `ψ` (on the ends, and a right
inverse everywhere). -/
def relabelSymmOfLeftInverse (R : Relabel G₁ G₂) (ψ : V₂ → V₁)
    (hψ : ∀ e i, ψ (R.vert (G₁.endAt e i)) = G₁.endAt e i) (hv : ∀ y, R.vert (ψ y) = y) :
    Relabel G₂ G₁ where
  edge := R.edge.symm
  vert := ψ
  flip e' := R.flip (R.edge.symm e')
  endAt_edge e' i := by
    have := R.endAt_edge (R.edge.symm e') (if R.flip (R.edge.symm e') then Fin.rev i else i)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, hψ]
    congr 1
    split_ifs <;> simp
  inj e i e' i' h := by rw [← hv (G₂.endAt e i), ← hv (G₂.endAt e' i'), h]

/-- Deleting corresponding edges. -/
def relabelDelete (R : Relabel G₁ G₂) (g : E₁) :
    Relabel (FlowPolynomial.deleteEdge G₁ g) (FlowPolynomial.deleteEdge G₂ (R.edge g)) where
  edge := R.edge.subtypeEquiv fun _ ↦ R.edge.injective.ne_iff.symm
  vert := R.vert
  flip y := R.flip y.1
  endAt_edge y i := R.endAt_edge y.1 i
  inj y i y' i' h := R.inj y.1 i y'.1 i' h

end Helpers

section Drop

variable {V E D W : Type*} [Fintype V] [Fintype E] [Fintype W] [DecidableEq V] [DecidableEq E]
  [DecidableEq W]

/-- The local edges other than the first one. -/
def dropFirstEquiv (A : Type*) : A ⊕ Fin 4 ≃ {g : A ⊕ Fin 5 // g ≠ Sum.inr 0} where
  toFun g := match g with
    | Sum.inl a => ⟨Sum.inl a, Sum.inl_ne_inr⟩
    | Sum.inr k => ⟨Sum.inr k.succ, fun h ↦ Fin.succ_ne_zero k (Sum.inr_injective h)⟩
  invFun g := match g with
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr k, h⟩ => Sum.inr (k.pred fun h' ↦ h (by rw [h']))
  left_inv g := by rcases g with a | k <;> simp
  right_inv g := by
    rcases g with ⟨a | k, h⟩
    · rfl
    · simp

/-- Deleting the first local edge. -/
def glueDropFirst (K : LoopMultigraph V E) (p : D → V) (r : Fin 5 → Fin 2 → D ⊕ W) :
    Relabel (glue K p (fun k : Fin 4 ↦ r k.succ)) (FlowPolynomial.deleteEdge (glue K p r) (Sum.inr 0)) :=
  Relabel.ofEdgeEquiv (dropFirstEquiv E) fun g i ↦ by rcases g with a | k <;> rfl

end Drop

/-- The flipped H-cap: `e = u v`, `t₁ = v p₀`, `t₂ = u p₁`, `t₃ = u p₂`, `t₄ = v p₃`. -/
def rHf : Fin 5 → Fin 2 → Fin 4 ⊕ Fin 2 :=
  ![![Sum.inr 0, Sum.inr 1], ![Sum.inr 1, Sum.inl 0], ![Sum.inr 0, Sum.inl 1],
    ![Sum.inr 0, Sum.inl 2], ![Sum.inr 1, Sum.inl 3]]

theorem rH_succ : (fun k : Fin 4 ↦ rH k.succ) = r12 := by
  funext k i; fin_cases k <;> fin_cases i <;> rfl

theorem rHf_succ : (fun k : Fin 4 ↦ rHf k.succ) = r23 := by
  funext k i; fin_cases k <;> fin_cases i <;> rfl

/-! ### Cutting `G` along the five local edges -/

section Bridge

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {ρ : RotationSystem G} {x : HalfEdge E}

set_option hygiene false in
local notation "D" => tenDarts ρ x

/-- The darts `x, h₁, h₂, h₃, h₄` among the ten darts. -/
def nearIdx : Fin 5 → Fin 10 := ![0, 1, 2, 4, 5]

/-- Their other ends `x̄, ĥ₁, ĥ₂, ĥ₃, ĥ₄`. -/
def farIdx : Fin 5 → Fin 10 := ![3, 6, 7, 8, 9]

variable (ρ x) in
/-- The five local edges. -/
def localEdges : Fin 5 → E := fun k ↦ (tenDarts ρ x (nearIdx k)).1

theorem flip_near (k : Fin 5) : endFlip E (D (nearIdx k)) = D (farIdx k) := by
  fin_cases k <;> rfl

/-- The edge index of each of the ten darts. -/
def edgeIdx : Fin 10 → Fin 5 := ![0, 1, 2, 0, 3, 4, 1, 2, 3, 4]

theorem fst_td (i : Fin 10) : (D i).1 = localEdges ρ x (edgeIdx i) := by
  fin_cases i <;> rfl

theorem localEdges_injective (hF : FlipHyp ρ x) : Injective (localEdges ρ x) := by
  intro k k' h
  rcases halfEdge_eq_or_eq_flip (h := D (nearIdx k')) (h' := D (nearIdx k)) h with h' | h'
  · have := hF.inj h'
    fin_cases k <;> fin_cases k' <;> first | rfl | simp [nearIdx] at this
  · rw [flip_near] at h'
    have := hF.inj h'
    fin_cases k <;> fin_cases k' <;> simp [nearIdx, farIdx] at this

variable (ρ x) in
/-- The edges of `K`. -/
abbrev KEdge := {f : E // ∀ k, localEdges ρ x k ≠ f}

variable (ρ x) in
/-- The four-terminal graph `K`: `G` without the five local edges. -/
def cutK : LoopMultigraph V (KEdge ρ x) := ⟨fun f j ↦ G.endAt f.1 j⟩

variable (ρ x) in
/-- The terminals: the far ends of `h₁, h₂, h₃, h₄`. -/
def cutP : Fin 4 → V := fun i ↦ G.vertex (D (farIdx i.succ))

theorem not_td_of_K (a : KEdge ρ x) (j : Fin 2) (i : Fin 10) : (a.1, j) ≠ D i := by
  intro h
  apply a.2 (edgeIdx i)
  rw [← fst_td, ← h]

theorem K_end_ne_u (hF : FlipHyp ρ x) (a : KEdge ρ x) (j : Fin 2) :
    G.endAt a.1 j ≠ G.vertex (D 0) := by
  intro h
  rcases hF.at_u (a.1, j) h with h' | h' | h' <;> exact not_td_of_K a j _ h'

theorem K_end_ne_v (hF : FlipHyp ρ x) (a : KEdge ρ x) (j : Fin 2) :
    G.endAt a.1 j ≠ G.vertex (D 3) := by
  intro h
  rcases hF.at_v (a.1, j) h with h' | h' | h' <;> exact not_td_of_K a j _ h'

theorem cutP_ne_u (hF : FlipHyp ρ x) (i : Fin 4) : cutP ρ x i ≠ G.vertex (D 0) := by
  intro h
  rcases hF.at_u _ h with h' | h' | h' <;> have := hF.inj h' <;>
    fin_cases i <;> simp [farIdx] at this

theorem cutP_ne_v (hF : FlipHyp ρ x) (i : Fin 4) : cutP ρ x i ≠ G.vertex (D 3) := by
  intro h
  rcases hF.at_v _ h with h' | h' | h' <;> have := hF.inj h' <;>
    fin_cases i <;> simp [farIdx] at this

variable (ρ x) in
/-- The edge bijection `E(K) ⊕ Fin 5 ≃ E(G)`. -/
noncomputable def cutEdge (hF : FlipHyp ρ x) : KEdge ρ x ⊕ Fin 5 ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val (localEdges ρ x)) (by
    constructor
    · rintro (a | k) (b | k') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h.symm (a.2 k')
      · exact absurd h (b.2 k)
      · exact congrArg Sum.inr (localEdges_injective hF h)
    · intro f
      by_cases h : ∃ k, localEdges ρ x k = f
      · obtain ⟨k, hk⟩ := h
        exact ⟨Sum.inr k, hk⟩
      · exact ⟨Sum.inl ⟨f, fun k hk ↦ h ⟨k, hk⟩⟩, rfl⟩)

theorem cutEdge_inl (hF : FlipHyp ρ x) (a : KEdge ρ x) : cutEdge ρ x hF (Sum.inl a) = a.1 := rfl

theorem cutEdge_inr (hF : FlipHyp ρ x) (k : Fin 5) :
    cutEdge ρ x hF (Sum.inr k) = localEdges ρ x k := rfl

variable (ρ x) in
/-- The vertex map `V ⊕ Fin 2 → V`. -/
def cutVert : V ⊕ Fin 2 → V := Sum.elim id ![G.vertex (D 0), G.vertex (D 3)]

variable (ρ x) in
/-- Its inverse. -/
def cutPsi : V → V ⊕ Fin 2 := fun y ↦
  if y = G.vertex (D 0) then Sum.inr 0 else if y = G.vertex (D 3) then Sum.inr 1 else Sum.inl y

variable (ρ x) in
/-- The orientation changes. -/
def cutFlip : KEdge ρ x ⊕ Fin 5 → Bool :=
  Sum.elim (fun _ ↦ false) (fun k ↦ decide ((D (nearIdx k)).2 = 1))

theorem cutVert_psi (y : V) : cutVert ρ x (cutPsi ρ x y) = y := by
  unfold cutPsi
  split_ifs with h1 h2
  · exact h1.symm
  · exact h2.symm
  · rfl

theorem cutPsi_vert (hF : FlipHyp ρ x) {F' : Type*} [Fintype F'] (r : F' → Fin 2 → Fin 4 ⊕ Fin 2)
    (g : KEdge ρ x ⊕ F') (i : Fin 2) :
    cutPsi ρ x (cutVert ρ x ((glue (cutK ρ x) (cutP ρ x) r).endAt g i)) =
      (glue (cutK ρ x) (cutP ρ x) r).endAt g i := by
  have huv := hF.u_ne_v
  rcases g with a | f
  · change cutPsi ρ x (G.endAt a.1 i) = Sum.inl (G.endAt a.1 i)
    unfold cutPsi
    rw [ite_eq_right (K_end_ne_u hF a i), ite_eq_right (K_end_ne_v hF a i)]
  · change cutPsi ρ x (cutVert ρ x (place (cutP ρ x) (r f i))) = place (cutP ρ x) (r f i)
    rcases r f i with d | w
    · change cutPsi ρ x (cutP ρ x d) = Sum.inl (cutP ρ x d)
      unfold cutPsi
      rw [ite_eq_right (cutP_ne_u hF d), ite_eq_right (cutP_ne_v hF d)]
    · fin_cases w
      · change cutPsi ρ x (G.vertex (D 0)) = Sum.inr 0
        unfold cutPsi; rw [ite_eq_left rfl]
      · change cutPsi ρ x (G.vertex (D 3)) = Sum.inr 1
        unfold cutPsi; rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl]

/-- An edge whose end `j` has value `c 0` and other end value `c 1`. -/
theorem endAt_of_near_far {V' E' : Type*} [Fintype V'] [Fintype E'] (H : LoopMultigraph V' E')
    (f : E') (j : Fin 2) (c : Fin 2 → V') (h0 : H.endAt f j = c 0) (h1 : H.endAt f (Fin.rev j) = c 1)
    (i : Fin 2) : H.endAt f i = c (if decide (j = 1) = true then Fin.rev i else i) := by
  fin_cases j <;> fin_cases i <;> simp_all

theorem cut_near_end (k : Fin 5) :
    G.endAt (localEdges ρ x k) (D (nearIdx k)).2 = G.vertex (D (nearIdx k)) := rfl

theorem cut_far_end (k : Fin 5) :
    G.endAt (localEdges ρ x k) (Fin.rev (D (nearIdx k)).2) = G.vertex (D (farIdx k)) := by
  rw [← flip_near]; rfl

variable (ρ x) in
/-- `G` is `K` with the H-cap. -/
noncomputable def cutRelabel (hF : FlipHyp ρ x) : Relabel (glue (cutK ρ x) (cutP ρ x) rH) G :=
  relabelOfLeftInverseFlip (cutEdge ρ x hF) (cutVert ρ x) (cutPsi ρ x) (cutFlip ρ x)
    (cutPsi_vert hF rH) (fun g i ↦ by
      rcases g with a | k
      · rfl
      · rw [cutEdge_inr]
        refine endAt_of_near_far G _ _
          (fun j ↦ cutVert ρ x ((glue (cutK ρ x) (cutP ρ x) rH).endAt (Sum.inr k) j)) ?_ ?_ i
        · rw [cut_near_end]
          fin_cases k
          · rfl
          · exact vertex_td1 ρ x
          · exact vertex_td2 ρ x
          · exact vertex_td4 ρ x
          · exact vertex_td5 ρ x
        · rw [cut_far_end]
          fin_cases k <;> rfl)

variable (ρ x) in
/-- The flipped graph `G'` is `K` with the flipped H-cap. -/
noncomputable def cutRelabelFlip (hF : FlipHyp ρ x) :
    Relabel (glue (cutK ρ x) (cutP ρ x) rHf) (flipGraph ρ x) :=
  relabelOfLeftInverseFlip (cutEdge ρ x hF) (cutVert ρ x) (cutPsi ρ x) (cutFlip ρ x)
    (cutPsi_vert hF rHf) (fun g i ↦ by
      rcases g with a | k
      · change (flipGraph ρ x).vertex (a.1, i) = G.endAt a.1 i
        rw [flipGraph_vertex, ite_eq_right (not_td_of_K a i 1), ite_eq_right (not_td_of_K a i 4)]
        rfl
      · rw [cutEdge_inr]
        refine endAt_of_near_far (flipGraph ρ x) _ _
          (fun j ↦ cutVert ρ x ((glue (cutK ρ x) (cutP ρ x) rHf).endAt (Sum.inr k) j)) ?_ ?_ i
        · change (flipGraph ρ x).vertex (D (nearIdx k)) = _
          fin_cases k
          · exact flipGraph_vertex_td0 hF
          · exact flipGraph_vertex_td1 hF
          · exact flipGraph_vertex_td2 hF
          · exact flipGraph_vertex_td4 hF
          · exact flipGraph_vertex_td5 hF
        · change (flipGraph ρ x).vertex (endFlip E (D (nearIdx k))) = _
          rw [flip_near]
          fin_cases k
          · exact flipGraph_vertex_td3 hF
          · change (flipGraph ρ x).vertex (D 6) = G.vertex (D 6)
            simp [flipGraph_vertex, hF.inj.eq_iff]
          · change (flipGraph ρ x).vertex (D 7) = G.vertex (D 7)
            simp [flipGraph_vertex, hF.inj.eq_iff]
          · change (flipGraph ρ x).vertex (D 8) = G.vertex (D 8)
            simp [flipGraph_vertex, hF.inj.eq_iff]
          · change (flipGraph ρ x).vertex (D 9) = G.vertex (D 9)
            simp [flipGraph_vertex, hF.inj.eq_iff])

theorem flowPoly_cut (hF : FlipHyp ρ x) :
    flowPoly (glue (cutK ρ x) (cutP ρ x) rH) = flowPoly G :=
  flowPoly_eq_of_relabel (cutRelabel ρ x hF)

theorem flowPoly_cut_delete (hF : FlipHyp ρ x) :
    flowPoly (glue (cutK ρ x) (cutP ρ x) r12) = flowPoly (FlowPolynomial.deleteEdge G x.1) := by
  rw [← rH_succ, flowPoly_eq_of_relabel (glueDropFirst _ _ rH)]
  exact flowPoly_eq_of_relabel (relabelDelete (cutRelabel ρ x hF) (Sum.inr 0))

theorem flowPoly_cut_flip_delete (hF : FlipHyp ρ x) :
    flowPoly (glue (cutK ρ x) (cutP ρ x) r23) =
      flowPoly (FlowPolynomial.deleteEdge (flipGraph ρ x) x.1) := by
  rw [← rHf_succ, flowPoly_eq_of_relabel (glueDropFirst _ _ rHf)]
  exact flowPoly_eq_of_relabel (relabelDelete (cutRelabelFlip ρ x hF) (Sum.inr 0))

variable (ρ x) in
/-- The inverse relabelling `G → K ∪ H-cap`. -/
noncomputable def cutRelabelInv (hF : FlipHyp ρ x) : Relabel G (glue (cutK ρ x) (cutP ρ x) rH) :=
  relabelSymmOfLeftInverse (cutRelabel ρ x hF) (cutPsi ρ x) (cutPsi_vert hF rH) cutVert_psi

theorem relabelDart_cutInv (hF : FlipHyp ρ x) (h : HalfEdge E) :
    relabelDart (cutRelabelInv ρ x hF) h = ((cutEdge ρ x hF).symm h.1,
      if cutFlip ρ x ((cutEdge ρ x hF).symm h.1) then Fin.rev h.2 else h.2) := rfl

theorem cutEdge_symm_local (hF : FlipHyp ρ x) (k : Fin 5) :
    (cutEdge ρ x hF).symm (localEdges ρ x k) = Sum.inr k :=
  (cutEdge ρ x hF).symm_apply_eq.mpr rfl

theorem relabelDart_cutInv_near (hF : FlipHyp ρ x) (k : Fin 5) :
    relabelDart (cutRelabelInv ρ x hF) (D (nearIdx k)) = (Sum.inr k, 0) := by
  rw [relabelDart_cutInv, show (D (nearIdx k)).1 = localEdges ρ x k from rfl,
    cutEdge_symm_local]
  show (Sum.inr k, if decide ((D (nearIdx k)).2 = 1) = true then Fin.rev (D (nearIdx k)).2
    else (D (nearIdx k)).2) = _
  generalize (D (nearIdx k)).2 = j
  fin_cases j <;> rfl

theorem relabelDart_cutInv_far (hF : FlipHyp ρ x) :
    relabelDart (cutRelabelInv ρ x hF) (D 3) = (Sum.inr 0, 1) := by
  rw [relabelDart_cutInv, show (D 3).1 = localEdges ρ x 0 from rfl, cutEdge_symm_local]
  show (Sum.inr 0, if decide ((D 0).2 = 1) = true then Fin.rev (Fin.rev (D 0).2)
    else Fin.rev (D 0).2) = _
  generalize (D 0).2 = j
  fin_cases j <;> rfl

/-- `ρ` makes the cut graph a planar piece. -/
theorem planarPiece_cut (hF : FlipHyp ρ x) (hρ : IsPlanarMap ρ.rot (endFlip E)) :
    PlanarPiece (cutK ρ x) (cutP ρ x) := by
  refine ⟨transportRot (cutRelabelInv ρ x hF) ρ, isPlanarMap_transportRot _ hρ, ?_⟩
  have step : ∀ a b : HalfEdge E, ρ.rot a = b →
      (transportRot (cutRelabelInv ρ x hF) ρ).rot (relabelDart (cutRelabelInv ρ x hF) a) =
        relabelDart (cutRelabelInv ρ x hF) b := by
    intro a b h; rw [transportRot_apply, h]
  have l0 : localDarts 0 = relabelDart (cutRelabelInv ρ x hF) (D 0) :=
    (relabelDart_cutInv_near hF 0).symm
  have l1 : localDarts 1 = relabelDart (cutRelabelInv ρ x hF) (D 1) :=
    (relabelDart_cutInv_near hF 1).symm
  have l2 : localDarts 2 = relabelDart (cutRelabelInv ρ x hF) (D 2) :=
    (relabelDart_cutInv_near hF 2).symm
  have l3 : localDarts 3 = relabelDart (cutRelabelInv ρ x hF) (D 3) :=
    (relabelDart_cutInv_far hF).symm
  have l4 : localDarts 4 = relabelDart (cutRelabelInv ρ x hF) (D 4) :=
    (relabelDart_cutInv_near hF 3).symm
  have l5 : localDarts 5 = relabelDart (cutRelabelInv ρ x hF) (D 5) :=
    (relabelDart_cutInv_near hF 4).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l0, l1]; exact step _ _ (rot_td0 ρ x)
  · rw [l1, l2]; exact step _ _ (rot_td1 ρ x)
  · rw [l2, l0]; exact step _ _ hF.rot_td2
  · rw [l3, l4]; exact step _ _ (rot_td3 ρ x)
  · rw [l4, l5]; exact step _ _ (rot_td4 ρ x)
  · rw [l5, l3]; exact step _ _ hF.rot_td5

/-- **Tutte's relation for an edge of a planar graph.**  With `G'` the flip at `x`,
`Q F_G - (Q - 1) F_{G' - e} + F_{G - e}` is divisible by `Q² - 3Q + 1`. -/
theorem tutte_flip (hF : FlipHyp ρ x) (hρ : IsPlanarMap ρ.rot (endFlip E)) :
    (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣
      X * flowPoly G - (X - 1) * flowPoly (FlowPolynomial.deleteEdge (flipGraph ρ x) x.1) +
        flowPoly (FlowPolynomial.deleteEdge G x.1) := by
  have := tutte_relation (planarPiece_cut hF hρ)
  rwa [flowPoly_cut hF, flowPoly_cut_delete hF, flowPoly_cut_flip_delete hF] at this

end Bridge

end GraphPuzzles.GoldenIdentity
