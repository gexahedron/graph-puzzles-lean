module

public import GraphPuzzles.GoldenIdentity.RotOps
public import GraphPuzzles.FlowPolynomial.SignLemma
public import GraphPuzzles.Planarity.Split

@[expose] public section

/-!
# Tutte's linear relation for planar four-terminal pieces

Let `K` be a graph with four terminals `p 0, p 1, p 2, p 3`.  Glue to it the local pieces

* `rH` (the H-cap): new vertices `u = inr 0`, `v = inr 1`, edges `e = uv`, `u—p 0`, `u—p 1`,
  `v—p 2`, `v—p 3`;
* `r12` (the smoothing `12|34`, i.e. `rH` without `e`): `u—p 0`, `u—p 1`, `v—p 2`, `v—p 3`;
* `r23` (the smoothing `23|41`, the flipped cap without its middle edge): `v—p 0`, `u—p 1`,
  `u—p 2`, `v—p 3`.

`PlanarPiece K p` says that `K` with the H-cap has a planar rotation system turning
`e → (u—p 0) → (u—p 1)` at `u` and `e → (v—p 2) → (v—p 3)` at `v`; equivalently, `K` is planar
with `p 0, p 1, p 2, p 3` in this cyclic order on one face.

**Tutte's relation** (Tutte 1970; Agol–Krushkal 2018, (2.8) and (2.9)):
`Q F(H) - (Q - 1) F(23|41) + F(12|34)` is divisible by `Q² - 3Q + 1` (`tutte_relation`).
At `Q = φ + 1` this is `F(H) = φ⁻¹ F(23|41) - φ⁻² F(12|34)`, at `Q = 2 - φ` it is
`F(H) = -φ F(23|41) - φ² F(12|34)`, and at `Q = 4` (where `Q² - 3Q + 1 = 5`) it is
`F(H) ≡ 2 F(23|41) + F(12|34) (mod 5)`.

The proof is the standard one: deletion–contraction on the edges of `K` keeps the piece planar
(`PlanarPiece.delete`, `PlanarPiece.contract`) and commutes with gluing; for an edgeless `K` the
three flow polynomials depend only on which terminals coincide, the crossing pattern
`p 0 = p 2, p 1 = p 3` is not planar (`not_planarPiece_cross`, by counting faces), and the
remaining patterns are checked with the verified flow-polynomial evaluator.
-/

namespace GraphPuzzles.GoldenIdentity

open GraphPuzzles LoopMultigraph FlowPolynomial Equiv Polynomial Function
open GraphPuzzles.Planarity hiding deleteEdge

set_option linter.unusedSectionVars false

universe uV uE

/-! ### The local pieces -/

/-- The H-cap: `e = u v`, `t₁ = u p₀`, `t₂ = u p₁`, `t₃ = v p₂`, `t₄ = v p₃`. -/
def rH : Fin 5 → Fin 2 → Fin 4 ⊕ Fin 2 :=
  ![![Sum.inr 0, Sum.inr 1], ![Sum.inr 0, Sum.inl 0], ![Sum.inr 0, Sum.inl 1],
    ![Sum.inr 1, Sum.inl 2], ![Sum.inr 1, Sum.inl 3]]

/-- The smoothing `12|34`: the H-cap without `e`. -/
def r12 : Fin 4 → Fin 2 → Fin 4 ⊕ Fin 2 :=
  ![![Sum.inr 0, Sum.inl 0], ![Sum.inr 0, Sum.inl 1], ![Sum.inr 1, Sum.inl 2],
    ![Sum.inr 1, Sum.inl 3]]

/-- The smoothing `23|41`: the flipped cap without its middle edge. -/
def r23 : Fin 4 → Fin 2 → Fin 4 ⊕ Fin 2 :=
  ![![Sum.inr 1, Sum.inl 0], ![Sum.inr 0, Sum.inl 1], ![Sum.inr 0, Sum.inl 2],
    ![Sum.inr 1, Sum.inl 3]]

/-- The local edge of each of the six darts at `u` and `v`. -/
def localEdge : Fin 6 → Fin 5 := ![0, 1, 2, 0, 3, 4]

/-- The end of each of the six darts at `u` and `v`. -/
def localEnd : Fin 6 → Fin 2 := ![0, 0, 0, 1, 0, 0]

/-- The six darts at `u` and `v`: `e, t₁, t₂` at `u` and `e, t₃, t₄` at `v`. -/
def localDarts {E : Type*} : Fin 6 → HalfEdge (E ⊕ Fin 5) :=
  fun i ↦ (Sum.inr (localEdge i), localEnd i)

/-- A permutation turning `ℓ 0 → ℓ 1 → ℓ 2 → ℓ 0` and `ℓ 3 → ℓ 4 → ℓ 5 → ℓ 3`. -/
def RotSix {D : Type*} (σ : Perm D) (ℓ : Fin 6 → D) : Prop :=
  σ (ℓ 0) = ℓ 1 ∧ σ (ℓ 1) = ℓ 2 ∧ σ (ℓ 2) = ℓ 0 ∧ σ (ℓ 3) = ℓ 4 ∧ σ (ℓ 4) = ℓ 5 ∧ σ (ℓ 5) = ℓ 3

theorem RotSix.map {D D' : Type*} {σ : Perm D} {σ' : Perm D'} {ℓ : Fin 6 → D} (g : D → D')
    (hg : ∀ i, σ' (g (ℓ i)) = g (σ (ℓ i))) (h : RotSix σ ℓ) : RotSix σ' (g ∘ ℓ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [comp_apply]; rw [hg, h0]
  · simp only [comp_apply]; rw [hg, h1]
  · simp only [comp_apply]; rw [hg, h2]
  · simp only [comp_apply]; rw [hg, h3]
  · simp only [comp_apply]; rw [hg, h4]
  · simp only [comp_apply]; rw [hg, h5]

theorem RotSix.of_injective {D D' : Type*} {σ : Perm D} {σ' : Perm D'} {ℓ : Fin 6 → D'}
    (g : D' → D) (hg : Injective g) (hc : ∀ i, g (σ' (ℓ i)) = σ (g (ℓ i)))
    (h : RotSix σ (g ∘ ℓ)) : RotSix σ' ℓ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨hg ?_, hg ?_, hg ?_, hg ?_, hg ?_, hg ?_⟩
  · rw [hc]; exact h0
  · rw [hc]; exact h1
  · rw [hc]; exact h2
  · rw [hc]; exact h3
  · rw [hc]; exact h4
  · rw [hc]; exact h5

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A planar four-terminal piece: `K` with the H-cap has a planar rotation system turning
`e → t₁ → t₂` at `u` and `e → t₃ → t₄` at `v`. -/
def PlanarPiece (K : LoopMultigraph V E) (p : Fin 4 → V) : Prop :=
  ∃ ρ : RotationSystem (glue K p rH), IsPlanarMap ρ.rot (endFlip _) ∧ RotSix ρ.rot localDarts

theorem localDarts_vertex (K : LoopMultigraph V E) (p : Fin 4 → V) (i : Fin 6) :
    ∃ w, (glue K p rH).vertex (localDarts i) = Sum.inr w := by
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩

/-! ### Deletion and contraction keep the piece planar -/

/-- The local darts after removing an edge of `K`. -/
def localDartsOff (f : E) : Fin 6 → HalfEdge {x : E ⊕ Fin 5 // x ≠ Sum.inl f} :=
  fun i ↦ (⟨Sum.inr (localEdge i), Sum.inr_ne_inl⟩, localEnd i)

theorem PlanarPiece.delete {K : LoopMultigraph V E} {p : Fin 4 → V} (h : PlanarPiece K p)
    (f : E) : PlanarPiece (deleteEdge K f) p := by
  obtain ⟨ρ, hρ, h6⟩ := h
  let R := Relabel.symmOfEquiv (glueDeleteRelabel K p rH f) (Equiv.refl _) fun _ ↦ rfl
  refine ⟨transportRot R (deleteRot ρ (Sum.inl f)),
    isPlanarMap_transportRot R (isPlanarMap_deleteRot hρ _), ?_⟩
  have h6' : RotSix (deleteRot ρ (Sum.inl f)).rot (localDartsOff f) := by
    refine RotSix.of_injective (liftDart (Sum.inl f)) (liftDart_injective _) (fun i ↦ ?_) h6
    refine deleteRot_apply ρ _ _ ?_
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h6
    fin_cases i
    · change (ρ.rot (localDarts 0)).1 ≠ _; rw [h0]; exact Sum.inr_ne_inl
    · change (ρ.rot (localDarts 1)).1 ≠ _; rw [h1]; exact Sum.inr_ne_inl
    · change (ρ.rot (localDarts 2)).1 ≠ _; rw [h2]; exact Sum.inr_ne_inl
    · change (ρ.rot (localDarts 3)).1 ≠ _; rw [h3]; exact Sum.inr_ne_inl
    · change (ρ.rot (localDarts 4)).1 ≠ _; rw [h4]; exact Sum.inr_ne_inl
    · change (ρ.rot (localDarts 5)).1 ≠ _; rw [h5]; exact Sum.inr_ne_inl
  exact RotSix.map (relabelDart R) (fun i ↦ transportRot_apply R _ _) h6'

theorem PlanarPiece.contract {K : LoopMultigraph V E} {p : Fin 4 → V} (h : PlanarPiece K p)
    (f : E) (hf : K.endAt f 0 ≠ K.endAt f 1) :
    PlanarPiece (contractEdge K f) (fun d ↦ contractVertex K f (p d)) := by
  obtain ⟨ρ, hρ, h6⟩ := h
  have hf' : (glue K p rH).endAt (Sum.inl f) 0 ≠ (glue K p rH).endAt (Sum.inl f) 1 := by
    simpa using hf
  let R := Relabel.symmOfEquiv (glueContractRelabel K p rH f) (Equiv.refl _) fun _ ↦ rfl
  refine ⟨transportRot R (contractRot ρ (Sum.inl f) hf'),
    isPlanarMap_transportRot R (isPlanarMap_contractRot hρ _ hf'), ?_⟩
  have h6' : RotSix (contractRot ρ (Sum.inl f) hf').rot (localDartsOff f) := by
    refine RotSix.of_injective (liftDart (Sum.inl f)) (liftDart_injective _) (fun i ↦ ?_) h6
    obtain ⟨w, hw⟩ := localDarts_vertex K p i
    exact contractRot_apply ρ _ hf' _
      (by change (glue K p rH).vertex (localDarts i) ≠ _; rw [hw]; simp)
      (by change (glue K p rH).vertex (localDarts i) ≠ _; rw [hw]; simp)
  exact RotSix.map (relabelDart R) (fun i ↦ transportRot_apply R _ _) h6'

/-! ### The combination and its recursion -/

/-- Tutte's combination `Q F(H) - (Q - 1) F(23|41) + F(12|34)`. -/
noncomputable def tutteComb (K : LoopMultigraph V E) (p : Fin 4 → V) : ℤ[X] :=
  X * flowPoly (glue K p rH) - (X - 1) * flowPoly (glue K p r23) + flowPoly (glue K p r12)

theorem tutteComb_loop (K : LoopMultigraph V E) (p : Fin 4 → V) (f : E)
    (hf : K.endAt f 0 = K.endAt f 1) :
    tutteComb K p = (X - 1) * tutteComb (deleteEdge K f) p := by
  unfold tutteComb
  rw [flowPoly_glue_loop K p rH f hf, flowPoly_glue_loop K p r23 f hf,
    flowPoly_glue_loop K p r12 f hf]
  ring

theorem tutteComb_dc (K : LoopMultigraph V E) (p : Fin 4 → V) (f : E)
    (hf : K.endAt f 0 ≠ K.endAt f 1) :
    tutteComb K p = tutteComb (contractEdge K f) (fun d ↦ contractVertex K f (p d)) -
      tutteComb (deleteEdge K f) p := by
  unfold tutteComb
  rw [flowPoly_glue_delete_contract K p rH f hf, flowPoly_glue_delete_contract K p r23 f hf,
    flowPoly_glue_delete_contract K p r12 f hf]
  ring

/-! ### The base case: `K` without edges -/

section Base

variable [IsEmpty E] (K : LoopMultigraph V E)

/-- A terminal on a single edge-end makes all three graphs bridged. -/
theorem tutteComb_eq_zero_of_isolated_terminal (p : Fin 4 → V) (i : Fin 4)
    (hi : ∀ j, j ≠ i → p j ≠ p i) : tutteComb K p = 0 := by
  have hb1 : ¬ (glue K p rH).IsBridgeless := by
    refine not_bridgeless_of_unique_end _ (Sum.inl (p i)) (Sum.inr (![1, 2, 3, 4] i)) 1
      ?_ ?_ ?_
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [rH, place]
    · intro f k hf
      rcases f with y | j
      · exact isEmptyElim y
      · fin_cases j <;> fin_cases k <;> fin_cases i <;>
          simp [rH, place] at hf ⊢ <;> exact absurd hf (hi _ (by decide))
  have hb2 : ¬ (glue K p r12).IsBridgeless := by
    refine not_bridgeless_of_unique_end _ (Sum.inl (p i)) (Sum.inr (![0, 1, 2, 3] i)) 1
      ?_ ?_ ?_
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [r12, place]
    · intro f k hf
      rcases f with y | j
      · exact isEmptyElim y
      · fin_cases j <;> fin_cases k <;> fin_cases i <;>
          simp [r12, place] at hf ⊢ <;> exact absurd hf (hi _ (by decide))
  have hb3 : ¬ (glue K p r23).IsBridgeless := by
    refine not_bridgeless_of_unique_end _ (Sum.inl (p i)) (Sum.inr (![0, 1, 2, 3] i)) 1
      ?_ ?_ ?_
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [r23, place]
    · intro f k hf
      rcases f with y | j
      · exact isEmptyElim y
      · fin_cases j <;> fin_cases k <;> fin_cases i <;>
          simp [r23, place] at hf ⊢ <;> exact absurd hf (hi _ (by decide))
  unfold tutteComb
  rw [flowPoly_eq_zero_of_not_bridgeless hb1, flowPoly_eq_zero_of_not_bridgeless hb2,
    flowPoly_eq_zero_of_not_bridgeless hb3]
  ring

/-! #### Small flow polynomials -/

/-- `H` with all terminals equal. -/
def lHFull : List (ℕ × ℕ) := [(1, 2), (1, 0), (1, 0), (2, 0), (2, 0)]
/-- `12|34` with all terminals equal. -/
def l12Full : List (ℕ × ℕ) := [(1, 0), (1, 0), (2, 0), (2, 0)]
/-- `23|41` with all terminals equal. -/
def l23Full : List (ℕ × ℕ) := [(2, 0), (1, 0), (1, 0), (2, 0)]
/-- `H` for `p₀ = p₁`, `p₂ = p₃`. -/
def lHAdj : List (ℕ × ℕ) := [(2, 3), (2, 0), (2, 0), (3, 1), (3, 1)]
/-- `12|34` for `p₀ = p₁`, `p₂ = p₃`. -/
def l12Adj : List (ℕ × ℕ) := [(2, 0), (2, 0), (3, 1), (3, 1)]
/-- `23|41` for `p₀ = p₁`, `p₂ = p₃`. -/
def l23Adj : List (ℕ × ℕ) := [(3, 0), (2, 0), (2, 1), (3, 1)]
/-- `H` for `p₀ = p₃`, `p₁ = p₂`. -/
def lHOpp : List (ℕ × ℕ) := [(2, 3), (2, 0), (2, 1), (3, 1), (3, 0)]
/-- `12|34` for `p₀ = p₃`, `p₁ = p₂`. -/
def l12Opp : List (ℕ × ℕ) := [(2, 0), (2, 1), (3, 1), (3, 0)]
/-- `23|41` for `p₀ = p₃`, `p₁ = p₂`. -/
def l23Opp : List (ℕ × ℕ) := [(3, 0), (2, 1), (2, 1), (3, 0)]

theorem flowPoly_lHFull :
    flowPoly (listGraph 3 lHFull (by decide)) = (X - 1) * (X - 2) * (X - 2) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 2) * (x - 2)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_l12Full : flowPoly (listGraph 3 l12Full (by decide)) = (X - 1) * (X - 1) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 1)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_l23Full : flowPoly (listGraph 3 l23Full (by decide)) = (X - 1) * (X - 1) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 1)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_lHAdj : flowPoly (listGraph 4 lHAdj (by decide)) = 0 :=
  flowPoly_listGraph_eq _ _ _ (fun _ ↦ 0) (fun x ↦ by simp) (by simp) (by decide +kernel)
theorem flowPoly_l12Adj : flowPoly (listGraph 4 l12Adj (by decide)) = (X - 1) * (X - 1) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 1)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_l23Adj : flowPoly (listGraph 4 l23Adj (by decide)) = X - 1 :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ x - 1) (fun x ↦ by simp) (by compute_degree!)
    (by decide +kernel)
theorem flowPoly_lHOpp : flowPoly (listGraph 4 lHOpp (by decide)) = (X - 1) * (X - 2) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 2)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_l12Opp : flowPoly (listGraph 4 l12Opp (by decide)) = X - 1 :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ x - 1) (fun x ↦ by simp) (by compute_degree!)
    (by decide +kernel)
theorem flowPoly_l23Opp : flowPoly (listGraph 4 l23Opp (by decide)) = (X - 1) * (X - 1) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 1)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)

/-! #### The three planar patterns without isolated terminals -/

/-- All four terminals coincide. -/
theorem tutte_full (x : V) : (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣ tutteComb K ![x, x, x, x] := by
  let σ1 : V ⊕ Fin 2 → Fin 3 := Sum.elim (fun _ ↦ 0) (fun j ↦ if j = 0 then 1 else 2)
  let ψ : Fin 3 → V ⊕ Fin 2 := ![Sum.inl x, Sum.inr 0, Sum.inr 1]
  have R1 : Relabel (glue K ![x, x, x, x] rH) (listGraph 3 lHFull (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lHFull rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, rH, place])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, rH, place, lHFull] <;> rfl)
  have R2 : Relabel (glue K ![x, x, x, x] r12) (listGraph 3 l12Full (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ l12Full rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, r12, place])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, r12, place, l12Full] <;> rfl)
  have R3 : Relabel (glue K ![x, x, x, x] r23) (listGraph 3 l23Full (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ l23Full rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, r23, place])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, r23, place, l23Full] <;> rfl)
  unfold tutteComb
  rw [flowPoly_eq_of_relabel R1, flowPoly_eq_of_relabel R2, flowPoly_eq_of_relabel R3,
    flowPoly_lHFull, flowPoly_l12Full, flowPoly_l23Full]
  exact ⟨(X - 1) * (X - 2), by ring⟩

/-- The pattern `p₀ = p₁`, `p₂ = p₃`. -/
theorem tutte_adj (x y : V) (hxy : y ≠ x) :
    (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣ tutteComb K ![x, x, y, y] := by
  let σ1 : V ⊕ Fin 2 → Fin 4 := Sum.elim (fun v ↦ if v = x then 0 else 1)
    (fun j ↦ if j = 0 then 2 else 3)
  let ψ : Fin 4 → V ⊕ Fin 2 := ![Sum.inl x, Sum.inl y, Sum.inr 0, Sum.inr 1]
  have R1 : Relabel (glue K ![x, x, y, y] rH) (listGraph 4 lHAdj (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lHAdj rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, rH, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, rH, place, hxy, lHAdj] <;> rfl)
  have R2 : Relabel (glue K ![x, x, y, y] r12) (listGraph 4 l12Adj (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ l12Adj rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, r12, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, r12, place, hxy, l12Adj] <;> rfl)
  have R3 : Relabel (glue K ![x, x, y, y] r23) (listGraph 4 l23Adj (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ l23Adj rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, r23, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, r23, place, hxy, l23Adj] <;> rfl)
  unfold tutteComb
  rw [flowPoly_eq_of_relabel R1, flowPoly_eq_of_relabel R2, flowPoly_eq_of_relabel R3,
    flowPoly_lHAdj, flowPoly_l12Adj, flowPoly_l23Adj]
  exact ⟨0, by ring⟩

/-- The pattern `p₀ = p₃`, `p₁ = p₂`. -/
theorem tutte_opp (x y : V) (hxy : y ≠ x) :
    (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣ tutteComb K ![x, y, y, x] := by
  let σ1 : V ⊕ Fin 2 → Fin 4 := Sum.elim (fun v ↦ if v = x then 0 else 1)
    (fun j ↦ if j = 0 then 2 else 3)
  let ψ : Fin 4 → V ⊕ Fin 2 := ![Sum.inl x, Sum.inl y, Sum.inr 0, Sum.inr 1]
  have R1 : Relabel (glue K ![x, y, y, x] rH) (listGraph 4 lHOpp (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lHOpp rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, rH, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, rH, place, hxy, lHOpp] <;> rfl)
  have R2 : Relabel (glue K ![x, y, y, x] r12) (listGraph 4 l12Opp (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ l12Opp rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, r12, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, r12, place, hxy, l12Opp] <;> rfl)
  have R3 : Relabel (glue K ![x, y, y, x] r23) (listGraph 4 l23Opp (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ l23Opp rfl (Equiv.refl _)) σ1 ψ
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, ψ, r23, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, r23, place, hxy, l23Opp] <;> rfl)
  unfold tutteComb
  rw [flowPoly_eq_of_relabel R1, flowPoly_eq_of_relabel R2, flowPoly_eq_of_relabel R3,
    flowPoly_lHOpp, flowPoly_l12Opp, flowPoly_l23Opp]
  exact ⟨0, by ring⟩

/-! #### The crossing pattern is not planar -/

/-- A rotation system has at most as many cycles as there are vertices carrying darts. -/
theorem numCycles_rot_le {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    {H : LoopMultigraph V' E'} (ρ : RotationSystem H) (T : Finset V')
    (hT : ∀ h, H.vertex h ∈ T) : numCycles ρ.rot ≤ T.card := by
  unfold numCycles
  have : Nat.card (Quotient (Perm.SameCycle.setoid ρ.rot)) ≤ Nat.card T := by
    refine Nat.card_le_card_of_injective
      (Quotient.lift (fun h ↦ (⟨H.vertex h, hT h⟩ : T))
        (fun a b hab ↦ Subtype.ext (ρ.vertex_eq_of_sameCycle hab))) ?_
    intro a b hab
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    exact Quotient.sound (ρ.sameCycle _ _ (congrArg Subtype.val hab))
  simpa using this

theorem not_planarPiece_cross (x y : V) (hxy : y ≠ x) : ¬ PlanarPiece K ![x, y, x, y] := by
  rintro ⟨ρ, hρ, h01, h12, h20, h34, h45, h53⟩
  have h01' : ρ.rot (Sum.inr 0, 0) = (Sum.inr 1, 0) := h01
  have h12' : ρ.rot (Sum.inr 1, 0) = (Sum.inr 2, 0) := h12
  have h20' : ρ.rot (Sum.inr 2, 0) = (Sum.inr 0, 0) := h20
  have h34' : ρ.rot (Sum.inr 0, 1) = (Sum.inr 3, 0) := h34
  have h45' : ρ.rot (Sum.inr 3, 0) = (Sum.inr 4, 0) := h45
  have h53' : ρ.rot (Sum.inr 4, 0) = (Sum.inr 0, 1) := h53
  have two : ∀ a b : HalfEdge (E ⊕ Fin 5), a ≠ b → (glue K ![x, y, x, y] rH).vertex a = (glue K ![x, y, x, y] rH).vertex b →
      (∀ d, (glue K ![x, y, x, y] rH).vertex d = (glue K ![x, y, x, y] rH).vertex a → d = a ∨ d = b) → ρ.rot a = b := by
    intro a b hab hv hall
    rcases hall (ρ.rot a) (ρ.vertex_rot a) with h | h
    · exact absurd (sameCycle_of_fixed h (ρ.sameCycle b a hv.symm)) (Ne.symm hab)
    · exact h
  have atx : ∀ d : HalfEdge (E ⊕ Fin 5), (glue K ![x, y, x, y] rH).vertex d = Sum.inl x →
      d = (Sum.inr 1, 1) ∨ d = (Sum.inr 3, 1) := by
    rintro ⟨e | k, j⟩ hd
    · exact isEmptyElim e
    · fin_cases k <;> fin_cases j <;>
        simp [LoopMultigraph.vertex, rH, place, hxy] at hd ⊢
  have aty : ∀ d : HalfEdge (E ⊕ Fin 5), (glue K ![x, y, x, y] rH).vertex d = Sum.inl y →
      d = (Sum.inr 2, 1) ∨ d = (Sum.inr 4, 1) := by
    rintro ⟨e | k, j⟩ hd
    · exact isEmptyElim e
    · fin_cases k <;> fin_cases j <;>
        simp [LoopMultigraph.vertex, rH, place, Ne.symm hxy] at hd ⊢
  have vx1 : (glue K ![x, y, x, y] rH).vertex (Sum.inr 1, 1) = Sum.inl x := rfl
  have vx3 : (glue K ![x, y, x, y] rH).vertex (Sum.inr 3, 1) = Sum.inl x := rfl
  have vy2 : (glue K ![x, y, x, y] rH).vertex (Sum.inr 2, 1) = Sum.inl y := rfl
  have vy4 : (glue K ![x, y, x, y] rH).vertex (Sum.inr 4, 1) = Sum.inl y := rfl
  have s11 : ρ.rot (Sum.inr 1, 1) = (Sum.inr 3, 1) :=
    two _ _ (by simp) (vx1.trans vx3.symm) fun d hd ↦ atx d (hd.trans vx1)
  have s31 : ρ.rot (Sum.inr 3, 1) = (Sum.inr 1, 1) :=
    two _ _ (by simp) (vx3.trans vx1.symm) fun d hd ↦ (atx d (hd.trans vx3)).symm
  have s21 : ρ.rot (Sum.inr 2, 1) = (Sum.inr 4, 1) :=
    two _ _ (by simp) (vy2.trans vy4.symm) fun d hd ↦ aty d (hd.trans vy2)
  have s41 : ρ.rot (Sum.inr 4, 1) = (Sum.inr 2, 1) :=
    two _ _ (by simp) (vy4.trans vy2.symm) fun d hd ↦ (aty d (hd.trans vy4)).symm
  set φ := ρ.rot * endFlip (E ⊕ Fin 5) with hφ
  have st : ∀ a b, ρ.rot (endFlip _ a) = b → φ.SameCycle a b := fun a b h ↦
    ⟨1, by rw [zpow_one]; exact h⟩
  have c1 := st (Sum.inr 0, 0) _ h34'
  have c2 := c1.trans (st _ _ s31)
  have c3 := c2.trans (st _ _ h12')
  have c4 := c3.trans (st _ _ s21)
  have c5 := c4.trans (st _ _ h53')
  have c6 := c5.trans (st _ _ h01')
  have c7 := c6.trans (st _ _ s11)
  have c8 := c7.trans (st _ _ h45')
  have c9 := c8.trans (st _ _ s41)
  have hφ1 : numCycles φ = 1 := by
    refine numCycles_of_forall_sameCycle φ (Sum.inr 0, 0) fun d ↦ ?_
    rcases d with ⟨e | k, j⟩
    · exact isEmptyElim e
    · fin_cases k <;> fin_cases j
      · exact Perm.SameCycle.refl _ _
      · exact c5
      · exact c6
      · exact c2
      · exact c3
      · exact c9
      · exact c1
      · exact c7
      · exact c8
      · exact c4
  have hσ4 : numCycles ρ.rot ≤ 4 := by
    have := numCycles_rot_le ρ {Sum.inl x, Sum.inl y, Sum.inr 0, Sum.inr 1} fun d ↦ by
      rcases d with ⟨e | k, j⟩
      · exact isEmptyElim e
      · fin_cases k <;> fin_cases j <;> simp [LoopMultigraph.vertex, rH, place]
    exact this.trans (Finset.card_le_four)
  have hα : numCycles (endFlip (E ⊕ Fin 5)) = 5 := by
    rw [numCycles_endFlip, Fintype.card_sum, Fintype.card_eq_zero, Fintype.card_fin]
  have hO : 1 ≤ numOrbits ρ.rot (endFlip (E ⊕ Fin 5)) := by
    unfold numOrbits
    have : Nonempty (Quotient (orbitSetoid ρ.rot (endFlip (E ⊕ Fin 5)))) :=
      ⟨Quotient.mk _ (Sum.inr 0, 0)⟩
    exact Nat.card_pos
  unfold IsPlanarMap at hρ
  rw [← hφ, hφ1, hα] at hρ
  omega

/-! #### The base case -/

theorem tutte_base (p : Fin 4 → V) (hP : PlanarPiece K p) :
    (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣ tutteComb K p := by
  by_cases h1 : p 0 = p 1 ∧ p 2 = p 3
  · by_cases h2 : p 0 = p 2
    · obtain ⟨x, rfl⟩ : ∃ x, p = ![x, x, x, x] :=
        ⟨p 0, by funext i; fin_cases i <;> simp <;> grind⟩
      exact tutte_full K x
    · obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, y ≠ x ∧ p = ![x, x, y, y] :=
        ⟨p 0, p 2, Ne.symm h2, by funext i; fin_cases i <;> simp [h1.1, h1.2]⟩
      exact tutte_adj K x y hxy
  by_cases h3 : p 0 = p 2 ∧ p 1 = p 3
  · have hne : p 1 ≠ p 0 := fun h ↦ h1 ⟨h.symm, by rw [← h3.1, ← h3.2, h]⟩
    obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, y ≠ x ∧ p = ![x, y, x, y] :=
      ⟨p 0, p 1, hne, by funext i; fin_cases i <;> simp [h3.1, h3.2]⟩
    exact absurd hP (not_planarPiece_cross K x y hxy)
  by_cases h4 : p 0 = p 3 ∧ p 1 = p 2
  · have hne : p 1 ≠ p 0 := fun h ↦ h1 ⟨h.symm, by rw [← h4.2, ← h4.1, h]⟩
    obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, y ≠ x ∧ p = ![x, y, y, x] :=
      ⟨p 0, p 1, hne, by funext i; fin_cases i <;> simp [h4.1, h4.2]⟩
    exact tutte_opp K x y hxy
  have hiso : ∃ i : Fin 4, ∀ j, j ≠ i → p j ≠ p i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j0, hj0, e0⟩ := hcon 0
    obtain ⟨j1, hj1, e1⟩ := hcon 1
    obtain ⟨j2, hj2, e2⟩ := hcon 2
    obtain ⟨j3, hj3, e3⟩ := hcon 3
    fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;>
      simp only [Fin.isValue, ne_eq, not_true_eq_false, Fin.reduceFinMk] at hj0 hj1 hj2 hj3 e0 e1 e2 e3 <;>
      grind
  obtain ⟨i, hi⟩ := hiso
  rw [tutteComb_eq_zero_of_isolated_terminal K p i hi]
  exact dvd_zero _

end Base

/-! ### Tutte's relation -/

theorem tutte_relation_aux : ∀ (n : ℕ) {E : Type uE} [Fintype E] [DecidableEq E]
    (K : LoopMultigraph V E) (p : Fin 4 → V), Fintype.card E = n → PlanarPiece K p →
    (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣ tutteComb K p := by
  intro n
  induction n with
  | zero =>
    intro E _ _ K p hn hP
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hn
    exact tutte_base K p hP
  | succ n ih =>
    intro E _ _ K p hn hP
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {y : E // y ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    by_cases hl : K.endAt e 0 = K.endAt e 1
    · rw [tutteComb_loop K p e hl]
      exact dvd_mul_of_dvd_right (ih (deleteEdge K e) p hcard (hP.delete e)) _
    · rw [tutteComb_dc K p e hl]
      exact dvd_sub (ih (contractEdge K e) _ hcard (hP.contract e hl))
        (ih (deleteEdge K e) p hcard (hP.delete e))

/-- **Tutte's linear relation** for planar four-terminal pieces, as a polynomial identity:
`Q F(H) - (Q - 1) F(23|41) + F(12|34)` is divisible by `Q² - 3Q + 1`. -/
theorem tutte_relation {K : LoopMultigraph V E} {p : Fin 4 → V} (h : PlanarPiece K p) :
    (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣
      X * flowPoly (glue K p rH) - (X - 1) * flowPoly (glue K p r23) +
        flowPoly (glue K p r12) :=
  tutte_relation_aux _ K p rfl h

/-- Tutte's relation at a root of `Q² - 3Q + 1`. -/
theorem tutte_relation_eval {K : LoopMultigraph V E} {p : Fin 4 → V} (h : PlanarPiece K p)
    (t : ℝ) (ht : t ^ 2 - 3 * t + 1 = 0) :
    t * evR (flowPoly (glue K p rH)) t - (t - 1) * evR (flowPoly (glue K p r23)) t +
      evR (flowPoly (glue K p r12)) t = 0 := by
  obtain ⟨Q, hQ⟩ := tutte_relation h
  have := congrArg (fun P : ℤ[X] ↦ evR P t) hQ
  simp only [evR, map_add, map_sub, map_mul, aeval_X, map_one, map_pow, map_ofNat] at this
  simp only [evR]
  rw [this, ht, zero_mul]

/-- **AK18 (2.8)**, Tutte's relation at `Q = φ + 1`. -/
theorem tutte_relation_phi_add_one {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : PlanarPiece K p) :
    evR (flowPoly (glue K p rH)) (phi + 1) =
      phi⁻¹ * evR (flowPoly (glue K p r23)) (phi + 1) -
        phi⁻¹ ^ 2 * evR (flowPoly (glue K p r12)) (phi + 1) := by
  have h0 := tutte_relation_eval h (phi + 1) (by linear_combination phi_sq)
  have hinv : phi⁻¹ = phi - 1 :=
    (eq_inv_of_mul_eq_one_left (by linear_combination phi_sq)).symm
  rw [hinv]
  set A := evR (flowPoly (glue K p rH)) (phi + 1)
  set B := evR (flowPoly (glue K p r23)) (phi + 1)
  set C := evR (flowPoly (glue K p r12)) (phi + 1)
  linear_combination (phi - 1) ^ 2 * h0 + (-A * phi + B * (phi - 1)) * phi_sq

/-- **AK18 (2.9)**, Tutte's relation at `Q = 2 - φ`. -/
theorem tutte_relation_two_sub_phi {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : PlanarPiece K p) :
    evR (flowPoly (glue K p rH)) (2 - phi) =
      -phi * evR (flowPoly (glue K p r23)) (2 - phi) -
        phi ^ 2 * evR (flowPoly (glue K p r12)) (2 - phi) := by
  have h0 := tutte_relation_eval h (2 - phi) (by linear_combination phi_sq)
  set A := evR (flowPoly (glue K p rH)) (2 - phi)
  set B := evR (flowPoly (glue K p r23)) (2 - phi)
  set C := evR (flowPoly (glue K p r12)) (2 - phi)
  linear_combination phi ^ 2 * h0 + (A * (phi - 1) - B * phi) * phi_sq

/-- Tutte's relation modulo `5` (at `Q = 4`, where `Q² - 3Q + 1 = 5`). -/
theorem tutte_relation_mod_five {K : LoopMultigraph V E} {p : Fin 4 → V}
    (h : PlanarPiece K p) :
    (flowPoly (glue K p rH)).eval 4 ≡
      2 * (flowPoly (glue K p r23)).eval 4 + (flowPoly (glue K p r12)).eval 4 [ZMOD 5] := by
  obtain ⟨Q, hQ⟩ := tutte_relation h
  have := congrArg (Polynomial.eval 4) hQ
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_pow, eval_ofNat] at this
  rw [Int.modEq_iff_dvd]
  refine ⟨-4 * Q.eval 4 + 3 * (flowPoly (glue K p rH)).eval 4 -
    2 * (flowPoly (glue K p r23)).eval 4 + (flowPoly (glue K p r12)).eval 4, ?_⟩
  linear_combination (-4 : ℤ) * this

end GraphPuzzles.GoldenIdentity
