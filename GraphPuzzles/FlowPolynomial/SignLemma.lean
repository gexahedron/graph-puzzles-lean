module

public import GraphPuzzles.FlowPolynomial.Glue
public import GraphPuzzles.FlowPolynomial.GoldenRatio
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# The sign lemma of Agol and Krushkal (AK16, Lemma 3.3(1))

Let `K` be a graph with four terminals `x₁ = p 0`, `x₂ = p 1`, `y₁ = p 2`, `y₂ = p 3`.

* `H₁` is `K` with two new vertices `w, w'` and the edges `x₁w, x₂w, y₁w', y₂w', ww'`;
* `H₂` is `K` with the edges `x₁y₁, x₂y₂`;
* `H₃` is `K` with the edges `x₁x₂, y₁y₂`.

These are the graphs of AK16, Figure 6.  At `a = 2 - φ`,
`(-1)^{b₁(H₁)+1} (F_{H₁}(a) + φ F_{H₂}(a) + φ² F_{H₃}(a)) ≥ 0`
(`ak_sign_lemma`).  For connected `H₁` the sign is `(-1)^{|V(H₁)|-|E(H₁)|}`, which is the form
(eq:ak) of the paper; with the cycle rank `b₁` the statement needs no connectedness.

The proof is the one of AK16: induction on the edges of `K` by deletion and contraction, which
change `b₁(H₁)` by `1` and `0`, and loop removal, which changes `b₁(H₁)` by `1` while the loop
value `a - 1 = -φ⁻¹` is negative.  When the edge of `K` is a bridge of `H₁` (no `F₂`-flow of
`H₁` is non-zero on it), it is a bridge of all three graphs and all three flow polynomials vanish.
For `K` without edges the value depends on the pattern of coincidences among the terminals:
it is `0` unless the terminals pair up as `{x₁, y₂}, {x₂, y₁}`, where it is `-φ` (the non-planar
basis element `e₄` of AK16, Figure 9).  These finitely many small flow polynomials are computed
with the verified evaluator.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

universe uV uE

set_option linter.unusedSectionVars false

/-- The local piece of `H₁`. -/
def rH1 : Fin 5 → Fin 2 → Fin 4 ⊕ Fin 2 :=
  ![![Sum.inl 0, Sum.inr 0], ![Sum.inl 1, Sum.inr 0], ![Sum.inl 2, Sum.inr 1],
    ![Sum.inl 3, Sum.inr 1], ![Sum.inr 0, Sum.inr 1]]

/-- The local piece of `H₂`. -/
def rH2 : Fin 2 → Fin 2 → Fin 4 ⊕ Empty := ![![Sum.inl 0, Sum.inl 2], ![Sum.inl 1, Sum.inl 3]]

/-- The local piece of `H₃`. -/
def rH3 : Fin 2 → Fin 2 → Fin 4 ⊕ Empty := ![![Sum.inl 0, Sum.inl 1], ![Sum.inl 2, Sum.inl 3]]

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The graph `H₁`. -/
abbrev akH1 (K : LoopMultigraph V E) (p : Fin 4 → V) := glue K p rH1

/-- The graph `H₂`. -/
abbrev akH2 (K : LoopMultigraph V E) (p : Fin 4 → V) := glue K p rH2

/-- The graph `H₃`. -/
abbrev akH3 (K : LoopMultigraph V E) (p : Fin 4 → V) := glue K p rH3

/-- The combination `F_{H₁}(a) + φ F_{H₂}(a) + φ² F_{H₃}(a)`. -/
noncomputable def akSum (K : LoopMultigraph V E) (p : Fin 4 → V) : ℝ :=
  evR (flowPoly (akH1 K p)) aG + phi * evR (flowPoly (akH2 K p)) aG +
    phi ^ 2 * evR (flowPoly (akH3 K p)) aG

theorem akSum_loop (K : LoopMultigraph V E) (p : Fin 4 → V) (e : E)
    (he : K.endAt e 0 = K.endAt e 1) : akSum K p = (aG - 1) * akSum (deleteEdge K e) p := by
  unfold akSum
  rw [flowPoly_glue_loop K p rH1 e he, flowPoly_glue_loop K p rH2 e he,
    flowPoly_glue_loop K p rH3 e he]
  simp only [evR_mul, evR_X_sub_one]
  ring

theorem akSum_dc (K : LoopMultigraph V E) (p : Fin 4 → V) (e : E)
    (he : K.endAt e 0 ≠ K.endAt e 1) :
    akSum K p = akSum (contractEdge K e) (fun d ↦ contractVertex K e (p d)) -
      akSum (deleteEdge K e) p := by
  unfold akSum
  rw [flowPoly_glue_delete_contract K p rH1 e he, flowPoly_glue_delete_contract K p rH2 e he,
    flowPoly_glue_delete_contract K p rH3 e he]
  simp only [evR_sub]
  ring

/-- A separating two-colouring at `e` gives a bridge. -/
theorem not_bridgeless_of_separating {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    {G : LoopMultigraph V' E'} (c : V' → Bool) (e : E')
    (hc : ∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1)) (hce : c (G.endAt e 0) ≠ c (G.endAt e 1)) :
    ¬ G.IsBridgeless :=
  fun hb ↦ hce (hb e c hc)

/-- If an edge of `K` is separated in `H₁`, all three flow polynomials vanish. -/
theorem akSum_eq_zero_of_separating (K : LoopMultigraph V E) (p : Fin 4 → V) (e : E)
    (c : V ⊕ Fin 2 → Bool)
    (hc : ∀ f, f ≠ Sum.inl e → c ((akH1 K p).endAt f 0) = c ((akH1 K p).endAt f 1))
    (hce : c ((akH1 K p).endAt (Sum.inl e) 0) ≠ c ((akH1 K p).endAt (Sum.inl e) 1)) :
    akSum K p = 0 := by
  have hp : ∀ i, c (Sum.inl (p i)) = c (Sum.inr 0) := by
    have h0 := hc (Sum.inr 0) Sum.inr_ne_inl
    have h1 := hc (Sum.inr 1) Sum.inr_ne_inl
    have h2 := hc (Sum.inr 2) Sum.inr_ne_inl
    have h3 := hc (Sum.inr 3) Sum.inr_ne_inl
    have h4 := hc (Sum.inr 4) Sum.inr_ne_inl
    simp [rH1, place] at h0 h1 h2 h3 h4
    intro i; fin_cases i
    · exact h0
    · exact h1
    · simp only [Fin.reduceFinMk]; rw [h2, h4]
    · simp only [Fin.reduceFinMk]; rw [h3, h4]
  let c' : V ⊕ Empty → Bool := Sum.elim (fun v ↦ c (Sum.inl v)) (fun x ↦ x.elim)
  have key : ∀ r : Fin 2 → Fin 2 → Fin 4 ⊕ Empty, ¬ (glue K p r).IsBridgeless := by
    intro r
    refine not_bridgeless_of_separating c' (Sum.inl e) (fun f hf ↦ ?_) (by simpa [c'] using hce)
    rcases f with y | j
    · have := hc (Sum.inl y) (by simpa using hf)
      simpa [c'] using this
    · simp only [glue_inr]
      rcases r j 0 with d | x
      · rcases r j 1 with d' | x'
        · simp [place, c', hp]
        · exact x'.elim
      · exact x.elim
  unfold akSum
  rw [flowPoly_eq_zero_of_not_bridgeless (not_bridgeless_of_separating c (Sum.inl e) hc hce),
    flowPoly_eq_zero_of_not_bridgeless (key rH2), flowPoly_eq_zero_of_not_bridgeless (key rH3)]
  simp [evR_zero]

/-! ### The base case: `K` without edges -/

section Base

variable [IsEmpty E] (K : LoopMultigraph V E)

/-- A vertex lying on a single edge-end gives a bridge. -/
theorem not_bridgeless_of_unique_end {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    (G : LoopMultigraph V' E') (x : V') (e₀ : E') (i₀ : Fin 2) (hx : G.endAt e₀ i₀ = x)
    (hother : G.endAt e₀ (1 - i₀) ≠ x) (huniq : ∀ e i, G.endAt e i = x → e = e₀) :
    ¬ G.IsBridgeless := by
  classical
  refine not_bridgeless_of_separating (fun v ↦ decide (v = x)) e₀ (fun f hf ↦ ?_) ?_
  · have h0 : G.endAt f 0 ≠ x := fun h ↦ hf (huniq f 0 h)
    have h1 : G.endAt f 1 ≠ x := fun h ↦ hf (huniq f 1 h)
    simp [h0, h1]
  · fin_cases i₀
    · simp only [Fin.zero_eta] at hx hother
      simp [hx, show G.endAt e₀ 1 ≠ x from hother]
    · simp only [Fin.mk_one] at hx hother
      simp [hx, show G.endAt e₀ 0 ≠ x from hother]

theorem akSum_eq_zero_of_isolated_terminal (p : Fin 4 → V) (i : Fin 4)
    (hi : ∀ j, j ≠ i → p j ≠ p i) : akSum K p = 0 := by
  have hb1 : ¬ (akH1 K p).IsBridgeless := by
    refine not_bridgeless_of_unique_end _ (Sum.inl (p i)) (Sum.inr (![0, 1, 2, 3] i)) 0
      ?_ ?_ ?_
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [rH1, place]
    · intro f k hf
      rcases f with y | j
      · exact isEmptyElim y
      · fin_cases j <;> fin_cases k <;> fin_cases i <;>
          simp [rH1, place] at hf ⊢ <;> exact absurd hf (hi _ (by decide))
  have hb2 : ¬ (akH2 K p).IsBridgeless := by
    refine not_bridgeless_of_unique_end _ (Sum.inl (p i))
      (Sum.inr (![0, 1, 0, 1] i)) (![0, 0, 1, 1] i) ?_ ?_ ?_
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [rH2, place] <;> exact hi _ (by decide)
    · intro f k hf
      rcases f with y | j
      · exact isEmptyElim y
      · fin_cases j <;> fin_cases k <;> fin_cases i <;>
          simp [rH2, place] at hf ⊢ <;> exact absurd hf (hi _ (by decide))
  have hb3 : ¬ (akH3 K p).IsBridgeless := by
    refine not_bridgeless_of_unique_end _ (Sum.inl (p i))
      (Sum.inr (![0, 0, 1, 1] i)) (![0, 1, 0, 1] i) ?_ ?_ ?_
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [rH3, place] <;> exact hi _ (by decide)
    · intro f k hf
      rcases f with y | j
      · exact isEmptyElim y
      · fin_cases j <;> fin_cases k <;> fin_cases i <;>
          simp [rH3, place] at hf ⊢ <;> exact absurd hf (hi _ (by decide))
  unfold akSum
  rw [flowPoly_eq_zero_of_not_bridgeless hb1, flowPoly_eq_zero_of_not_bridgeless hb2,
    flowPoly_eq_zero_of_not_bridgeless hb3]
  simp [evR_zero]

/-! #### Small flow polynomials -/

instance (n : ℕ) (L : List (ℕ × ℕ)) (hL : Valid n L) :
    DecidablePred (IsFlow (A := F₂) (listGraph n L hL)) := fun z ↦ by
  unfold IsFlow; infer_instance

theorem b1_listGraph_eq {n : ℕ} (L : List (ℕ × ℕ)) (hL : Valid n L) (k : ℕ)
    (h : Fintype.card {z : Fin L.length → F₂ // IsFlow (listGraph n L hL) z} = 2 ^ k) :
    b1 (listGraph n L hL) = k := by
  have := card_flows_eq_pow (listGraph n L hL)
  rw [Nat.card_eq_fintype_card, h] at this
  exact (Nat.pow_right_injective (le_refl 2) this).symm

/-- `[(0,2),(1,2),(1,3),(0,3),(2,3)]`: `H₁` for the crossing pattern. -/
def lThetaD : List (ℕ × ℕ) := [(0, 2), (1, 2), (1, 3), (0, 3), (2, 3)]
/-- `H₁` for the pattern `{x₁ y₁ | x₂ y₂}`. -/
def lThetaC : List (ℕ × ℕ) := [(0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]
/-- `H₁` for the pattern `{x₁ x₂ | y₁ y₂}`. -/
def lBridgeB : List (ℕ × ℕ) := [(0, 2), (0, 2), (1, 3), (1, 3), (2, 3)]
/-- `H₁` for the pattern `{x₁ x₂ y₁ y₂}`. -/
def lFullA : List (ℕ × ℕ) := [(0, 1), (0, 1), (0, 2), (0, 2), (1, 2)]
/-- A digon. -/
def lDigon : List (ℕ × ℕ) := [(0, 1), (0, 1)]
/-- A digon, the second edge reversed. -/
def lDigon' : List (ℕ × ℕ) := [(0, 1), (1, 0)]
/-- Two loops at two vertices. -/
def lLoops : List (ℕ × ℕ) := [(0, 0), (1, 1)]
/-- Two loops at one vertex. -/
def lLoops' : List (ℕ × ℕ) := [(0, 0), (0, 0)]

theorem flowPoly_lThetaD : flowPoly (listGraph 4 lThetaD (by decide)) = (X - 1) * (X - 2) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 2)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_lThetaC : flowPoly (listGraph 4 lThetaC (by decide)) = (X - 1) * (X - 2) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 2)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_lBridgeB : flowPoly (listGraph 4 lBridgeB (by decide)) = 0 :=
  flowPoly_listGraph_eq _ _ _ (fun _ ↦ 0) (fun x ↦ by simp) (by simp) (by decide +kernel)
theorem flowPoly_lFullA :
    flowPoly (listGraph 3 lFullA (by decide)) = (X - 1) * (X - 2) * (X - 2) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 2) * (x - 2)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_lDigon : flowPoly (listGraph 2 lDigon (by decide)) = X - 1 :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ x - 1) (fun x ↦ by simp) (by compute_degree!)
    (by decide +kernel)
theorem flowPoly_lDigon' : flowPoly (listGraph 2 lDigon' (by decide)) = X - 1 :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ x - 1) (fun x ↦ by simp) (by compute_degree!)
    (by decide +kernel)
theorem flowPoly_lLoops : flowPoly (listGraph 2 lLoops (by decide)) = (X - 1) * (X - 1) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 1)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem flowPoly_lLoops' : flowPoly (listGraph 1 lLoops' (by decide)) = (X - 1) * (X - 1) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 1)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)
theorem b1_lThetaD : b1 (listGraph 4 lThetaD (by decide)) = 2 :=
  b1_listGraph_eq _ _ _ (by decide)

/-! #### The four patterns without isolated terminals -/

/-- The edge bijection for an edgeless `K`. -/
def emptyEdgeEquiv (F : Type*) {n : ℕ} (L : List (ℕ × ℕ)) (h : n = L.length) (e : F ≃ Fin n) :
    E ⊕ F ≃ Fin L.length where
  toFun x := match x with
    | Sum.inl y => isEmptyElim y
    | Sum.inr f => finCongr h (e f)
  invFun i := Sum.inr (e.symm (finCongr h.symm i))
  left_inv x := by
    rcases x with y | f
    · exact isEmptyElim y
    · simp
  right_inv i := by simp

@[simp] theorem emptyEdgeEquiv_inr (F : Type*) {n : ℕ} (L : List (ℕ × ℕ)) (h : n = L.length)
    (e : F ≃ Fin n) (f : F) :
    ((emptyEdgeEquiv (E := E) F L h e (Sum.inr f)) : ℕ) = (e f : ℕ) := rfl

/-- The crossing pattern `x₁ = y₂`, `x₂ = y₁`: the value is `-φ`, and `b₁(H₁) = 2`. -/
theorem ak_cross (x y : V) (hxy : y ≠ x) :
    akSum K ![x, y, y, x] = -phi ∧ b1 (akH1 K ![x, y, y, x]) = 2 := by
  let σ1 : V ⊕ Fin 2 → Fin 4 := Sum.elim (fun v ↦ if v = x then 0 else 1)
    (fun j ↦ if j = 0 then 2 else 3)
  have R1 : Relabel (akH1 K ![x, y, y, x]) (listGraph 4 lThetaD (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lThetaD rfl (Equiv.refl _)) σ1
      ![Sum.inl x, Sum.inl y, Sum.inr 0, Sum.inr 1]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, rH1, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, rH1, place, hxy, lThetaD] <;> rfl)
  let σ2 : V ⊕ Empty → Fin 2 := Sum.elim (fun v ↦ if v = x then 0 else 1) (fun e ↦ e.elim)
  have R2 : Relabel (akH2 K ![x, y, y, x]) (listGraph 2 lDigon' (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lDigon' rfl (Equiv.refl _)) σ2
      ![Sum.inl x, Sum.inl y]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ2, rH2, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ2, rH2, place, hxy, lDigon'] <;> rfl)
  have R3 : Relabel (akH3 K ![x, y, y, x]) (listGraph 2 lDigon' (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lDigon' rfl (Equiv.refl _)) σ2
      ![Sum.inl x, Sum.inl y]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ2, rH3, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ2, rH3, place, hxy, lDigon'] <;> rfl)
  refine ⟨?_, by rw [b1_eq_of_relabel R1, b1_lThetaD]⟩
  unfold akSum
  rw [flowPoly_eq_of_relabel R1, flowPoly_eq_of_relabel R2, flowPoly_eq_of_relabel R3,
    flowPoly_lThetaD, flowPoly_lDigon']
  simp only [evR_mul, evR_X_sub_one, evR_X_sub_two]
  unfold aG; linear_combination (-phi) * phi_sq

/-- The pattern `x₁ = y₁`, `x₂ = y₂`: the value is `0`. -/
theorem ak_parallel (x y : V) (hxy : y ≠ x) : akSum K ![x, y, x, y] = 0 := by
  let σ1 : V ⊕ Fin 2 → Fin 4 := Sum.elim (fun v ↦ if v = x then 0 else 1)
    (fun j ↦ if j = 0 then 2 else 3)
  have R1 : Relabel (akH1 K ![x, y, x, y]) (listGraph 4 lThetaC (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lThetaC rfl (Equiv.refl _)) σ1
      ![Sum.inl x, Sum.inl y, Sum.inr 0, Sum.inr 1]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, rH1, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, rH1, place, hxy, lThetaC] <;> rfl)
  let σ2 : V ⊕ Empty → Fin 2 := Sum.elim (fun v ↦ if v = x then 0 else 1) (fun e ↦ e.elim)
  have R2 : Relabel (akH2 K ![x, y, x, y]) (listGraph 2 lLoops (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lLoops rfl (Equiv.refl _)) σ2
      ![Sum.inl x, Sum.inl y]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ2, rH2, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ2, rH2, place, hxy, lLoops] <;> rfl)
  have R3 : Relabel (akH3 K ![x, y, x, y]) (listGraph 2 lDigon (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lDigon rfl (Equiv.refl _)) σ2
      ![Sum.inl x, Sum.inl y]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ2, rH3, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ2, rH3, place, hxy, lDigon] <;> rfl)
  unfold akSum
  rw [flowPoly_eq_of_relabel R1, flowPoly_eq_of_relabel R2, flowPoly_eq_of_relabel R3,
    flowPoly_lThetaC, flowPoly_lLoops, flowPoly_lDigon]
  simp only [evR_mul, evR_X_sub_one, evR_X_sub_two]
  unfold aG; ring

/-- The pattern `x₁ = x₂`, `y₁ = y₂`: the value is `0`. -/
theorem ak_adjacent (x y : V) (hxy : y ≠ x) : akSum K ![x, x, y, y] = 0 := by
  let σ1 : V ⊕ Fin 2 → Fin 4 := Sum.elim (fun v ↦ if v = x then 0 else 1)
    (fun j ↦ if j = 0 then 2 else 3)
  have R1 : Relabel (akH1 K ![x, x, y, y]) (listGraph 4 lBridgeB (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lBridgeB rfl (Equiv.refl _)) σ1
      ![Sum.inl x, Sum.inl y, Sum.inr 0, Sum.inr 1]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, rH1, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, rH1, place, hxy, lBridgeB] <;> rfl)
  let σ2 : V ⊕ Empty → Fin 2 := Sum.elim (fun v ↦ if v = x then 0 else 1) (fun e ↦ e.elim)
  have R2 : Relabel (akH2 K ![x, x, y, y]) (listGraph 2 lDigon (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lDigon rfl (Equiv.refl _)) σ2
      ![Sum.inl x, Sum.inl y]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ2, rH2, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ2, rH2, place, hxy, lDigon] <;> rfl)
  have R3 : Relabel (akH3 K ![x, x, y, y]) (listGraph 2 lLoops (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lLoops rfl (Equiv.refl _)) σ2
      ![Sum.inl x, Sum.inl y]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ2, rH3, place, hxy])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ2, rH3, place, hxy, lLoops] <;> rfl)
  unfold akSum
  rw [flowPoly_eq_of_relabel R1, flowPoly_eq_of_relabel R2, flowPoly_eq_of_relabel R3,
    flowPoly_lBridgeB, flowPoly_lDigon, flowPoly_lLoops]
  simp only [evR_mul, evR_X_sub_one, evR_zero]
  unfold aG; linear_combination (phi ^ 2 - phi) * phi_sq

/-- All four terminals coincide: the value is `0`. -/
theorem ak_full (x : V) : akSum K ![x, x, x, x] = 0 := by
  let σ1 : V ⊕ Fin 2 → Fin 3 := Sum.elim (fun _ ↦ 0) (fun j ↦ if j = 0 then 1 else 2)
  have R1 : Relabel (akH1 K ![x, x, x, x]) (listGraph 3 lFullA (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lFullA rfl (Equiv.refl _)) σ1
      ![Sum.inl x, Sum.inr 0, Sum.inr 1]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ1, rH1, place])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ1, rH1, place, lFullA] <;> rfl)
  let σ2 : V ⊕ Empty → Fin 1 := fun _ ↦ 0
  have R2 : Relabel (akH2 K ![x, x, x, x]) (listGraph 1 lLoops' (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lLoops' rfl (Equiv.refl _)) σ2 ![Sum.inl x]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ2, rH2, place])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ2, rH2, place])
  have R3 : Relabel (akH3 K ![x, x, x, x]) (listGraph 1 lLoops' (by decide)) :=
    Relabel.ofLeftInverse (emptyEdgeEquiv _ lLoops' rfl (Equiv.refl _)) σ2 ![Sum.inl x]
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · fin_cases f <;> fin_cases i <;> simp [σ2, rH3, place])
      (fun e i ↦ by
        rcases e with e | f
        · exact isEmptyElim e
        · apply Fin.ext
          fin_cases f <;> fin_cases i <;>
            simp [σ2, rH3, place])
  unfold akSum
  rw [flowPoly_eq_of_relabel R1, flowPoly_eq_of_relabel R2, flowPoly_eq_of_relabel R3,
    flowPoly_lFullA, flowPoly_lLoops']
  simp only [evR_mul, evR_X_sub_one, evR_X_sub_two]
  unfold aG; linear_combination (phi ^ 2 - phi) * phi_sq

/-- The base case: an edgeless `K`. -/
theorem ak_base (p : Fin 4 → V) :
    akSum K p = 0 ∨ (akSum K p = -phi ∧ b1 (akH1 K p) = 2) := by
  by_cases h1 : p 0 = p 1 ∧ p 2 = p 3
  · by_cases h2 : p 0 = p 2
    · obtain ⟨x, rfl⟩ : ∃ x, p = ![x, x, x, x] :=
        ⟨p 0, by funext i; fin_cases i <;> simp <;> grind⟩
      exact Or.inl (ak_full K x)
    · obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, y ≠ x ∧ p = ![x, x, y, y] :=
        ⟨p 0, p 2, Ne.symm h2, by funext i; fin_cases i <;> simp [h1.1, h1.2]⟩
      exact Or.inl (ak_adjacent K x y hxy)
  by_cases h3 : p 0 = p 2 ∧ p 1 = p 3
  · have hne : p 1 ≠ p 0 := fun h ↦ h1 ⟨h.symm, by rw [← h3.1, ← h3.2, h]⟩
    obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, y ≠ x ∧ p = ![x, y, x, y] :=
      ⟨p 0, p 1, hne, by funext i; fin_cases i <;> simp [h3.1, h3.2]⟩
    exact Or.inl (ak_parallel K x y hxy)
  by_cases h4 : p 0 = p 3 ∧ p 1 = p 2
  · have hne : p 1 ≠ p 0 := fun h ↦ h1 ⟨h.symm, by rw [← h4.2, ← h4.1, h]⟩
    obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, y ≠ x ∧ p = ![x, y, y, x] :=
      ⟨p 0, p 1, hne, by funext i; fin_cases i <;> simp [h4.1, h4.2]⟩
    exact Or.inr (ak_cross K x y hxy)
  left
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
  exact akSum_eq_zero_of_isolated_terminal K p i hi

end Base

/-! ### The induction -/

theorem aG_sub_one_neg : aG - 1 < 0 := by linarith [aG_lt_one]

/-- **AK16, Lemma 3.3(1)**, in the form with the cycle rank of `H₁`. -/
theorem ak_sign_lemma : ∀ (n : ℕ) {E : Type uE} [Fintype E] [DecidableEq E]
    (K : LoopMultigraph V E) (p : Fin 4 → V), Fintype.card E = n →
    0 ≤ (-1 : ℝ) ^ (b1 (akH1 K p) + 1) * akSum K p := by
  intro n
  induction n with
  | zero =>
    intro E _ _ K p hn
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hn
    rcases ak_base K p with h | ⟨h, hb⟩
    · simp [h]
    · rw [h, hb]; norm_num; exact phi_pos.le
  | succ n ih =>
    intro E _ _ K p hn
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {y : E // y ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    by_cases hl : K.endAt e 0 = K.endAt e 1
    · have hb := b1_glue_loop K p rH1 e hl
      have h := ih (deleteEdge K e) p hcard
      rw [akSum_loop K p e hl, ← hb, pow_succ]
      have : (-1 : ℝ) ^ (b1 (akH1 (deleteEdge K e) p) + 1) * (-1) * ((aG - 1) * akSum (deleteEdge K e) p) =
          (1 - aG) * ((-1 : ℝ) ^ (b1 (akH1 (deleteEdge K e) p) + 1) * akSum (deleteEdge K e) p) := by
        ring
      rw [this]
      exact mul_nonneg (by linarith [aG_lt_one]) h
    · by_cases hflow : ∃ z : E ⊕ Fin 5 → F₂, IsFlow (akH1 K p) z ∧ z (Sum.inl e) = 1
      · have hbc := b1_glue_contract K p rH1 e hl
        have hbd := b1_glue_delete_add_one K p rH1 e hflow
        have hc := ih (contractEdge K e) (fun d ↦ contractVertex K e (p d))
          (by simpa using hcard)
        have hd := ih (deleteEdge K e) p hcard
        rw [hbc] at hc
        rw [akSum_dc K p e hl]
        rw [← hbd] at ⊢
        rw [← hbd] at hc
        have : (-1 : ℝ) ^ (b1 (akH1 (deleteEdge K e) p) + 1 + 1) *
            (akSum (contractEdge K e) (fun d ↦ contractVertex K e (p d)) - akSum (deleteEdge K e) p) =
            (-1 : ℝ) ^ (b1 (akH1 (deleteEdge K e) p) + 1 + 1) *
              akSum (contractEdge K e) (fun d ↦ contractVertex K e (p d)) +
            (-1 : ℝ) ^ (b1 (akH1 (deleteEdge K e) p) + 1) * akSum (deleteEdge K e) p := by
          rw [pow_succ _ (b1 (akH1 (deleteEdge K e) p) + 1)]; ring
        rw [this]
        exact add_nonneg hc hd
      · push Not at hflow
        have hz : ∀ z : E ⊕ Fin 5 → F₂, IsFlow (akH1 K p) z → z (Sum.inl e) = 0 := by
          intro z hz
          have := hflow z hz
          revert this; generalize z (Sum.inl e) = t; revert t; decide
        obtain ⟨c, hc, hce⟩ := exists_separating_of_flows_vanish _ _ hz
        rw [akSum_eq_zero_of_separating K p e c hc hce, mul_zero]

end GraphPuzzles.FlowPolynomial
