module

public import GraphPuzzles.AK18.Local45
public import GraphPuzzles.GoldenIdentity.Claims

@[expose] public section

/-!
# Configured graphs of a diagram

A *diagram* is a strand graph `K : LoopMultigraph V E` with crossings `C`; the crossing `c` has
four terminals `port (c, k)`, `k = 0, 1, 2, 3`, in cyclic order.  For a configuration
`κ : C → Cfg` the configured graph `cfg K port κ` glues the local piece of `κ c`
(`Basic.lean`) at every crossing.  All configured graphs live on the same vertex type
`V ⊕ (C × Fin 3)` and edge type `E ⊕ ((C × Fin 4) ⊕ C)`.

This file proves the local relations at one crossing `c` used in AK18 §3:

* deletion–contraction along the gadget edge: `F(X) = F(I) + F(P)` (all graphs);
* Tutte's linear relation at `Q = 4` (golden lane, `tutte_flip`):
  `F(I)(4) ≡ 2 F(Q)(4) + F(P)(4) mod 5` when `cfg κ` has a planar rotation turning the gadget
  in the `I`-form at `c`.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial Function
open GraphPuzzles.Planarity hiding deleteEdge

set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V] [DecidableEq E]
  [DecidableEq C]

/-- The local pieces of all crossings. -/
def capAll (κ : C → Cfg) : (C × Fin 4) ⊕ C → Fin 2 → (C × Fin 4) ⊕ (C × Fin 3)
  | Sum.inl ck => ![Sum.inl ck, Sum.inr (ck.1, (κ ck.1).slot ck.2)]
  | Sum.inr c => fun i ↦ Sum.inr (c, (κ c).ecEnd i)

/-- The configured graph of a diagram. -/
def cfg (K : LoopMultigraph V E) (port : C × Fin 4 → V) (κ : C → Cfg) :
    LoopMultigraph (V ⊕ (C × Fin 3)) (E ⊕ ((C × Fin 4) ⊕ C)) :=
  glue K port (capAll κ)

/-- The gadget edge of the crossing `c`. -/
abbrev ec (E : Type*) (c : C) : E ⊕ ((C × Fin 4) ⊕ C) := Sum.inr (Sum.inr c)

/-- The port edge `k` of the crossing `c`. -/
abbrev pe (E : Type*) (c : C) (k : Fin 4) : E ⊕ ((C × Fin 4) ⊕ C) := Sum.inr (Sum.inl (c, k))

variable (K : LoopMultigraph V E) (port : C × Fin 4 → V) (κ : C → Cfg)

@[simp] theorem cfg_inl (e : E) (i : Fin 2) :
    (cfg K port κ).endAt (Sum.inl e) i = Sum.inl (K.endAt e i) := rfl

@[simp] theorem cfg_pe0 (c : C) (k : Fin 4) :
    (cfg K port κ).endAt (Sum.inr (Sum.inl (c, k))) 0 = Sum.inl (port (c, k)) := rfl

@[simp] theorem cfg_pe1 (c : C) (k : Fin 4) :
    (cfg K port κ).endAt (Sum.inr (Sum.inl (c, k))) 1 = Sum.inr (c, (κ c).slot k) := rfl

@[simp] theorem cfg_ec (c : C) (i : Fin 2) :
    (cfg K port κ).endAt (Sum.inr (Sum.inr c)) i = Sum.inr (c, (κ c).ecEnd i) := rfl

theorem graph_ext {V' E' : Type*} [Fintype V'] [Fintype E'] {G H : LoopMultigraph V' E'}
    (h : ∀ e i, G.endAt e i = H.endAt e i) : G = H := by
  cases G; cases H
  congr
  funext e i
  exact h e i

/-! ### Deletion–contraction along the gadget edge -/

section DC

variable {K port} (c : C)

theorem ec_ne (t : Cfg) (ht : t ≠ .U) :
    (cfg K port (update κ c t)).endAt (ec E c) 0 ≠
      (cfg K port (update κ c t)).endAt (ec E c) 1 := by
  cases t <;> simp_all [Cfg.ecEnd]

/-- `X / e = I / e`. -/
theorem contract_X_eq :
    contractEdge (cfg K port (update κ c .X)) (ec E c) =
      contractEdge (cfg K port (update κ c .I)) (ec E c) := by
  apply graph_ext
  rintro ⟨x, hx⟩ i
  simp only [contractEdge, contractVertex]
  rcases x with e | ⟨c', k⟩ | c'
  · simp
  · by_cases h : c' = c
    · subst h
      fin_cases k <;> fin_cases i <;> simp [Cfg.slot, Cfg.ecEnd]
    · fin_cases i <;> simp [h]
  · have h : c' ≠ c := fun h ↦ hx (by rw [h])
    simp [h]

/-- `I - e = P / e`. -/
theorem delete_I_eq :
    deleteEdge (cfg K port (update κ c .I)) (ec E c) =
      contractEdge (cfg K port (update κ c .P)) (ec E c) := by
  apply graph_ext
  rintro ⟨x, hx⟩ i
  simp only [contractEdge, contractVertex, deleteEdge]
  rcases x with e | ⟨c', k⟩ | c'
  · simp
  · by_cases h : c' = c
    · subst h
      fin_cases k <;> fin_cases i <;> simp [Cfg.slot, Cfg.ecEnd]
    · fin_cases i <;> simp [h]
  · have h : c' ≠ c := fun h ↦ hx (by rw [h])
    simp [h]

/-- In `P`, `X`, `Q` the gadget edge subdivides the port edge `1`: deleting it leaves the port
edge alone at the gadget vertex `2`. -/
theorem flowPoly_delete_eq_zero (t : Cfg) (ht : t = .P ∨ t = .X ∨ t = .Q) :
    flowPoly (deleteEdge (cfg K port (update κ c t)) (ec E c)) = 0 := by
  refine GoldenIdentity.flowPoly_eq_zero_of_lonely _ (⟨pe E c 1, by simp⟩, 1) ?_
  rintro ⟨⟨x, hx⟩, i⟩ hv
  simp only [LoopMultigraph.vertex, deleteEdge] at hv
  rcases x with e | ⟨c', k⟩ | c'
  · simp at hv
  · fin_cases i
    · simp at hv
    · simp only [Fin.mk_one, cfg_pe1, update_self, Sum.inr.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hk⟩ := hv
      rw [update_self] at hk
      rcases ht with rfl | rfl | rfl <;> fin_cases k <;> simp_all [Cfg.slot]
  · have h : c' ≠ c := fun h ↦ hx (by rw [h])
    simp [update_self, h] at hv

theorem flowPoly_eq_contract (t : Cfg) (ht : t = .P ∨ t = .X ∨ t = .Q) :
    flowPoly (cfg K port (update κ c t)) =
      flowPoly (contractEdge (cfg K port (update κ c t)) (ec E c)) := by
  rw [flowPoly_delete_contract _ _ (ec_ne κ c t (by rcases ht with rfl | rfl | rfl <;> simp)),
    flowPoly_delete_eq_zero κ c t ht, sub_zero]

/-- **Deletion–contraction at a crossing:** `F(X) = F(I) + F(P)`. -/
theorem flowPoly_X :
    flowPoly (cfg K port (update κ c .X)) =
      flowPoly (cfg K port (update κ c .I)) + flowPoly (cfg K port (update κ c .P)) := by
  rw [flowPoly_eq_contract κ c .X (by simp), contract_X_eq,
    flowPoly_delete_contract _ _ (ec_ne κ c .I (by simp)), delete_I_eq,
    ← flowPoly_eq_contract κ c .P (by simp)]
  ring

end DC

/-! ### Tutte's relation at a crossing in the `I`-form -/

section Tutte

variable {K port κ}

/-- The rotation turns the `I`-gadget of `c` as `e → p₀ → p₁` at `u` and `e → p₂ → p₃` at `v`. -/
def IForm (σ : Equiv.Perm (HalfEdge (E ⊕ ((C × Fin 4) ⊕ C)))) (c : C) : Prop :=
  σ (ec E c, 1) = (pe E c 0, 1) ∧ σ (pe E c 0, 1) = (pe E c 1, 1) ∧
    σ (ec E c, 0) = (pe E c 2, 1) ∧ σ (pe E c 2, 1) = (pe E c 3, 1)

/-- A code separating the ten darts around the gadget edge of `c`. -/
def dartCode (c : C) : HalfEdge (E ⊕ ((C × Fin 4) ⊕ C)) → ℕ
  | (Sum.inl _, _) => 100
  | (Sum.inr (Sum.inl (c', k)), i) => if c' = c then 2 + k + 4 * i else 100
  | (Sum.inr (Sum.inr c'), i) => if c' = c then i else 100

theorem degree_I_u (c : C) (hκ : κ c = .I) :
    (cfg K port κ).degree (Sum.inr (c, 0)) = 3 := by
  refine GoldenIdentity.degree_eq_three_of (a := (ec E c, 1)) (b := (pe E c 0, 1))
    (c := (pe E c 1, 1)) (by simp) (by simp) (by simp) _ fun z ↦ ?_
  rcases z with ⟨e | ⟨c', k⟩ | c', i⟩
  · simp [LoopMultigraph.vertex]
  · fin_cases i
    · simp [LoopMultigraph.vertex]
    · by_cases h : c' = c
      · subst h
        fin_cases k <;> simp [LoopMultigraph.vertex, hκ, Cfg.slot]
      · simp [LoopMultigraph.vertex, h]
  · by_cases h : c' = c
    · subst h
      fin_cases i <;> simp [LoopMultigraph.vertex, hκ, Cfg.ecEnd]
    · simp [LoopMultigraph.vertex, h]

theorem degree_I_v (c : C) (hκ : κ c = .I) :
    (cfg K port κ).degree (Sum.inr (c, 1)) = 3 := by
  refine GoldenIdentity.degree_eq_three_of (a := (ec E c, 0)) (b := (pe E c 2, 1))
    (c := (pe E c 3, 1)) (by simp) (by simp) (by simp) _ fun z ↦ ?_
  rcases z with ⟨e | ⟨c', k⟩ | c', i⟩
  · simp [LoopMultigraph.vertex]
  · fin_cases i
    · simp [LoopMultigraph.vertex]
    · by_cases h : c' = c
      · subst h
        fin_cases k <;> simp [LoopMultigraph.vertex, hκ, Cfg.slot]
      · simp [LoopMultigraph.vertex, h]
  · by_cases h : c' = c
    · subst h
      fin_cases i <;> simp [LoopMultigraph.vertex, hκ, Cfg.ecEnd]
    · simp [LoopMultigraph.vertex, h]

theorem tenDarts_of_IForm {c : C} (ρ : RotationSystem (cfg K port κ)) (hI : IForm ρ.rot c) :
    GoldenIdentity.tenDarts ρ (ec E c, 1) =
      ![(ec E c, 1), (pe E c 0, 1), (pe E c 1, 1), (ec E c, 0), (pe E c 2, 1), (pe E c 3, 1),
        (pe E c 0, 0), (pe E c 1, 0), (pe E c 2, 0), (pe E c 3, 0)] := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  have hf0 : endFlip (E ⊕ ((C × Fin 4) ⊕ C)) (ec E c, 1) = (ec E c, 0) := rfl
  have hfk : ∀ k, endFlip (E ⊕ ((C × Fin 4) ⊕ C)) (pe E c k, 1) = (pe E c k, 0) := fun k ↦ rfl
  unfold GoldenIdentity.tenDarts
  simp only [h1, h2, hf0, h3, h4, hfk]

theorem flipHyp_of_IForm {c : C} (hκ : κ c = .I) (ρ : RotationSystem (cfg K port κ))
    (hI : IForm ρ.rot c) : GoldenIdentity.FlipHyp ρ (ec E c, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tenDarts_of_IForm ρ hI]
    refine Injective.of_comp (f := dartCode c) ?_
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [dartCode]
  · have : (cfg K port κ).vertex (ec E c, 1) = Sum.inr (c, 0) := by
      simp [LoopMultigraph.vertex, hκ, Cfg.ecEnd]
    rw [this]
    exact degree_I_u c hκ
  · have : (cfg K port κ).vertex (endFlip _ (ec E c, 1)) = Sum.inr (c, 1) := by
      simp [LoopMultigraph.vertex, endFlip, hκ, Cfg.ecEnd]
    rw [this]
    exact degree_I_v c hκ

/-- The flip of the `I`-gadget, minus its gadget edge, is `Q / e`. -/
theorem flip_delete_eq {c : C} (hκ : κ c = .I) (ρ : RotationSystem (cfg K port κ))
    (hI : IForm ρ.rot c) :
    deleteEdge (GoldenIdentity.flipGraph ρ (ec E c, 1)) (ec E c) =
      contractEdge (cfg K port (update κ c .Q)) (ec E c) := by
  have ht := tenDarts_of_IForm ρ hI
  have t1 : GoldenIdentity.tenDarts ρ (ec E c, 1) 1 = (pe E c 0, 1) := by rw [ht]; rfl
  have t3 : GoldenIdentity.tenDarts ρ (ec E c, 1) 3 = (ec E c, 0) := by rw [ht]; rfl
  have t4 : GoldenIdentity.tenDarts ρ (ec E c, 1) 4 = (pe E c 2, 1) := by rw [ht]; rfl
  have t0 : GoldenIdentity.tenDarts ρ (ec E c, 1) 0 = (ec E c, 1) := by rw [ht]; rfl
  apply graph_ext
  rintro ⟨x, hx⟩ i
  simp only [contractEdge, contractVertex, deleteEdge, GoldenIdentity.flipGraph, t0, t1, t3, t4]
  rcases x with e | ⟨c', k⟩ | c'
  · simp
  · by_cases h : c' = c
    · subst h
      fin_cases k <;> fin_cases i <;> simp [Cfg.slot, Cfg.ecEnd, LoopMultigraph.vertex, hκ]
    · fin_cases i <;> simp [h]
  · have h : c' ≠ c := fun h ↦ hx (by rw [h])
    simp [h]

/-- **Tutte's relation at a crossing** (AK18 (2.8) at `Q = 4`):
`F(I)(4) ≡ 2 F(Q)(4) + F(P)(4) mod 5`. -/
theorem tutte_site {c : C} (hκ : κ c = .I) (ρ : RotationSystem (cfg K port κ))
    (hρ : IsPlanarMap ρ.rot (endFlip _)) (hI : IForm ρ.rot c) :
    (flowPoly (cfg K port κ)).eval 4 ≡
      2 * (flowPoly (cfg K port (update κ c .Q))).eval 4 +
        (flowPoly (cfg K port (update κ c .P))).eval 4 [ZMOD 5] := by
  have hF := flipHyp_of_IForm hκ ρ hI
  have hdvd := Polynomial.eval_dvd (x := (4 : ℤ)) (GoldenIdentity.Claims.tutte_flip hF hρ)
  have hκI : update κ c .I = κ := by rw [← hκ, update_eq_self]
  have e1 : flowPoly (deleteEdge (GoldenIdentity.flipGraph ρ (ec E c, 1)) (ec E c, 1).1) =
      flowPoly (cfg K port (update κ c .Q)) := by
    rw [show (ec E c, (1 : Fin 2)).1 = ec E c from rfl, flip_delete_eq hκ ρ hI,
      ← flowPoly_eq_contract κ c .Q (by simp)]
  have e2 : flowPoly (deleteEdge (cfg K port κ) (ec E c, 1).1) =
      flowPoly (cfg K port (update κ c .P)) := by
    rw [show (ec E c, (1 : Fin 2)).1 = ec E c from rfl]
    conv_lhs => rw [← hκI]
    rw [delete_I_eq, ← flowPoly_eq_contract κ c .P (by simp)]
  rw [e1, e2] at hdvd
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_one, eval_ofNat] at hdvd
  norm_num at hdvd
  rw [Int.ModEq]
  omega

end Tutte

end GraphPuzzles.AK18
