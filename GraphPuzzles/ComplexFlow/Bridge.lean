module

public import GraphPuzzles.ComplexFlow.Defs
public import GraphPuzzles.ComplexFlow.Polygon
public import GraphPuzzles.Graph.LoopMultigraphIso

@[expose] public section

/-!
# Edge flows on `petersen` versus dart flows

An edge flow `f : Fin 15 → ℂ` on `LoopMultigraph.petersen` (edge `e` oriented from its end `0` to
its end `1`) corresponds to the dart function `dartOf f x y = ± f (eix x y)`.  We prove that `f`
is a flow iff `dartOf f` is a `DartFlow`, that norms agree, and express the values of a dart flow
on the fifteen edges through its polygon `(X, Y, Z)` (`polyFlow`).

We also turn an automorphism `ψ` of the Petersen graph (a bijection of `Fin 10` preserving
adjacency) into an `EndpointIso petersen petersen`, and define the pull-back `pullIso` of an edge
function along any `EndpointIso` (an edge whose two ends are exchanged changes sign).
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph

/-! ### Pull-back along an endpoint isomorphism -/

section Pull

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
  [DecidableEq V] [DecidableEq V']
  {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}

/-- The pull-back of an edge function of `G'` to `G` along an endpoint isomorphism `G ≅ G'`. -/
def pullIso {M : Type*} [Neg M] (σ : EndpointIso G G') (f : E' → M) (e : E) : M :=
  if σ.endEquiv e 0 = 0 then f (σ.edgeEquiv e) else -f (σ.edgeEquiv e)

theorem fin2_equiv_cases (π : Fin 2 ≃ Fin 2) : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
  have h : π 0 ≠ π 1 := π.injective.ne (by decide)
  revert h
  generalize π 0 = a
  generalize π 1 = b
  fin_cases a <;> fin_cases b <;> simp

theorem inflowV_pullIso {M : Type*} [AddCommGroup M] (σ : EndpointIso G G') (f : E' → M)
    (v : V) : inflowV G (pullIso σ f) v = inflowV G' f (σ.vertexEquiv v) := by
  unfold inflowV
  rw [← Equiv.sum_comp σ.edgeEquiv]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hi : ∀ i, (G.endAt e i = v ↔
      G'.endAt (σ.edgeEquiv e) (σ.endEquiv e i) = σ.vertexEquiv v) := fun i => by
    rw [← σ.map_endAt, σ.vertexEquiv.apply_eq_iff_eq]
  rcases fin2_equiv_cases (σ.endEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have a0 := hi 0; have a1 := hi 1
    rw [h0] at a0; rw [h1] at a1
    simp only [pullIso, h0, ite_true]
    by_cases b1 : G.endAt e 1 = v <;> by_cases b0 : G.endAt e 0 = v <;>
      simp_all
  · have a0 := hi 0; have a1 := hi 1
    rw [h0] at a0; rw [h1] at a1
    simp only [pullIso, h0, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    by_cases b1 : G.endAt e 1 = v <;> by_cases b0 : G.endAt e 0 = v <;>
      simp_all

theorem isVFlow_pullIso {M : Type*} [AddCommGroup M] (σ : EndpointIso G G') {f : E' → M}
    (hf : IsVFlow G' f) : IsVFlow G (pullIso σ f) := fun v => by
  rw [inflowV_pullIso]; exact hf _

omit [DecidableEq V] [DecidableEq V'] in
theorem norm_pullIso {M : Type*} [SeminormedAddCommGroup M] (σ : EndpointIso G G') (f : E' → M)
    (e : E) : ‖pullIso σ f e‖ = ‖f (σ.edgeEquiv e)‖ := by
  unfold pullIso; split_ifs <;> simp

end Pull

/-! ### The Petersen graph -/

/-- The ends of the edges of `petersen`. -/
abbrev pE (e : Fin 15) (i : Fin 2) : Fin 10 := petersen.endAt e i

theorem eix_spec : ∀ x y : Fin 10, adjB x y = true →
    (eor x y = true ∧ pE (eix x y) 0 = x ∧ pE (eix x y) 1 = y) ∨
    (eor x y = false ∧ pE (eix x y) 0 = y ∧ pE (eix x y) 1 = x) := by
  unfold pE petersen; decide

theorem edge_spec : ∀ e : Fin 15, adjB (pE e 0) (pE e 1) = true ∧ eor (pE e 0) (pE e 1) = true ∧
    eix (pE e 0) (pE e 1) = e := by
  unfold pE petersen; decide

theorem eor_swap : ∀ x y : Fin 10, adjB x y = true → eor y x = !eor x y ∧ eix y x = eix x y := by
  decide

theorem edge_ext : ∀ e e' : Fin 15, ((pE e 0 = pE e' 0 ∧ pE e 1 = pE e' 1) ∨
    (pE e 0 = pE e' 1 ∧ pE e 1 = pE e' 0)) → e = e' := by
  unfold pE petersen; decide

/-- The dart function of an edge function. -/
def dartOf {M : Type*} [Neg M] (f : Fin 15 → M) (x y : Fin 10) : M :=
  if eor x y then f (eix x y) else -f (eix x y)

variable {M : Type*} [AddCommGroup M]

theorem dartOf_edge (f : Fin 15 → M) (e : Fin 15) : dartOf f (pE e 0) (pE e 1) = f e := by
  obtain ⟨-, h1, h2⟩ := edge_spec e
  rw [dartOf, h1, ite_eq_left rfl, h2]

theorem dartOf_anti (f : Fin 15 → M) {x y : Fin 10} (h : adjB x y = true) :
    dartOf f y x = -dartOf f x y := by
  obtain ⟨h1, h2⟩ := eor_swap x y h
  unfold dartOf
  rw [h1, h2]
  cases eor x y <;> simp

theorem norm_dartOf {N : Type*} [SeminormedAddCommGroup N] (f : Fin 15 → N) (x y : Fin 10) :
    ‖dartOf f x y‖ = ‖f (eix x y)‖ := by
  unfold dartOf; split_ifs <;> simp

theorem inflow_petersen (f : Fin 15 → M) (v : Fin 10) :
    inflowV petersen f v = -(dartOf f v (nb v 0) + dartOf f v (nb v 1) + dartOf f v (nb v 2)) := by
  fin_cases v <;>
  simp [inflowV, Fin.sum_univ_succ, petersen, dartOf, eix, eor, nb] <;> abel

/-- An edge flow gives a dart flow. -/
theorem dartFlow_of {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) : DartFlow (dartOf f) where
  anti x y h := dartOf_anti f h
  cons x := by
    rw [sum_adj]
    have := hf x
    rw [inflow_petersen, neg_eq_zero] at this
    exact this

/-- A dart flow of the form `dartOf f` comes from an edge flow. -/
theorem isVFlow_of {f : Fin 15 → ℂ} (hf : DartFlow (dartOf f)) : IsVFlow petersen f := fun v => by
  rw [inflow_petersen, hf.cons3 v, neg_zero]

theorem normed_of {f : Fin 15 → ℂ} (hf : ∀ e, InR ‖f e‖) : Normed (dartOf f) :=
  fun x y _ => by rw [norm_dartOf]; exact hf _

/-- A dart function agreeing with `c • dartOf f` on the fifteen edges agrees on all darts. -/
theorem dart_eq_of_edges {G : Fin 10 → Fin 10 → ℂ} (hG : DartFlow G) {L : ℂ → ℂ}
    (hL : ∀ z, L (-z) = -L z) {f : Fin 15 → ℂ} (h : ∀ e, G (pE e 0) (pE e 1) = L (f e)) :
    ∀ x y, adjB x y = true → G x y = L (dartOf f x y) := by
  intro x y hxy
  rcases eix_spec x y hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have := h (eix x y)
    rw [h2, h3] at this
    rw [this, dartOf, h1, ite_eq_left rfl]
  · have := h (eix x y)
    rw [h2, h3] at this
    rw [hG.anti y x (by rw [adjB_symm]; exact hxy), this, dartOf, h1]
    simp [hL]

/-! ### The fifteen edge values of a dart flow, through its polygon -/

/-- The edge function of a polygon `(X, Y, Z)`. -/
def polyFlow (X Y Z : Fin 3 → ℂ) : Fin 15 → ℂ :=
  ![X 0 - Z 2, X 0, Y 0, Z 0, Z 0 - X 1, X 2 - Z 1, -Z 2, X 0 - Y 0, Y 0 - Z 0, X 1, -Z 1, -Y 2,
    -Y 1, -X 2, X 1 - Y 1]

theorem dart_polyFlow {G : Fin 10 → Fin 10 → ℂ} (hG : DartFlow G) (e : Fin 15) :
    G (pE e 0) (pE e 1) = polyFlow (polyX G) (polyY G) (polyZ G) e := by
  have u0 : G 4 0 = G 3 4 - G 4 9 := dart_us hG 0
  have u1 : G 5 0 = G 7 5 - G 5 8 := dart_us hG 1
  have u2 : G 1 0 = G 6 1 - G 1 2 := dart_us hG 2
  have c0 : G 2 7 = G 1 2 - G 2 3 := dart_chord hG 0
  have c1 : G 9 6 = G 4 9 - G 9 7 := dart_chord hG 1
  have w0 : G 3 8 = G 2 3 - G 3 4 := dart_wv hG 0
  have a := hG.anti
  fin_cases e
  · show G 0 1 = G 1 2 - G 6 1
    rw [a 1 0 rfl, u2]; ring
  · rfl
  · rfl
  · rfl
  · exact u0
  · show G 0 5 = G 5 8 - G 7 5
    rw [a 5 0 rfl, u1]; ring
  · show G 1 6 = -G 6 1
    exact a 6 1 rfl
  · exact c0
  · exact w0
  · rfl
  · show G 5 7 = -G 7 5
    exact a 7 5 rfl
  · show G 6 8 = -G 8 6
    exact a 8 6 rfl
  · show G 7 9 = -G 9 7
    exact a 9 7 rfl
  · show G 8 5 = -G 5 8
    exact a 5 8 rfl
  · exact c1

/-! ### Automorphisms as endpoint isomorphisms -/

/-- The edge map of a vertex automorphism. -/
def isoEdge (ψ : Fin 10 → Fin 10) (e : Fin 15) : Fin 15 := eix (ψ (pE e 0)) (ψ (pE e 1))

theorem isoEdge_inj {ψ : Fin 10 → Fin 10} (hψ : IsAut ψ) : Function.Injective (isoEdge ψ) := by
  intro e e' h
  have ha : ∀ e : Fin 15, adjB (ψ (pE e 0)) (ψ (pE e 1)) = true := fun e => by
    rw [hψ.2]; exact (edge_spec e).1
  apply edge_ext
  unfold isoEdge at h
  have s1 := eix_spec _ _ (ha e)
  have s2 := eix_spec _ _ (ha e')
  rw [h] at s1
  have inj := hψ.1
  rcases s1 with ⟨-, p1, q1⟩ | ⟨-, p1, q1⟩ <;> rcases s2 with ⟨-, p2, q2⟩ | ⟨-, p2, q2⟩
  · left; exact ⟨inj (p1.symm.trans p2), inj (q1.symm.trans q2)⟩
  · right; exact ⟨inj (p1.symm.trans p2), inj (q1.symm.trans q2)⟩
  · right; exact ⟨inj (q1.symm.trans q2), inj (p1.symm.trans p2)⟩
  · left; exact ⟨inj (q1.symm.trans q2), inj (p1.symm.trans p2)⟩

/-- The endpoint isomorphism of `petersen` induced by a vertex automorphism. -/
noncomputable def isoOfAut (ψ : Fin 10 → Fin 10) (hψ : IsAut ψ) : EndpointIso petersen petersen where
  vertexEquiv := Equiv.ofBijective ψ hψ.bijective
  edgeEquiv := Equiv.ofBijective (isoEdge ψ) (Finite.injective_iff_bijective.1 (isoEdge_inj hψ))
  endEquiv e := if eor (ψ (pE e 0)) (ψ (pE e 1)) then Equiv.refl _ else Equiv.swap 0 1
  map_endAt e i := by
    have ha : adjB (ψ (pE e 0)) (ψ (pE e 1)) = true := by rw [hψ.2]; exact (edge_spec e).1
    simp only [Equiv.ofBijective_apply, isoEdge]
    rcases eix_spec _ _ ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [ite_eq_left h1]
      fin_cases i
      · exact h2.symm
      · exact h3.symm
    · rw [ite_eq_right (by rw [h1]; decide)]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Equiv.swap_apply_left]; exact h3.symm
      · simp only [Fin.mk_one, Fin.isValue, Equiv.swap_apply_right]; exact h2.symm

theorem pullIso_isoOfAut {N : Type*} [Neg N] {ψ : Fin 10 → Fin 10} (hψ : IsAut ψ)
    (g : Fin 15 → N) (e : Fin 15) :
    pullIso (isoOfAut ψ hψ) g e = dartOf g (ψ (pE e 0)) (ψ (pE e 1)) := by
  unfold pullIso isoOfAut dartOf
  simp only [Equiv.ofBijective_apply, isoEdge]
  by_cases h : eor (ψ (pE e 0)) (ψ (pE e 1)) = true
  · simp [h]
  · simp [h]

theorem IsAut.comp {φ ψ : Fin 10 → Fin 10} (hφ : IsAut φ) (hψ : IsAut ψ) : IsAut (φ ∘ ψ) :=
  ⟨hφ.1.comp hψ.1, fun x y => by simp only [Function.comp, hφ.2, hψ.2]⟩

theorem IsAut.symm {φ : Fin 10 → Fin 10} (hφ : IsAut φ) :
    IsAut (Equiv.ofBijective φ hφ.bijective).symm :=
  ⟨(Equiv.ofBijective φ hφ.bijective).symm.injective, fun x y => by
    rw [← hφ.2]
    simp only [Equiv.ofBijective_apply_symm_apply]⟩

end GraphPuzzles.ComplexFlow
