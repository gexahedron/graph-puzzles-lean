module

public import GraphPuzzles.ComplexFlow.Bridge

@[expose] public section

/-!
# Triangle expansions `P_S` of the Petersen graph (§6)

For `S ⊆ V(P)`, the graph `PS S` replaces each vertex `x ∈ S` by a triangle `(x, 0), (x, 1),
(x, 2)`; the old edge from `x` to its neighbour `nb x j` is attached at `(x, j)`, and the triangle
edges are `(x, j) → (x, j + 1)`.  Vertices outside `S` are `(x, 0)`.

* `contract_flow`: contracting the triangles turns a flow on `PS S` into a flow on `P` with the
  same values on the old edges (proved by summing the inflows over each fibre).
* `extend_flow`: a flow `f` on `P` extends by triangle values `ξ x j` (on `(x, j) → (x, j + 1)`)
  whenever `ξ x (j - 1) - ξ x j` is the outward value `dartOf f x (nb x j)`.
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph

/-! ### Fibre sums of inflows -/

theorem sum_fiber_inflowV {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    (G' : LoopMultigraph V' E') (π : V' → Fin 10) (g : E' → ℂ) (x : Fin 10) :
    ∑ p ∈ Finset.univ.filter (fun p => π p = x), inflowV G' g p =
      ∑ e, ((if π (G'.endAt e 1) = x then g e else 0) -
        (if π (G'.endAt e 0) = x then g e else 0)) := by
  unfold inflowV
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp [Finset.mem_filter]

/-! ### The graph `P_S` -/

variable (S : Finset (Fin 10))

/-- Vertices of `P_S`. -/
abbrev VS := {p : Fin 10 × Fin 3 // p.1 ∈ S ∨ p.2 = 0}
/-- Triangle edges of `P_S`: `(x, j) → (x, j + 1)` for `x ∈ S`. -/
abbrev TS := {q : Fin 10 × Fin 3 // q.1 ∈ S}
/-- Edges of `P_S`: the old edges and the triangle edges. -/
abbrev ES := Fin 15 ⊕ TS S

/-- The index `j` with `nb x j = y`. -/
def slot (x y : Fin 10) : Fin 3 := if nb x 0 = y then 0 else if nb x 1 = y then 1 else 2

/-- The end `i` of the old edge `e` in `P_S`. -/
def attach (e : Fin 15) (i : Fin 2) : VS S :=
  if h : pE e i ∈ S then ⟨(pE e i, slot (pE e i) (pE e (1 - i))), Or.inl h⟩
  else ⟨(pE e i, 0), Or.inr rfl⟩

/-- The end `i` of a triangle edge. -/
def triEnd (q : TS S) (i : Fin 2) : VS S :=
  if i = 0 then ⟨q.1, Or.inl q.2⟩ else ⟨(q.1.1, q.1.2 + 1), Or.inl q.2⟩

/-- **The triangle expansion `P_S`.** -/
def PS : LoopMultigraph (VS S) (ES S) :=
  ⟨fun e i => Sum.elim (fun e => attach S e i) (fun q => triEnd S q i) e⟩

/-- The full expansion `P_Δ`. -/
abbrev PDelta : LoopMultigraph (VS Finset.univ) (ES Finset.univ) := PS Finset.univ

theorem attach_fst (e : Fin 15) (i : Fin 2) : (attach S e i).1.1 = pE e i := by
  unfold attach; split_ifs <;> rfl

theorem triEnd_fst (q : TS S) (i : Fin 2) : (triEnd S q i).1.1 = q.1.1 := by
  unfold triEnd; split_ifs <;> rfl

/-! ### Contraction -/

/-- **Contraction.** A flow on `P_S` restricts to a flow on `P` on the old edges. -/
theorem contract_flow {g : ES S → ℂ} (hg : IsVFlow (PS S) g) :
    IsVFlow petersen (fun e => g (Sum.inl e)) := by
  intro x
  have h := sum_fiber_inflowV (PS S) (fun p => p.1.1) g x
  rw [Finset.sum_eq_zero (fun p _ => hg p), Fintype.sum_sum_type] at h
  have ht : ∑ q : TS S, ((if ((PS S).endAt (Sum.inr q) 1).1.1 = x then g (Sum.inr q) else 0) -
      (if ((PS S).endAt (Sum.inr q) 0).1.1 = x then g (Sum.inr q) else 0)) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      simp only [PS, Sum.elim_inr, triEnd_fst, sub_self]
  rw [ht, add_zero] at h
  simp only [PS, Sum.elim_inl, attach_fst] at h
  exact h.symm

/-! ### Extension -/

/-- The edge function of `P_S` with old values `f` and triangle values `ξ`. -/
def extend (f : Fin 15 → ℂ) (ξ : Fin 10 → Fin 3 → ℂ) : ES S → ℂ :=
  Sum.elim f (fun q => ξ q.1.1 q.1.2)

theorem attach_eq_iff_mem {x : Fin 10} (hx : x ∈ S) (e : Fin 15) (i : Fin 2) (j : Fin 3)
    (hp : x ∈ S ∨ j = 0) :
    attach S e i = ⟨(x, j), hp⟩ ↔ pE e i = x ∧ slot x (pE e (1 - i)) = j := by
  unfold attach
  split_ifs with h
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; rw [← h1]; exact ⟨rfl, h2⟩
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1]; exact h2
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩; exact absurd (h1 ▸ hx) h
    · rintro ⟨h1, -⟩; exact absurd (h1 ▸ hx) h

theorem attach_eq_iff_nmem {x : Fin 10} (hx : x ∉ S) (e : Fin 15) (i : Fin 2)
    (hp : x ∈ S ∨ (0 : Fin 3) = 0) : attach S e i = ⟨(x, 0), hp⟩ ↔ pE e i = x := by
  unfold attach
  split_ifs with h
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩; exact absurd (h1 ▸ h) hx
    · rintro h1; exact absurd (h1 ▸ h) hx
  · simp

theorem triEnd_one_iff (q : TS S) {x : Fin 10} (hx : x ∈ S) (j : Fin 3) (hp : x ∈ S ∨ j = 0) :
    triEnd S q 1 = ⟨(x, j), hp⟩ ↔ (⟨(x, j - 1), hx⟩ : TS S) = q := by
  obtain ⟨⟨y, k⟩, hy⟩ := q
  simp only [triEnd, show (1 : Fin 2) ≠ 0 by decide, ite_false, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩; simp
  · rintro ⟨rfl, rfl⟩; simp

theorem triEnd_zero_iff (q : TS S) {x : Fin 10} (hx : x ∈ S) (j : Fin 3) (hp : x ∈ S ∨ j = 0) :
    triEnd S q 0 = ⟨(x, j), hp⟩ ↔ (⟨(x, j), hx⟩ : TS S) = q := by
  obtain ⟨⟨y, k⟩, hy⟩ := q
  simp only [triEnd, ite_true, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩; simp
  · rintro ⟨rfl, rfl⟩; simp

theorem slot_in_iff : ∀ (x : Fin 10) (j : Fin 3) (e : Fin 15),
    (pE e 1 = x ∧ slot x (pE e 0) = j) ↔ (e = eix x (nb x j) ∧ eor x (nb x j) = false) := by
  unfold pE petersen; decide

theorem slot_out_iff : ∀ (x : Fin 10) (j : Fin 3) (e : Fin 15),
    (pE e 0 = x ∧ slot x (pE e 1) = j) ↔ (e = eix x (nb x j) ∧ eor x (nb x j) = true) := by
  unfold pE petersen; decide

/-- The old edges attached at `(x, j)` contribute minus the outward value at `x` towards
`nb x j`. -/
theorem oldSum_eq (f : Fin 15 → ℂ) (x : Fin 10) (j : Fin 3) :
    ∑ e : Fin 15, ((if pE e 1 = x ∧ slot x (pE e 0) = j then f e else 0) -
      (if pE e 0 = x ∧ slot x (pE e 1) = j then f e else 0)) = -dartOf f x (nb x j) := by
  simp only [slot_in_iff, slot_out_iff, ite_and]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, dartOf]
  cases eor x (nb x j) <;> simp

theorem inflow_extend_mem (f : Fin 15 → ℂ) (ξ : Fin 10 → Fin 3 → ℂ) {x : Fin 10} (hx : x ∈ S)
    (j : Fin 3) (hp : x ∈ S ∨ j = 0) :
    inflowV (PS S) (extend S f ξ) ⟨(x, j), hp⟩ = -dartOf f x (nb x j) + ξ x (j - 1) - ξ x j := by
  unfold inflowV
  rw [Fintype.sum_sum_type]
  simp only [PS, Sum.elim_inl, Sum.elim_inr, extend, attach_eq_iff_mem S hx, triEnd_one_iff S _ hx,
    triEnd_zero_iff S _ hx, sub_self, sub_zero]
  rw [oldSum_eq, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem inflow_extend_nmem (f : Fin 15 → ℂ) (ξ : Fin 10 → Fin 3 → ℂ) {x : Fin 10} (hx : x ∉ S)
    (hp : x ∈ S ∨ (0 : Fin 3) = 0) :
    inflowV (PS S) (extend S f ξ) ⟨(x, 0), hp⟩ = inflowV petersen f x := by
  unfold inflowV
  rw [Fintype.sum_sum_type]
  have ht : ∀ q : TS S, ∀ i, triEnd S q i ≠ ⟨(x, 0), hp⟩ := fun q i h => by
    have := congrArg (fun p : VS S => p.1.1) h
    simp only [triEnd_fst] at this
    exact hx (this ▸ q.2)
  simp only [PS, Sum.elim_inl, Sum.elim_inr, extend, attach_eq_iff_nmem S hx, ht, ite_false,
    sub_self, Finset.sum_const_zero, add_zero]

/-- **Extension.** -/
theorem extend_flow {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) {ξ : Fin 10 → Fin 3 → ℂ}
    (hξ : ∀ x ∈ S, ∀ j, ξ x (j - 1) - ξ x j = dartOf f x (nb x j)) :
    IsVFlow (PS S) (extend S f ξ) := by
  rintro ⟨⟨x, j⟩, hp⟩
  by_cases hx : x ∈ S
  · rw [inflow_extend_mem S f ξ hx j hp]
    linear_combination hξ x hx j
  · obtain rfl : j = 0 := hp.resolve_left hx
    rw [inflow_extend_nmem S f ξ hx hp]
    exact hf x

/-- Conservation at a vertex of a triangle, read backwards. -/
theorem flow_triangle {g : ES S → ℂ} (hg : IsVFlow (PS S) g) {x : Fin 10} (hx : x ∈ S)
    (j : Fin 3) :
    g (Sum.inr ⟨(x, j - 1), hx⟩) - g (Sum.inr ⟨(x, j), hx⟩) =
      dartOf (fun e => g (Sum.inl e)) x (nb x j) := by
  have h := hg ⟨(x, j), Or.inl hx⟩
  have e : g = extend S (fun e => g (Sum.inl e)) (fun y k =>
      if hy : y ∈ S then g (Sum.inr ⟨(y, k), hy⟩) else 0) := by
    funext p
    rcases p with e | ⟨⟨y, k⟩, hy⟩
    · rfl
    · simp [extend, hy]
  rw [e, inflow_extend_mem S _ _ hx j] at h
  simp only [hx, dite_eq_left] at h
  linear_combination h

/-- The triangle values `![t, t - D₁, t + D₀]` satisfy the condition of `extend_flow`. -/
theorem tri_vals_ok {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) (t : Fin 10 → ℂ) (x : Fin 10)
    (j : Fin 3) :
    (![t x, t x - dartOf f x (nb x 1), t x + dartOf f x (nb x 0)] : Fin 3 → ℂ) (j - 1) -
      (![t x, t x - dartOf f x (nb x 1), t x + dartOf f x (nb x 0)] : Fin 3 → ℂ) j =
      dartOf f x (nb x j) := by
  have h := (dartFlow_of hf).cons3 x
  fin_cases j <;> simp
  linear_combination -h

end GraphPuzzles.ComplexFlow
