module

public import GraphPuzzles.FlowPolynomial.F2Linear

@[expose] public section

/-!
# Lemma projection

Splitting off one coordinate of a nowhere-zero `F₂³`-flow on `G` gives an `F₂²`-flow `g` and an
`F₂`-flow `z`; the edges where `g` vanishes form a set `M` on which `z = 1`.  Hence

  `F_G(8) = ∑_M F_{G - M}(4) · #{F₂-flows z of G with z = 1 on M}`,

the sum over all edge sets `M`.  (The paper restricts the sum to admissible matchings and
evaluates the second factor as `2^{b₁(G-M)}`; that form is `lemma_projection` in
`PaperProjection.lean`, and the terms modulo `16` are evaluated in `Mod16.lean`.)
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph
open scoped BigOperators

universe u uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The spanning subgraph with edge set `K`. -/
def restrictTo (G : LoopMultigraph V E) (K : Finset E) : LoopMultigraph V {e // e ∈ K} :=
  ⟨fun e i ↦ G.endAt e.1 i⟩

/-- Extension by zero of a function on the edges of `K`. -/
def extendZero {A : Type u} [AddCommGroup A] (K : Finset E) (g : {e // e ∈ K} → A) : E → A :=
  fun e ↦ if h : e ∈ K then g ⟨e, h⟩ else 0

theorem inflow_restrictTo (G : LoopMultigraph V E) (K : Finset E) {A : Type u} [AddCommGroup A]
    (f : E → A) (v : V) :
    inflow (restrictTo G K) (fun e ↦ f e.1) v = ∑ e ∈ K, contrib G f v e := by
  unfold inflow
  rw [← Finset.sum_coe_sort K]
  rfl

theorem inflow_eq_restrictTo (G : LoopMultigraph V E) (K : Finset E) {A : Type u}
    [AddCommGroup A] (f : E → A) (hf : ∀ e, e ∉ K → f e = 0) (v : V) :
    inflow G f v = inflow (restrictTo G K) (fun e ↦ f e.1) v := by
  rw [inflow_restrictTo]
  unfold inflow
  symm
  apply Finset.sum_subset (Finset.subset_univ K)
  intro e _ he
  simp [contrib, hf e he]

@[simp] theorem extendZero_val {A : Type u} [AddCommGroup A] (K : Finset E)
    (g : {e // e ∈ K} → A) (e : {e // e ∈ K}) : extendZero K g e.1 = g e := by
  simp [extendZero, e.2]

theorem extendZero_of_not_mem {A : Type u} [AddCommGroup A] (K : Finset E)
    (g : {e // e ∈ K} → A) {e : E} (he : e ∉ K) : extendZero K g e = 0 := by
  simp [extendZero, he]

theorem inflow_extendZero (G : LoopMultigraph V E) (K : Finset E) {A : Type u} [AddCommGroup A]
    (g : {e // e ∈ K} → A) (v : V) :
    inflow G (extendZero K g) v = inflow (restrictTo G K) g v := by
  rw [inflow_eq_restrictTo G K _ (fun e he ↦ extendZero_of_not_mem K g he)]
  congr 1
  funext e; simp

/-- Flows of `G` supported on `K` are the flows of the subgraph. -/
def restrictFlowEquiv (G : LoopMultigraph V E) (K : Finset E) (A : Type u) [AddCommGroup A] :
    {f : E → A // IsFlow G f ∧ ∀ e, e ∉ K → f e = 0} ≃ {g : {e // e ∈ K} → A // IsFlow (restrictTo G K) g} where
  toFun f := ⟨fun e ↦ f.1 e.1, fun v ↦ by
    rw [← inflow_eq_restrictTo G K f.1 f.2.2]; exact f.2.1 v⟩
  invFun g := ⟨extendZero K g.1, fun v ↦ by rw [inflow_extendZero]; exact g.2 v,
    fun e he ↦ extendZero_of_not_mem K g.1 he⟩
  left_inv f := by
    ext1; funext e
    by_cases he : e ∈ K
    · simp [extendZero, he]
    · simp [extendZero, he, f.2.2 e he]
  right_inv g := by ext1; funext e; simp

/-- Nowhere-zero flows of the subgraph are the flows of `G` vanishing exactly off `K`. -/
def restrictNZEquiv (G : LoopMultigraph V E) (K : Finset E) (A : Type u) [AddCommGroup A] :
    {f : E → A // IsFlow G f ∧ ∀ e, f e = 0 ↔ e ∉ K} ≃ {g : {e // e ∈ K} → A // IsNZFlow (restrictTo G K) g} where
  toFun f := ⟨fun e ↦ f.1 e.1, fun v ↦ by
    rw [← inflow_eq_restrictTo G K f.1 (fun e he ↦ (f.2.2 e).mpr he)]; exact f.2.1 v,
    fun e h ↦ ((f.2.2 e.1).mp h) e.2⟩
  invFun g := ⟨extendZero K g.1, fun v ↦ by rw [inflow_extendZero]; exact g.2.1 v, fun e ↦ by
    by_cases he : e ∈ K
    · simp only [extendZero, he, dite_eq_left, not_true_eq_false, iff_false]; exact g.2.2 _
    · simp [extendZero, he]⟩
  left_inv f := by
    ext1; funext e
    by_cases he : e ∈ K
    · simp [extendZero, he]
    · simp [extendZero, he, (f.2.2 e).mpr he]
  right_inv g := by ext1; funext e; simp

/-- Additive maps commute with the net inflow. -/
theorem inflow_map (G : LoopMultigraph V E) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (f : E → A) (v : V) : inflow G (fun e ↦ φ (f e)) v = φ (inflow G f v) := by
  unfold inflow contrib
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_sub]
  split_ifs <;> simp

theorem isFlow_prod_iff (G : LoopMultigraph V E) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : E → A × B) :
    IsFlow G f ↔ IsFlow G (fun e ↦ (f e).1) ∧ IsFlow G (fun e ↦ (f e).2) := by
  have h1 := inflow_map G (AddMonoidHom.fst A B) f
  have h2 := inflow_map G (AddMonoidHom.snd A B) f
  simp only [AddMonoidHom.coe_fst, AddMonoidHom.coe_snd] at h1 h2
  constructor
  · intro hf
    exact ⟨fun v ↦ by rw [h1, hf v]; rfl, fun v ↦ by rw [h2, hf v]; rfl⟩
  · rintro ⟨ha, hb⟩ v
    exact Prod.ext (by rw [← h1]; exact ha v) (by rw [← h2]; exact hb v)

/-- The group `F₂³`. -/
abbrev Color3 := Color × F₂

theorem nat_card_color3 : Nat.card Color3 = 8 := by
  rw [Nat.card_eq_fintype_card]; rfl

/-- The number of `F₂`-flows of `G` equal to `1` on `M`. -/
noncomputable def zCount (G : LoopMultigraph V E) (M : Finset E) : ℕ :=
  Nat.card {z : E → F₂ // IsFlow G z ∧ ∀ e ∈ M, z e = 1}

theorem F₂_ne_zero_iff (a : F₂) : a ≠ 0 ↔ a = 1 := by revert a; decide

/-- **Lemma projection.** -/
theorem nzCount_color3_eq_sum (G : LoopMultigraph V E) :
    nzCount Color3 G = ∑ M : Finset E, nzCount Color (restrictTo G Mᶜ) * zCount G M := by
  classical
  let zs : {f : E → Color3 // IsNZFlow G f} → Finset E :=
    fun f ↦ Finset.univ.filter fun e ↦ (f.1 e).1 = 0
  have hsplit : nzCount Color3 G = ∑ M : Finset E, Nat.card {f // zs f = M} := by
    unfold nzCount
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv zs), Nat.card_sigma]
  rw [hsplit]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  unfold nzCount zCount
  rw [← Nat.card_congr (restrictNZEquiv G Mᶜ Color), ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun f ↦ (⟨fun e ↦ (f.1.1 e).1, ((isFlow_prod_iff G f.1.1).mp f.1.2.1).1, fun e ↦ by
          have := congrArg (e ∈ ·) f.2
          simp only [zs, Finset.mem_filter, Finset.mem_univ, true_and] at this
          rw [this, Finset.mem_compl, not_not]⟩,
        ⟨fun e ↦ (f.1.1 e).2, ((isFlow_prod_iff G f.1.1).mp f.1.2.1).2, fun e he ↦ by
          have := congrArg (e ∈ ·) f.2
          simp only [zs, Finset.mem_filter, Finset.mem_univ, true_and, he, iff_true,
            eq_iff_iff] at this
          have hnz := f.1.2.2 e
          rw [← F₂_ne_zero_iff]
          intro h2
          exact hnz (Prod.ext this h2)⟩)
      invFun := fun p ↦ ⟨⟨fun e ↦ (p.1.1 e, p.2.1 e),
          (isFlow_prod_iff G _).mpr ⟨p.1.2.1, p.2.2.1⟩, fun e h ↦ by
            have h1 : p.1.1 e = 0 := congrArg Prod.fst h
            have h2 : p.2.1 e = 0 := congrArg Prod.snd h
            have heM : e ∈ M := by
              have := (p.1.2.2 e).mp h1
              rwa [Finset.mem_compl, not_not] at this
            rw [p.2.2.2 e heM] at h2
            exact one_ne_zero h2⟩, by
          ext e
          simp only [zs, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [p.1.2.2 e, Finset.mem_compl, not_not]⟩
      left_inv := fun f ↦ by ext1; ext1; funext e; rfl
      right_inv := fun p ↦ by ext1 <;> ext1 <;> funext e <;> rfl }

end GraphPuzzles.FlowPolynomial
