module

public import GraphPuzzles.Planarity.Insert

@[expose] public section

/-!
# Three moves on planar maps

For a combinatorial map `(σ, α)` (`α` a fixed involution) we use three elementary moves, each a
right multiplication of the rotation `σ` by a transposition `swap a b`:

* **split** (`a`, `b` in one vertex cycle): the vertex is split into two;
* **merge of two components** (`a`, `b` in different components): two vertices of different
  components are identified;
* **merge inside a face** (`a`, `b` in different vertex cycles whose corners `α a`, `α b` lie on
  one face): two vertices on a common face are identified.

All three keep a planar map planar.  These are the combinatorial forms of drawing a curve
through a vertex, of joining two drawings at a point, and of pinching a face.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles GraphPuzzles.Planarity Equiv Relation

set_option linter.unusedSectionVars false

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem face_mul_swap {σ α : Perm D} (hα : ∀ x, α (α x) = x) (a b : D) :
    σ * swap a b * α = σ * α * swap (α a) (α b) := by
  rw [mul_swap_mul_eq, inv_apply_of_involutive hα, inv_apply_of_involutive hα]

theorem orbit_alpha {σ α : Perm D} (x : D) : EqvGen (mapStep σ α) x (α x) :=
  EqvGen.rel _ _ (Or.inr rfl)

/-- **Split.** Splitting a vertex of a planar map keeps it planar. -/
theorem isPlanarMap_split {σ α : Perm D} (hα : ∀ x, α (α x) = x) (hp : IsPlanarMap σ α)
    {a b : D} (hab : σ.SameCycle a b) (hne : a ≠ b) : IsPlanarMap (σ * swap a b) α := by
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = σ * swap a b := ⟨_, rfl⟩
  rw [← hσ']
  have hback : σ' * swap a b = σ := by rw [hσ', mul_assoc, swap_mul_self, mul_one]
  have nv := numCycles_mul_swap_eq_add_one σ hab hne
  rw [← hσ'] at nv
  have hsep : ¬ σ'.SameCycle a b := hσ' ▸ not_sameCycle_mul_swap σ hab hne
  have hface : σ' * α = σ * α * swap (α a) (α b) := hσ' ▸ face_mul_swap hα a b
  have hface' : σ * α = σ' * α * swap (α a) (α b) := by
    rw [← hback]; exact face_mul_swap hα a b
  have hαne : α a ≠ α b := fun h ↦ hne (by rw [← hα a, h, hα])
  have heu := euler_inequality σ' α hα
  -- components of `σ'` versus `σ`
  have hcomp : numOrbits σ' α = numOrbits σ α ∨ numOrbits σ' α = numOrbits σ α + 1 := by
    by_cases hr : EqvGen (mapStep σ' α) a b
    · left
      have := numOrbits_mul_swap_of_orbit (α := α) hsep hr
      rw [hback] at this
      exact this.symm
    · right
      have := numOrbits_mul_swap_of_not_orbit (α := α) hsep hr
      rw [hback] at this
      exact this
  unfold IsPlanarMap at hp ⊢
  by_cases hf : (σ * α).SameCycle (α a) (α b)
  · have nf := numCycles_mul_swap_eq_add_one (σ * α) hf hαne
    rw [← hface] at nf
    rcases hcomp with hc | hc <;> omega
  · have nf := numCycles_eq_numCycles_mul_swap_add_one (σ * α) hf
    rw [← hface] at nf
    -- the split does not disconnect: otherwise the faces of `σ'` would merge back
    have hr : EqvGen (mapStep σ' α) a b := by
      by_contra hr
      have hf' : ¬ (σ' * α).SameCycle (α a) (α b) := by
        intro h
        apply hr
        exact EqvGen.trans _ _ _ (orbit_alpha a)
          (EqvGen.trans _ _ _ (orbit_of_sameCycle_face h) (EqvGen.symm _ _ (orbit_alpha b)))
      have nf' := numCycles_eq_numCycles_mul_swap_add_one (σ' * α) hf'
      rw [← hface'] at nf'
      omega
    have := numOrbits_mul_swap_of_orbit (α := α) hsep hr
    rw [hback] at this
    omega

/-- **Merge of two components.** Identifying two vertices of different components keeps a planar
map planar. -/
theorem isPlanarMap_merge_orbit {σ α : Perm D} (hα : ∀ x, α (α x) = x) (hp : IsPlanarMap σ α)
    {a b : D} (hab : ¬ EqvGen (mapStep σ α) a b) : IsPlanarMap (σ * swap a b) α := by
  have hsc : ¬ σ.SameCycle a b := fun h ↦ hab (orbit_of_sameCycle_left h)
  have nv := numCycles_eq_numCycles_mul_swap_add_one σ hsc
  have hf : ¬ (σ * α).SameCycle (α a) (α b) := by
    intro h
    apply hab
    exact EqvGen.trans _ _ _ (orbit_alpha a)
      (EqvGen.trans _ _ _ (orbit_of_sameCycle_face h) (EqvGen.symm _ _ (orbit_alpha b)))
  have nf := numCycles_eq_numCycles_mul_swap_add_one (σ * α) hf
  rw [← face_mul_swap hα] at nf
  have no := numOrbits_mul_swap_of_not_orbit hsc hab
  unfold IsPlanarMap at hp ⊢
  omega

/-- **Merge inside a face.** Identifying two vertices whose corners `α a`, `α b` lie on one face
keeps a planar map planar. -/
theorem isPlanarMap_merge_face {σ α : Perm D} (hα : ∀ x, α (α x) = x) (hp : IsPlanarMap σ α)
    {a b : D} (hab : ¬ σ.SameCycle a b) (hf : (σ * α).SameCycle (α a) (α b)) :
    IsPlanarMap (σ * swap a b) α := by
  have hne : a ≠ b := fun h ↦ hab (h ▸ Perm.SameCycle.refl _ _)
  have hαne : α a ≠ α b := fun h ↦ hne (by rw [← hα a, h, hα])
  have nv := numCycles_eq_numCycles_mul_swap_add_one σ hab
  have nf := numCycles_mul_swap_eq_add_one (σ * α) hf hαne
  rw [← face_mul_swap hα] at nf
  have hr : EqvGen (mapStep σ α) a b :=
    EqvGen.trans _ _ _ (orbit_alpha a)
      (EqvGen.trans _ _ _ (orbit_of_sameCycle_face hf) (EqvGen.symm _ _ (orbit_alpha b)))
  have no := numOrbits_mul_swap_of_orbit hab hr
  unfold IsPlanarMap at hp ⊢
  omega

end GraphPuzzles.AK18
