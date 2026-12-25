module

public import GraphPuzzles.Planarity.Faces

@[expose] public section

/-!
# Adding an edge inside a face

Adding a new edge whose two ends are inserted at two corners of the same face of a planar map
keeps the map planar: the vertex count and the face count change by `0` and `+1`, the edge count
by `+1`.  This is the combinatorial form of drawing an edge through a face (Mohar–Thomassen,
*Graphs on Surfaces*, §3.2).  Corners are recorded by darts: the corner after the dart `c` at
its vertex lies on the face of `α c`.

We also add edges at isolated vertices, and conclude that `Θ₃` (two vertices, three parallel
edges) is planar.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

section SwapOrbits

variable {D : Type*} [DecidableEq D]

theorem mul_swap_mul_eq (σ α : Perm D) (a b : D) :
    σ * swap a b * α = σ * α * swap (α⁻¹ a) (α⁻¹ b) := by
  rw [mul_assoc, Equiv.swap_mul_eq_mul_swap, ← mul_assoc]

omit [DecidableEq D] in
theorem inv_apply_of_involutive {α : Perm D} (hα : ∀ x, α (α x) = x) (x : D) : α⁻¹ x = α x := by
  rw [Perm.inv_eq_iff_eq, hα]

/-- Merging two vertex cycles joins their orbits. -/
theorem orbit_mul_swap_iff [Finite D] {σ α : Perm D} {a b : D} (hab : ¬ σ.SameCycle a b)
    (x y : D) :
    EqvGen (mapStep (σ * swap a b) α) x y ↔ joinRel (EqvGen (mapStep σ α)) a b x y := by
  have hsc : (σ * swap a b).SameCycle a b :=
    (sameCycle_mul_swap_iff σ hab a b).mpr
      (Or.inr (Or.inl ⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩))
  have hab' : EqvGen (mapStep (σ * swap a b) α) a b := orbit_of_sameCycle_left hsc
  have hJ := joinRel_equivalence (EqvGen.equivalence (mapStep σ α)) a b
  constructor
  · intro h
    refine eqvGen_le_of_steps hJ (fun u v huv ↦ ?_) h
    rcases huv with rfl | rfl
    · by_cases hua : u = a
      · subst hua
        refine Or.inr (Or.inl ⟨EqvGen.refl _, ?_⟩)
        simp only [Perm.mul_apply, swap_apply_left]
        exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl rfl))
      by_cases hub : u = b
      · subst hub
        refine Or.inr (Or.inr ⟨EqvGen.refl _, ?_⟩)
        simp only [Perm.mul_apply, swap_apply_right]
        exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl rfl))
      · left
        rw [mul_swap_apply_of_ne σ hua hub]
        exact EqvGen.rel _ _ (Or.inl rfl)
    · exact Or.inl (EqvGen.rel _ _ (Or.inr rfl))
  · have hle : ∀ u v, EqvGen (mapStep σ α) u v → EqvGen (mapStep (σ * swap a b) α) u v := by
      intro u v h
      refine eqvGen_le_of_steps (EqvGen.equivalence _) (fun u v huv ↦ ?_) h
      rcases huv with rfl | rfl
      · by_cases hua : u = a
        · subst hua
          refine EqvGen.trans _ _ _ hab' (EqvGen.rel _ _ (Or.inl ?_))
          simp [Perm.mul_apply]
        by_cases hub : u = b
        · subst hub
          refine EqvGen.trans _ _ _ (EqvGen.symm _ _ hab') (EqvGen.rel _ _ (Or.inl ?_))
          simp [Perm.mul_apply]
        · exact EqvGen.rel _ _ (Or.inl (mul_swap_apply_of_ne σ hua hub).symm)
      · exact EqvGen.rel _ _ (Or.inr rfl)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hle _ _ h
    · exact EqvGen.trans _ _ _ (hle _ _ h1)
        (EqvGen.trans _ _ _ hab' (EqvGen.symm _ _ (hle _ _ h2)))
    · exact EqvGen.trans _ _ _ (hle _ _ h1)
        (EqvGen.trans _ _ _ (EqvGen.symm _ _ hab') (EqvGen.symm _ _ (hle _ _ h2)))

theorem numOrbits_mul_swap_of_orbit [Finite D] {σ α : Perm D} {a b : D}
    (hab : ¬ σ.SameCycle a b) (hr : EqvGen (mapStep σ α) a b) :
    numOrbits (σ * swap a b) α = numOrbits σ α := by
  unfold numOrbits
  congr 2
  ext u v
  change EqvGen _ u v ↔ EqvGen _ u v
  rw [orbit_mul_swap_iff hab]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h
    · exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ hr (EqvGen.symm _ _ h2))
    · exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ (EqvGen.symm _ _ hr) (EqvGen.symm _ _ h2))
  · exact Or.inl

theorem numOrbits_mul_swap_of_not_orbit [Finite D] {σ α : Perm D} {a b : D}
    (hab : ¬ σ.SameCycle a b) (hr : ¬ EqvGen (mapStep σ α) a b) :
    numOrbits σ α = numOrbits (σ * swap a b) α + 1 :=
  natCard_quotient_eq_add_one (orbitSetoid σ α) (orbitSetoid (σ * swap a b) α) a b
    (fun u v h ↦ (orbit_mul_swap_iff hab u v).mpr (Or.inl h))
    ((orbit_mul_swap_iff hab a b).mpr (Or.inr (Or.inl ⟨EqvGen.refl _, EqvGen.refl _⟩))) hr
    (fun u v h ↦ (orbit_mul_swap_iff hab u v).mp h)

/-- A function constant on the cycles of `σ` and taking the same value at `a` and `b` is constant
on the cycles of `σ * swap a b`. -/
theorem invariant_mul_swap {β : Type*} (σ : Perm D) {a b : D} (f : D → β)
    (hf : ∀ x, f (σ x) = f x) (hab : f a = f b) (x : D) : f ((σ * swap a b) x) = f x := by
  rw [Perm.mul_apply, hf]
  rcases eq_or_ne x a with rfl | hxa
  · rw [swap_apply_left, hab]
  rcases eq_or_ne x b with rfl | hxb
  · rw [swap_apply_right, hab]
  · rw [swap_apply_of_ne_of_ne hxa hxb]

end SwapOrbits

/-! ### Small maps and disjoint unions -/

section Small

variable {D : Type*}

/-- A single edge with two ends of degree one is a planar map. -/
theorem isPlanarMap_two {T : Type*} [Finite T] (τ : Perm T) (t₀ t₁ : T) (hne : t₀ ≠ t₁)
    (hall : ∀ t, t = t₀ ∨ t = t₁) (hτ : τ t₀ = t₁) : IsPlanarMap 1 τ := by
  have h01 : τ.SameCycle t₀ t₁ := ⟨1, by simp [hτ]⟩
  have hsc : ∀ x y, τ.SameCycle x y := by
    intro x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact h01
    · exact h01.symm
    · exact Perm.SameCycle.refl _ _
  have hc : numCycles τ = 1 := by
    unfold numCycles
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (hsc x y)⟩,
      ⟨Quotient.mk _ t₀⟩⟩
  have hT : Nat.card T = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨t₀, t₁, hne, ?_⟩
    ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact hall t
  unfold IsPlanarMap
  rw [numCycles_one, one_mul, numOrbits_one, hc, hT]

/-- A single loop at a vertex of degree two is a planar map. -/
theorem isPlanarMap_loop {T : Type*} [Finite T] (τ : Perm T) (t₀ t₁ : T) (hne : t₀ ≠ t₁)
    (hall : ∀ t, t = t₀ ∨ t = t₁) (hτ : τ t₀ = t₁) : IsPlanarMap τ τ := by
  have hτ₁ : τ t₁ = t₀ := by
    rcases hall (τ t₁) with h | h
    · exact h
    · exact absurd (τ.injective (hτ.trans h.symm)) hne
  have hsq : τ * τ = 1 := by
    ext t
    rcases hall t with rfl | rfl <;> simp [Perm.mul_apply, hτ, hτ₁]
  have h01 : τ.SameCycle t₀ t₁ := ⟨1, by simp [hτ]⟩
  have hsc : ∀ x y, τ.SameCycle x y := by
    intro x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact h01
    · exact h01.symm
    · exact Perm.SameCycle.refl _ _
  have hc : numCycles τ = 1 := by
    unfold numCycles
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (hsc x y)⟩,
      ⟨Quotient.mk _ t₀⟩⟩
  have ho : numOrbits τ τ = 1 := by
    unfold numOrbits
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
      Quotient.sound (orbit_of_sameCycle_left (hsc x y))⟩, ⟨Quotient.mk _ t₀⟩⟩
  have hT : Nat.card T = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨t₀, t₁, hne, ?_⟩
    ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact hall t
  unfold IsPlanarMap
  rw [hsq, numCycles_one, hc, ho, hT]

theorem sameCycle_sumCongr_iff {D₁ D₂ : Type*} [Finite D₁] [Finite D₂] (σ₁ : Perm D₁)
    (σ₂ : Perm D₂) (x y : D₁ ⊕ D₂) :
    (Perm.sumCongr σ₁ σ₂).SameCycle x y ↔ Sum.LiftRel σ₁.SameCycle σ₂.SameCycle x y := by
  constructor
  · intro h
    refine SameCycle.of_steps (R := Sum.LiftRel σ₁.SameCycle σ₂.SameCycle) ⟨?_, ?_, ?_⟩ ?_ h
    · rintro (a | a)
      · exact Sum.LiftRel.inl (Perm.SameCycle.refl _ _)
      · exact Sum.LiftRel.inr (Perm.SameCycle.refl _ _)
    · rintro _ _ (h | h)
      · exact Sum.LiftRel.inl h.symm
      · exact Sum.LiftRel.inr h.symm
    · rintro _ _ _ (h1 | h1) h2
      · cases h2 with | inl h2 => exact Sum.LiftRel.inl (h1.trans h2)
      · cases h2 with | inr h2 => exact Sum.LiftRel.inr (h1.trans h2)
    · rintro (a | a)
      · exact Sum.LiftRel.inl ⟨1, by simp⟩
      · exact Sum.LiftRel.inr ⟨1, by simp⟩
  · rintro (h | h)
    · exact SameCycle.of_steps (R := fun a b ↦ (Perm.sumCongr σ₁ σ₂).SameCycle (.inl a) (.inl b))
        ⟨fun _ ↦ Perm.SameCycle.refl _ _, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
        (fun a ↦ ⟨1, by simp⟩) h
    · exact SameCycle.of_steps (R := fun a b ↦ (Perm.sumCongr σ₁ σ₂).SameCycle (.inr a) (.inr b))
        ⟨fun _ ↦ Perm.SameCycle.refl _ _, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
        (fun a ↦ ⟨1, by simp⟩) h

/-- The disjoint union of two maps is planar iff both are. -/
theorem isPlanarMap_sumCongr {D₁ D₂ : Type*} [Fintype D₁] [Fintype D₂] [DecidableEq D₁]
    [DecidableEq D₂] {σ₁ α₁ : Perm D₁} {σ₂ α₂ : Perm D₂} (hα₁ : ∀ x, α₁ (α₁ x) = x)
    (hα₂ : ∀ x, α₂ (α₂ x) = x) :
    IsPlanarMap (Perm.sumCongr σ₁ σ₂) (Perm.sumCongr α₁ α₂) ↔
      IsPlanarMap σ₁ α₁ ∧ IsPlanarMap σ₂ α₂ := by
  let S : D₁ ⊕ D₂ → Prop := fun x ↦ x.isLeft = true
  have hσ : ∀ x, S (Perm.sumCongr σ₁ σ₂ x) ↔ S x := by rintro (x | x) <;> simp [S]
  have hα : ∀ x, S (Perm.sumCongr α₁ α₂ x) ↔ S x := by rintro (x | x) <;> simp [S]
  have hαα : ∀ x, Perm.sumCongr α₁ α₂ (Perm.sumCongr α₁ α₂ x) = x := by
    rintro (x | x) <;> simp [hα₁, hα₂]
  rw [isPlanarMap_iff_restrict S hαα hσ hα]
  let e₁ : D₁ ≃ {x : D₁ ⊕ D₂ // S x} :=
    { toFun := fun d ↦ ⟨Sum.inl d, rfl⟩
      invFun := fun x ↦ Sum.getLeft x.1 x.2
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨(d | d), h⟩
        · rfl
        · simp [S] at h }
  let e₂ : D₂ ≃ {x : D₁ ⊕ D₂ // ¬ S x} :=
    { toFun := fun d ↦ ⟨Sum.inr d, by simp [S]⟩
      invFun := fun x ↦ Sum.getRight x.1 (by
        rcases x with ⟨(d | d), h⟩
        · simp [S] at h
        · rfl)
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨(d | d), h⟩
        · simp [S] at h
        · rfl }
  have k1 : ∀ τ₁ : Perm D₁, ∀ τ₂ : Perm D₂, ∀ hτ : (∀ x, S (Perm.sumCongr τ₁ τ₂ x) ↔ S x),
      (Perm.sumCongr τ₁ τ₂).subtypePerm hτ = e₁.permCongr τ₁ := by
    intro τ₁ τ₂ hτ
    refine Equiv.ext ?_
    rintro ⟨(d | d), h⟩
    · rfl
    · simp [S] at h
  have k2 : ∀ τ₁ : Perm D₁, ∀ τ₂ : Perm D₂, ∀ hτ : (∀ x, ¬ S (Perm.sumCongr τ₁ τ₂ x) ↔ ¬ S x),
      (Perm.sumCongr τ₁ τ₂).subtypePerm (p := fun x ↦ ¬ S x) hτ = e₂.permCongr τ₂ := by
    intro τ₁ τ₂ hτ
    refine Equiv.ext ?_
    rintro ⟨(d | d), h⟩
    · simp [S] at h
    · rfl
  rw [k1, k1, k2, k2, isPlanarMap_permCongr_iff, isPlanarMap_permCongr_iff]

end Small

/-! ### Inserting an edge in a map -/

section MapInsert

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Edge insertion.** Let `(σ, α)` be a planar map in which `p, q` form an isolated edge.
Inserting `p` after `c₁` and `q` after `c₂` in the vertex rotation, where the corners after `c₁`
and after `c₂` lie on a common face, gives a planar map. -/
theorem isPlanarMap_insert {σ α : Perm D} (hα : ∀ x, α (α x) = x) (hp : IsPlanarMap σ α)
    {p q c₁ c₂ : D} (hpq : p ≠ q) (hαp : α p = q) (hσp : σ p = p) (hσq : σ q = q)
    (hc₁ : c₁ ≠ p ∧ c₁ ≠ q) (hc₂ : c₂ ≠ p ∧ c₂ ≠ q) (hc : (σ * α).SameCycle (α c₁) (α c₂)) :
    IsPlanarMap (σ * swap c₁ p * swap c₂ q) α := by
  have hαq : α q = p := by rw [← hαp, hα]
  let S : D → Prop := fun x ↦ x = p ∨ x = q
  have hσS : ∀ x, S (σ x) ↔ S x := by
    intro x
    simp only [S]
    constructor
    · rintro (h | h)
      · left; exact σ.injective (h.trans hσp.symm)
      · right; exact σ.injective (h.trans hσq.symm)
    · rintro (rfl | rfl)
      · exact Or.inl hσp
      · exact Or.inr hσq
  have hαS : ∀ x, S (α x) ↔ S x := by
    intro x
    simp only [S]
    constructor
    · rintro (h | h)
      · right; rw [← hα x, h, hαp]
      · left; rw [← hα x, h, hαq]
    · rintro (rfl | rfl)
      · exact Or.inr hαp
      · exact Or.inl hαq
  have hφS : ∀ x, S ((σ * α) x) ↔ S x := fun x ↦ (hσS (α x)).trans (hαS x)
  set σ₁ := σ * swap c₁ p with hσ₁
  have eφ₁ : σ₁ * α = σ * α * swap (α c₁) q := by
    rw [hσ₁, mul_swap_mul_eq, inv_apply_of_involutive hα, inv_apply_of_involutive hα, hαp]
  have eφ₂ : σ₁ * swap c₂ q * α = σ₁ * α * swap (α c₂) p := by
    rw [mul_swap_mul_eq, inv_apply_of_involutive hα, inv_apply_of_involutive hα, hαq]
  -- first insertion: merges a vertex, a face and a component
  have h1 : ¬ σ.SameCycle c₁ p := fun h ↦ hc₁.1 (sameCycle_of_fixed hσp h)
  have nc1 := numCycles_eq_numCycles_mul_swap_add_one σ h1
  have h2 : ¬ (σ * α).SameCycle (α c₁) q := by
    intro h
    have := (sameCycle_closed S hφS h).mpr (Or.inr rfl)
    rcases (hαS c₁).mp this with h' | h'
    · exact hc₁.1 h'
    · exact hc₁.2 h'
  have nf1 := numCycles_eq_numCycles_mul_swap_add_one (σ * α) h2
  have h3 : ¬ EqvGen (mapStep σ α) c₁ p := by
    intro h
    rcases (orbit_closed S hσS hαS h).mpr (Or.inl rfl) with h' | h'
    · exact hc₁.1 h'
    · exact hc₁.2 h'
  have no1 := numOrbits_mul_swap_of_not_orbit h1 h3
  -- second insertion: merges a vertex, splits a face
  have hσ₁q : σ₁ q = q := by
    rw [hσ₁, Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hc₁.2) (Ne.symm hpq), hσq]
  have h4 : ¬ σ₁.SameCycle c₂ q := fun h ↦ hc₂.2 (sameCycle_of_fixed hσ₁q h)
  have nc2 := numCycles_eq_numCycles_mul_swap_add_one σ₁ h4
  have h5 : (σ₁ * α).SameCycle (α c₂) p := by
    rw [eφ₁, sameCycle_mul_swap_iff (σ * α) h2]
    exact Or.inr (Or.inl ⟨hc.symm, ⟨1, by simp [Perm.mul_apply, hαp, hσq]⟩⟩)
  have h6 : α c₂ ≠ p := by
    intro h
    apply hc₂.2
    rw [← hα c₂, h, hαp]
  have nf2 := numCycles_mul_swap_eq_add_one (σ₁ * α) h5 h6
  have h7 : EqvGen (mapStep σ₁ α) c₂ q := by
    have hc12 : EqvGen (mapStep σ α) c₂ c₁ := by
      have := orbit_of_sameCycle_face (α := α) hc.symm
      exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr rfl))
        (EqvGen.trans _ _ _ this (EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr rfl))))
    have hc12' := (orbit_mul_swap_iff (α := α) h1 c₂ c₁).mpr (Or.inl hc12)
    have hc1p : EqvGen (mapStep σ₁ α) c₁ p :=
      EqvGen.rel _ _ (Or.inl (by rw [hσ₁, Perm.mul_apply, swap_apply_left, hσp]))
    have hpq' : EqvGen (mapStep σ₁ α) p q := EqvGen.rel _ _ (Or.inr hαp.symm)
    exact EqvGen.trans _ _ _ hc12' (EqvGen.trans _ _ _ hc1p hpq')
  have no2 := numOrbits_mul_swap_of_orbit h4 h7
  have e1 : numCycles (σ₁ * α) = numCycles (σ * α * swap (α c₁) q) := by rw [eφ₁]
  have e2 : numCycles σ₁ = numCycles (σ * swap c₁ p) := rfl
  have e3 : numOrbits σ₁ α = numOrbits (σ * swap c₁ p) α := rfl
  unfold IsPlanarMap at hp ⊢
  rw [eφ₂, nf2, no2]
  omega

/-- Inserting one end of an isolated edge after `c₁`: the other end keeps its own vertex. -/
theorem isPlanarMap_insert_one {σ α : Perm D} (hα : ∀ x, α (α x) = x) (hp : IsPlanarMap σ α)
    {p q c₁ : D} (hαp : α p = q) (hσp : σ p = p) (hσq : σ q = q) (hc₁ : c₁ ≠ p ∧ c₁ ≠ q) :
    IsPlanarMap (σ * swap c₁ p) α := by
  have hαq : α q = p := by rw [← hαp, hα]
  let S : D → Prop := fun x ↦ x = p ∨ x = q
  have hσS : ∀ x, S (σ x) ↔ S x := by
    intro x
    simp only [S]
    constructor
    · rintro (h | h)
      · left; exact σ.injective (h.trans hσp.symm)
      · right; exact σ.injective (h.trans hσq.symm)
    · rintro (rfl | rfl)
      · exact Or.inl hσp
      · exact Or.inr hσq
  have hαS : ∀ x, S (α x) ↔ S x := by
    intro x
    simp only [S]
    constructor
    · rintro (h | h)
      · right; rw [← hα x, h, hαp]
      · left; rw [← hα x, h, hαq]
    · rintro (rfl | rfl)
      · exact Or.inr hαp
      · exact Or.inl hαq
  have hφS : ∀ x, S ((σ * α) x) ↔ S x := fun x ↦ (hσS (α x)).trans (hαS x)
  have eφ₁ : σ * swap c₁ p * α = σ * α * swap (α c₁) q := by
    rw [mul_swap_mul_eq, inv_apply_of_involutive hα, inv_apply_of_involutive hα, hαp]
  have h1 : ¬ σ.SameCycle c₁ p := fun h ↦ hc₁.1 (sameCycle_of_fixed hσp h)
  have nc1 := numCycles_eq_numCycles_mul_swap_add_one σ h1
  have h2 : ¬ (σ * α).SameCycle (α c₁) q := by
    intro h
    have := (sameCycle_closed S hφS h).mpr (Or.inr rfl)
    rcases (hαS c₁).mp this with h' | h'
    · exact hc₁.1 h'
    · exact hc₁.2 h'
  have nf1 := numCycles_eq_numCycles_mul_swap_add_one (σ * α) h2
  have h3 : ¬ EqvGen (mapStep σ α) c₁ p := by
    intro h
    rcases (orbit_closed S hσS hαS h).mpr (Or.inl rfl) with h' | h'
    · exact hc₁.1 h'
    · exact hc₁.2 h'
  have no1 := numOrbits_mul_swap_of_not_orbit h1 h3
  unfold IsPlanarMap at hp ⊢
  rw [eφ₁]
  omega

end MapInsert

/-! ### Adding an edge to a multigraph -/

section GraphInsert

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Adding a new edge `none` from `u` to `w`. -/
def addEdge (G : LoopMultigraph V E) (u w : V) : LoopMultigraph V (Option E) :=
  ⟨fun e i ↦ e.elim (if i = 0 then u else w) fun e ↦ G.endAt e i⟩

/-- Half-edges of `addEdge`: the old ones, and the two ends of the new edge. -/
def optionHalfEdgeEquiv (E : Type*) : HalfEdge (Option E) ≃ HalfEdge E ⊕ Fin 2 where
  toFun h := h.1.elim (Sum.inr h.2) fun e ↦ Sum.inl (e, h.2)
  invFun x := x.elim (fun h ↦ (some h.1, h.2)) fun i ↦ (none, i)
  left_inv := by rintro ⟨(_ | e), i⟩ <;> rfl
  right_inv := by rintro (⟨e, i⟩ | i) <;> rfl

/-- The vertex of a dart of `addEdge G u w`, read on `HalfEdge E ⊕ Fin 2`. -/
def addVertex (G : LoopMultigraph V E) (u w : V) : HalfEdge E ⊕ Fin 2 → V :=
  Sum.elim G.vertex fun i ↦ if i = 0 then u else w

theorem vertex_addEdge (G : LoopMultigraph V E) (u w : V) (h : HalfEdge (Option E)) :
    (addEdge G u w).vertex h = addVertex G u w (optionHalfEdgeEquiv E h) := by
  rcases h with ⟨(_ | e), i⟩ <;> rfl

/-- The end reversal on `HalfEdge E ⊕ Fin 2`. -/
def flipSum (E : Type*) : Perm (HalfEdge E ⊕ Fin 2) := Perm.sumCongr (endFlip E) (swap 0 1)

theorem flipSum_flipSum (x : HalfEdge E ⊕ Fin 2) : flipSum E (flipSum E x) = x := by
  rcases x with h | i
  · simp [flipSum]
  · simp [flipSum]

theorem optionHalfEdgeEquiv_endFlip (h : HalfEdge (Option E)) :
    optionHalfEdgeEquiv E (endFlip (Option E) h) = flipSum E (optionHalfEdgeEquiv E h) := by
  rcases h with ⟨(_ | e), i⟩
  · fin_cases i <;> rfl
  · rfl

/-- A rotation on `HalfEdge E ⊕ Fin 2` that is constant on vertices, transitive at each vertex
and planar gives a planar `addEdge`. -/
theorem isPlanar_addEdge_of_map (G : LoopMultigraph V E) (u w : V)
    (σ : Perm (HalfEdge E ⊕ Fin 2)) (hp : IsPlanarMap σ (flipSum E))
    (hvert : ∀ x, addVertex G u w (σ x) = addVertex G u w x)
    (hcyc : ∀ x y, addVertex G u w x = addVertex G u w y → σ.SameCycle x y) :
    IsPlanar (addEdge G u w) := by
  refine isPlanar_of_map (addEdge G u w) σ (flipSum E) hp (optionHalfEdgeEquiv E)
    optionHalfEdgeEquiv_endFlip (fun h ↦ ?_) (fun h h' hh ↦ ?_)
  · rw [vertex_addEdge, Equiv.apply_symm_apply, hvert, ← vertex_addEdge]
  · rw [vertex_addEdge, vertex_addEdge] at hh
    exact hcyc _ _ hh

variable {G : LoopMultigraph V E}

/-- The rotation of `G` with the two new darts fixed. -/
def RotationSystem.liftRot (ρ : RotationSystem G) : Perm (HalfEdge E ⊕ Fin 2) :=
  Perm.sumCongr ρ.rot 1

theorem RotationSystem.isPlanarMap_liftRot (ρ : RotationSystem G)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) : IsPlanarMap ρ.liftRot (flipSum E) :=
  (isPlanarMap_sumCongr endFlip_endFlip (fun i ↦ by fin_cases i <;> rfl)).mpr
    ⟨hρ, isPlanarMap_two _ 0 1 (by decide) (fun i ↦ by fin_cases i <;> simp) rfl⟩

theorem RotationSystem.addVertex_liftRot (ρ : RotationSystem G) (u w : V)
    (x : HalfEdge E ⊕ Fin 2) : addVertex G u w (ρ.liftRot x) = addVertex G u w x := by
  rcases x with h | i
  · exact ρ.vertex_rot h
  · rfl

theorem RotationSystem.liftRot_inr (ρ : RotationSystem G) (i : Fin 2) :
    ρ.liftRot (Sum.inr i) = Sum.inr i := rfl

theorem RotationSystem.sameCycle_liftRot_inl (ρ : RotationSystem G) {a b : HalfEdge E}
    (h : G.vertex a = G.vertex b) : ρ.liftRot.SameCycle (Sum.inl a) (Sum.inl b) :=
  (sameCycle_sumCongr_iff _ _ _ _).mpr (Sum.LiftRel.inl (ρ.sameCycle a b h))

theorem RotationSystem.not_sameCycle_liftRot (ρ : RotationSystem G) (a : HalfEdge E)
    (i : Fin 2) : ¬ ρ.liftRot.SameCycle (Sum.inl a) (Sum.inr i) := by
  intro h
  have := (sameCycle_sumCongr_iff _ _ _ _).mp h
  cases this

/-- **Drawing an edge through a face.** If the corners after the darts `c₁` and `c₂` of a planar
rotation system lie on a common face, the multigraph with a new edge between their vertices is
planar. -/
theorem RotationSystem.isPlanar_addEdge (ρ : RotationSystem G)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) (c₁ c₂ : HalfEdge E)
    (hc : (ρ.rot * endFlip E).SameCycle (endFlip E c₁) (endFlip E c₂)) :
    IsPlanar (addEdge G (G.vertex c₁) (G.vertex c₂)) := by
  set u := G.vertex c₁
  set w := G.vertex c₂
  set σ₀ := ρ.liftRot
  set σ₁ := σ₀ * swap (Sum.inl c₁) (Sum.inr 0)
  set σ₂ := σ₁ * swap (Sum.inl c₂) (Sum.inr 1)
  have hp : IsPlanarMap σ₂ (flipSum E) := by
    refine isPlanarMap_insert flipSum_flipSum (ρ.isPlanarMap_liftRot hρ) (by simp) rfl rfl rfl
      (by simp) (by simp) ?_
    have : σ₀ * flipSum E = Perm.sumCongr (ρ.rot * endFlip E) (1 * swap 0 1) := by
      simp [σ₀, RotationSystem.liftRot, flipSum, Perm.sumCongr_mul]
    rw [this, sameCycle_sumCongr_iff]
    exact Sum.LiftRel.inl hc
  have hv₀ := ρ.addVertex_liftRot u w
  have hv₁ := invariant_mul_swap σ₀ (addVertex G u w) hv₀ (a := Sum.inl c₁) (b := Sum.inr 0) rfl
  have hv₂ := invariant_mul_swap σ₁ (addVertex G u w) hv₁ (a := Sum.inl c₂) (b := Sum.inr 1) rfl
  have n₁ : ¬ σ₀.SameCycle (Sum.inl c₁) (Sum.inr 0) := ρ.not_sameCycle_liftRot c₁ 0
  have hσ₁ : σ₁ (Sum.inr 1) = Sum.inr 1 := by
    simp [σ₁, σ₀, Perm.mul_apply, swap_apply_of_ne_of_ne, RotationSystem.liftRot]
  have n₂ : ¬ σ₁.SameCycle (Sum.inl c₂) (Sum.inr 1) := fun h ↦ by
    have := sameCycle_of_fixed hσ₁ h
    cases this
  have up₁ : ∀ x y, σ₀.SameCycle x y → σ₁.SameCycle x y := fun x y h ↦
    (sameCycle_mul_swap_iff σ₀ n₁ x y).mpr (Or.inl h)
  have up₂ : ∀ x y, σ₁.SameCycle x y → σ₂.SameCycle x y := fun x y h ↦
    (sameCycle_mul_swap_iff σ₁ n₂ x y).mpr (Or.inl h)
  have anchor : ∀ x, ∃ a : HalfEdge E, addVertex G u w x = G.vertex a ∧ σ₂.SameCycle x (.inl a) := by
    rintro (a | i)
    · exact ⟨a, rfl, Perm.SameCycle.refl _ _⟩
    · fin_cases i
      · refine ⟨c₁, rfl, up₂ _ _ ((sameCycle_mul_swap_iff σ₀ n₁ _ _).mpr
          (Or.inr (Or.inr ⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩)))⟩
      · exact ⟨c₂, rfl, (sameCycle_mul_swap_iff σ₁ n₂ _ _).mpr
          (Or.inr (Or.inr ⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩))⟩
  refine isPlanar_addEdge_of_map G u w σ₂ hp hv₂ (fun x y hxy ↦ ?_)
  obtain ⟨a, ha, hxa⟩ := anchor x
  obtain ⟨b, hb, hyb⟩ := anchor y
  have hab : σ₂.SameCycle (.inl a) (.inl b) :=
    up₂ _ _ (up₁ _ _ (ρ.sameCycle_liftRot_inl (ha.symm.trans (hxy.trans hb))))
  exact hxa.trans (hab.trans hyb.symm)

/-- **Adding an edge to an isolated vertex.** -/
theorem RotationSystem.isPlanar_addEdge_isolated (ρ : RotationSystem G)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) (c₁ : HalfEdge E) (w : V) (hw : IsIsolated G w) :
    IsPlanar (addEdge G (G.vertex c₁) w) := by
  set u := G.vertex c₁
  set σ₀ := ρ.liftRot
  set σ₁ := σ₀ * swap (Sum.inl c₁) (Sum.inr 0)
  have hp : IsPlanarMap σ₁ (flipSum E) :=
    isPlanarMap_insert_one (p := Sum.inr 0) (q := Sum.inr 1) flipSum_flipSum
      (ρ.isPlanarMap_liftRot hρ) rfl rfl rfl (by simp)
  have hv₀ := ρ.addVertex_liftRot u w
  have hv₁ := invariant_mul_swap σ₀ (addVertex G u w) hv₀ (a := Sum.inl c₁) (b := Sum.inr 0) rfl
  have n₁ : ¬ σ₀.SameCycle (Sum.inl c₁) (Sum.inr 0) := ρ.not_sameCycle_liftRot c₁ 0
  have up₁ : ∀ x y, σ₀.SameCycle x y → σ₁.SameCycle x y := fun x y h ↦
    (sameCycle_mul_swap_iff σ₀ n₁ x y).mpr (Or.inl h)
  have huw : u ≠ w := fun h ↦ hw c₁ h
  have atw : ∀ x, addVertex G u w x = w → x = Sum.inr 1 := by
    rintro (a | i) hx
    · exact absurd hx (hw a)
    · fin_cases i
      · exact absurd hx huw
      · rfl
  have anchor : ∀ x, addVertex G u w x ≠ w →
      ∃ a : HalfEdge E, addVertex G u w x = G.vertex a ∧ σ₁.SameCycle x (.inl a) := by
    rintro (a | i) hx
    · exact ⟨a, rfl, Perm.SameCycle.refl _ _⟩
    · fin_cases i
      · exact ⟨c₁, rfl, (sameCycle_mul_swap_iff σ₀ n₁ _ _).mpr
          (Or.inr (Or.inr ⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩))⟩
      · exact absurd rfl hx
  refine isPlanar_addEdge_of_map G u w σ₁ hp hv₁ (fun x y hxy ↦ ?_)
  by_cases hx : addVertex G u w x = w
  · rw [atw x hx, atw y (hxy ▸ hx)]
  · obtain ⟨a, ha, hxa⟩ := anchor x hx
    obtain ⟨b, hb, hyb⟩ := anchor y (hxy ▸ hx)
    have hab : σ₁.SameCycle (.inl a) (.inl b) :=
      up₁ _ _ (ρ.sameCycle_liftRot_inl (ha.symm.trans (hxy.trans hb)))
    exact hxa.trans (hab.trans hyb.symm)

/-- **Adding an edge between two isolated vertices.** -/
theorem RotationSystem.isPlanar_addEdge_isolated_isolated (ρ : RotationSystem G)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) {u w : V} (hu : IsIsolated G u) (hw : IsIsolated G w)
    (huw : u ≠ w) : IsPlanar (addEdge G u w) := by
  refine isPlanar_addEdge_of_map G u w ρ.liftRot (ρ.isPlanarMap_liftRot hρ)
    (ρ.addVertex_liftRot u w) (fun x y hxy ↦ ?_)
  rcases x with a | i <;> rcases y with b | j
  · exact ρ.sameCycle_liftRot_inl hxy
  · fin_cases j
    · exact absurd hxy (hu a)
    · exact absurd hxy (hw a)
  · fin_cases i
    · exact absurd hxy.symm (hu b)
    · exact absurd hxy.symm (hw b)
  · fin_cases i <;> fin_cases j
    · exact Perm.SameCycle.refl _ _
    · exact absurd hxy huw
    · exact absurd hxy.symm huw
    · exact Perm.SameCycle.refl _ _

/-- **Adding a parallel edge** keeps planarity. -/
theorem IsPlanar.addEdge_parallel (hG : IsPlanar G) (e : E) :
    IsPlanar (addEdge G (G.endAt e 0) (G.endAt e 1)) := by
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hG
  have hv : G.vertex (ρ.rot⁻¹ (e, 1)) = G.endAt e 1 := by
    have := ρ.vertex_rot (ρ.rot⁻¹ (e, 1))
    simp only [Perm.coe_inv, Equiv.apply_symm_apply] at this
    exact this.symm
  have key := ρ.isPlanar_addEdge hρ (e, 0) (ρ.rot⁻¹ (e, 1)) (by
    refine Perm.SameCycle.symm ⟨1, ?_⟩
    simp [Perm.mul_apply, endFlip_apply])
  rw [hv] at key
  exact key

/-- **Adding a loop** keeps planarity. -/
theorem IsPlanar.addEdge_loop (hG : IsPlanar G) (v : V) : IsPlanar (addEdge G v v) := by
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hG
  by_cases hv : IsIsolated G v
  · -- a loop at an isolated vertex
    have hsw : ρ.liftRot * swap (Sum.inr 0) (Sum.inr 1) = Perm.sumCongr ρ.rot (swap 0 1) := by
      ext x
      rcases x with h | i
      · simp [RotationSystem.liftRot, Perm.mul_apply, swap_apply_of_ne_of_ne]
      · fin_cases i <;> simp [RotationSystem.liftRot, Perm.mul_apply]
    have n₁ : ¬ ρ.liftRot.SameCycle (Sum.inr 0) (Sum.inr 1) := fun h ↦ by
      have := sameCycle_of_fixed (ρ.liftRot_inr 1) h
      cases this
    refine isPlanar_addEdge_of_map G v v (ρ.liftRot * swap (Sum.inr 0) (Sum.inr 1)) ?_ ?_ ?_
    · rw [hsw]
      exact (isPlanarMap_sumCongr endFlip_endFlip (fun i ↦ by fin_cases i <;> rfl)).mpr
        ⟨hρ, isPlanarMap_loop _ 0 1 (by decide) (fun i ↦ by fin_cases i <;> simp) rfl⟩
    · exact invariant_mul_swap _ _ (ρ.addVertex_liftRot v v) rfl
    · intro x y hxy
      have hJ : ρ.liftRot.SameCycle (Sum.inr 0) (Sum.inr 0) := Perm.SameCycle.refl _ _
      have j01 : (ρ.liftRot * swap (Sum.inr 0) (Sum.inr 1)).SameCycle (Sum.inr 0) (Sum.inr 1) :=
        (sameCycle_mul_swap_iff _ n₁ _ _).mpr (Or.inr (Or.inl ⟨hJ, Perm.SameCycle.refl _ _⟩))
      rcases x with a | i <;> rcases y with b | j
      · exact (sameCycle_mul_swap_iff _ n₁ _ _).mpr (Or.inl (ρ.sameCycle_liftRot_inl hxy))
      · exact absurd hxy (by fin_cases j <;> exact hv a)
      · exact absurd hxy.symm (by fin_cases i <;> exact hv b)
      · fin_cases i <;> fin_cases j
        · exact Perm.SameCycle.refl _ _
        · exact j01
        · exact j01.symm
        · exact Perm.SameCycle.refl _ _
  · simp only [IsIsolated, not_forall, not_not] at hv
    obtain ⟨c, rfl⟩ := hv
    exact ρ.isPlanar_addEdge hρ c c (Perm.SameCycle.refl _ _)

/-- **Adding an edge to an isolated vertex** keeps planarity. -/
theorem IsPlanar.addEdge_isolated (hG : IsPlanar G) (u : V) {w : V} (hw : IsIsolated G w) :
    IsPlanar (addEdge G u w) := by
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hG
  by_cases hu : IsIsolated G u
  · by_cases huw : u = w
    · subst huw
      exact hG.addEdge_loop u
    · exact ρ.isPlanar_addEdge_isolated_isolated hρ hu hw huw
  · simp only [IsIsolated, not_forall, not_not] at hu
    obtain ⟨c, rfl⟩ := hu
    exact ρ.isPlanar_addEdge_isolated hρ c w hw

end GraphInsert

/-! ### `Θ₃` -/

/-- `Θ₃`: two vertices joined by three parallel edges. -/
def Theta3 : LoopMultigraph (Fin 2) (Fin 3) := ⟨fun _ i ↦ i⟩

/-- **`Θ₃` is planar.** -/
theorem isPlanar_Theta3 : IsPlanar Theta3 := by
  let G₀ : LoopMultigraph (Fin 2) Empty := ⟨fun e _ ↦ e.elim⟩
  let G₁ := addEdge G₀ 0 1
  let G₂ := addEdge G₁ (G₁.endAt none 0) (G₁.endAt none 1)
  let G₃ := addEdge G₂ (G₂.endAt none 0) (G₂.endAt none 1)
  have h₁ : IsPlanar G₁ := (isPlanar_of_isEmpty G₀).addEdge_isolated 0 (fun h ↦ h.1.elim)
  have h₃ : IsPlanar G₃ := (h₁.addEdge_parallel none).addEdge_parallel none
  let ε : Option (Option (Option Empty)) ≃ Fin 3 :=
    { toFun := fun e ↦ match e with
        | none => 0
        | some none => 1
        | some (some none) => 2
        | some (some (some x)) => x.elim
      invFun := fun i ↦ match i with
        | 0 => none
        | 1 => some none
        | 2 => some (some none)
      left_inv := by
        rintro (_ | _ | _ | x)
        · rfl
        · rfl
        · rfl
        · exact x.elim
      right_inv := by decide }
  refine h₃.of_iso
    { vertexEquiv := Equiv.refl _
      edgeEquiv := ε
      endEquiv := fun _ ↦ Equiv.refl _
      map_endAt := ?_ }
  rintro (_ | _ | _ | x) i
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · exact x.elim

end GraphPuzzles.Planarity
