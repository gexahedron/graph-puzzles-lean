module

public import GraphPuzzles.Planarity.PermCycles
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic

@[expose] public section

/-!
# Combinatorial maps and the Euler inequality

A combinatorial map on a finite dart type `D` is a pair of permutations `(σ, α)`, where `α` is an
involution (the edge involution) and `σ` the vertex rotation.  The cycles of `σ` are the vertices,
those of `α` the edges, those of `σ * α` the faces, and the orbits of the group `⟨σ, α⟩` the
connected components.

The **Euler inequality** `#V + #F ≤ #E + 2·#C` (non-negativity of the genus, summed over the
components) is proved here by induction on the number of darts moved by `σ`: splicing one dart
out of its vertex cycle never increases the defect `#E + 2·#C - #V - #F`
(see Mohar–Thomassen, *Graphs on Surfaces*, §3.2, or Gonthier's hypermap genus).
-/

namespace GraphPuzzles.Planarity

open Equiv Relation

variable {D : Type*}

/-- One step of the map connectivity relation: along the rotation or along the edge involution. -/
def mapStep (σ α : Perm D) (x y : D) : Prop :=
  y = σ x ∨ y = α x

/-- The setoid of connected components of the map `(σ, α)`. -/
abbrev orbitSetoid (σ α : Perm D) : Setoid D := EqvGen.setoid (mapStep σ α)

/-- The number of connected components of the map `(σ, α)`. -/
noncomputable def numOrbits (σ α : Perm D) : ℕ :=
  Nat.card (Quotient (orbitSetoid σ α))

theorem orbit_rel_iff (σ α : Perm D) (x y : D) :
    (orbitSetoid σ α) x y ↔ EqvGen (mapStep σ α) x y := Iff.rfl

/-- An equivalence closure is contained in another one as soon as the generating steps are. -/
theorem eqvGen_of_steps {r p : D → D → Prop} (h : ∀ a b, r a b → EqvGen p a b) {x y : D}
    (hxy : EqvGen r x y) : EqvGen p x y := by
  induction hxy with
  | rel a b hab => exact h a b hab
  | refl => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ h1 h2 => exact EqvGen.trans _ _ _ h1 h2

/-- An equivalence relation containing the generating steps contains the equivalence closure. -/
theorem eqvGen_le_of_steps {r p : D → D → Prop} (hp : Equivalence p)
    (h : ∀ a b, r a b → p a b) {x y : D} (hxy : EqvGen r x y) : p x y := by
  induction hxy with
  | rel a b hab => exact h a b hab
  | refl a => exact hp.refl a
  | symm a b _ ih => exact hp.symm ih
  | trans a b c _ _ h1 h2 => exact hp.trans h1 h2

theorem orbit_of_sameCycle_left {σ α : Perm D} {x y : D} [Finite D] (h : σ.SameCycle x y) :
    EqvGen (mapStep σ α) x y :=
  SameCycle.of_steps (R := EqvGen (mapStep σ α)) (EqvGen.equivalence _)
    (fun _ ↦ EqvGen.rel _ _ (Or.inl rfl)) h

theorem orbit_of_sameCycle_right {σ α : Perm D} {x y : D} [Finite D] (h : α.SameCycle x y) :
    EqvGen (mapStep σ α) x y :=
  SameCycle.of_steps (R := EqvGen (mapStep σ α)) (EqvGen.equivalence _)
    (fun _ ↦ EqvGen.rel _ _ (Or.inr rfl)) h

/-- Faces lie inside components. -/
theorem orbit_of_sameCycle_face {σ α : Perm D} {x y : D} [Finite D]
    (h : (σ * α).SameCycle x y) : EqvGen (mapStep σ α) x y := by
  refine SameCycle.of_steps (R := EqvGen (mapStep σ α)) (EqvGen.equivalence _)
    (fun z ↦ ?_) h
  exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr rfl)) (EqvGen.rel _ _ (Or.inl rfl))

/-- Connected components are unchanged when the rotation is replaced by the face permutation. -/
theorem orbit_face_iff {σ α : Perm D} (hα : ∀ x, α (α x) = x) (x y : D) :
    EqvGen (mapStep (σ * α) α) x y ↔ EqvGen (mapStep σ α) x y := by
  constructor
  · refine eqvGen_of_steps fun a b hab ↦ ?_
    rcases hab with rfl | rfl
    · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr rfl)) (EqvGen.rel _ _ (Or.inl rfl))
    · exact EqvGen.rel _ _ (Or.inr rfl)
  · refine eqvGen_of_steps fun a b hab ↦ ?_
    rcases hab with rfl | rfl
    · refine EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr rfl)) (EqvGen.rel _ _ (Or.inl ?_))
      simp [Perm.mul_apply, hα]
    · exact EqvGen.rel _ _ (Or.inr rfl)

/-- The dual map `(σ * α, α)` has the same number of components. -/
theorem numOrbits_dual [Finite D] {σ α : Perm D} (hα : ∀ x, α (α x) = x) :
    numOrbits (σ * α) α = numOrbits σ α := by
  unfold numOrbits
  congr 2
  ext x y
  exact orbit_face_iff hα x y

/-- The face permutation of the dual map is the original rotation. -/
theorem dual_face [Finite D] {σ α : Perm D} (hα : ∀ x, α (α x) = x) : σ * α * α = σ := by
  ext x
  simp [Perm.mul_apply, hα]

/-! ### Euler inequality -/

/-- Any involution has at least half as many cycles as points. -/
theorem natCard_le_two_mul_numCycles [Finite D] {α : Perm D} (hα : ∀ x, α (α x) = x) :
    Nat.card D ≤ 2 * numCycles α := by
  classical
  let := Fintype.ofFinite D
  let s := Perm.SameCycle.setoid α
  have hcls : ∀ x y, α.SameCycle x y → y = x ∨ y = α x := by
    intro x y h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · rw [h]; exact Or.inr rfl
      · rw [h, hα]; exact Or.inl rfl
  let f : D → Quotient s × Bool := fun x ↦
    (Quotient.mk s x, decide (x = (Quotient.mk s x).out))
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hxy' : α.SameCycle x y := Quotient.exact h1
    have hxo : α.SameCycle x (Quotient.mk s x).out :=
      Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
    rw [h1] at h2
    by_cases hx : x = (Quotient.mk s y).out
    · have hy : y = (Quotient.mk s y).out := by simpa [hx] using h2.symm
      rw [hx, ← hy]
    · have hy : y ≠ (Quotient.mk s y).out := by simpa [hx] using h2.symm
      rw [h1] at hxo
      have hyo : α.SameCycle y (Quotient.mk s y).out :=
        Quotient.exact (Quotient.out_eq (Quotient.mk s y)).symm
      -- both `x` and `y` are the partner of the representative
      rcases hcls _ _ hxo.symm with h | h
      · exact absurd h hx
      rcases hcls _ _ hyo.symm with h' | h'
      · exact absurd h' hy
      exact h.trans h'.symm
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  unfold numCycles
  simpa [mul_comm, s] using this

section Splice

variable [DecidableEq D]

/-- Splicing a dart `x` out of its vertex cycle: `x` becomes a fixed point. -/
def splice (σ : Perm D) (x : D) : Perm D := σ * swap x (σ⁻¹ x)

theorem splice_apply_self (σ : Perm D) (x : D) : splice σ x x = x := by
  simp [splice, Perm.mul_apply]

theorem splice_apply_prev (σ : Perm D) (x : D) : splice σ x (σ⁻¹ x) = σ x := by
  simp [splice, Perm.mul_apply]

theorem splice_apply_of_ne (σ : Perm D) {x z : D} (hzx : z ≠ x) (hzy : z ≠ σ⁻¹ x) :
    splice σ x z = σ z :=
  mul_swap_apply_of_ne σ hzx hzy

theorem support_splice_ssubset [Fintype D] (σ : Perm D) {x : D} (hx : σ x ≠ x) :
    (splice σ x).supportFinset ⊂ σ.supportFinset := by
  have hxy : x ≠ σ⁻¹ x := by
    intro h
    apply hx
    conv_lhs => rw [h]
    simp
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    rw [Perm.mem_supportFinset_iff] at hz ⊢
    by_cases hzx : z = x
    · subst hzx; exact absurd (splice_apply_self σ z) hz
    by_cases hzy : z = σ⁻¹ x
    · subst hzy
      intro h
      have : σ (σ⁻¹ x) = x := by simp
      rw [h] at this
      exact hxy this.symm
    · rwa [splice_apply_of_ne σ hzx hzy] at hz
  · intro h
    have hmem : x ∈ σ.supportFinset := Perm.mem_supportFinset_iff.mpr hx
    rw [← h, Perm.mem_supportFinset_iff] at hmem
    exact hmem (splice_apply_self σ x)

/-- Splicing splits the vertex cycle of a moved dart. -/
theorem numCycles_splice [Finite D] (σ : Perm D) {x : D} (hx : σ x ≠ x) :
    numCycles (splice σ x) = numCycles σ + 1 := by
  have hxy : x ≠ σ⁻¹ x := by
    intro h
    apply hx
    conv_lhs => rw [h]
    simp
  exact numCycles_mul_swap_eq_add_one σ
    ⟨-1, by simp [zpow_neg]⟩ hxy

/-- The face permutation after splicing. -/
theorem splice_mul (σ α : Perm D) (x : D) :
    splice σ x * α = σ * α * swap (α⁻¹ x) (α⁻¹ (σ⁻¹ x)) := by
  rw [splice, mul_assoc, Equiv.swap_mul_eq_mul_swap, ← mul_assoc]

theorem orbit_splice_le (σ α : Perm D) (x : D) {u v : D}
    (h : EqvGen (mapStep (splice σ x) α) u v) : EqvGen (mapStep σ α) u v := by
  refine eqvGen_of_steps (fun a b hab ↦ ?_) h
  rcases hab with rfl | rfl
  · by_cases hax : a = x
    · subst hax; rw [splice_apply_self]; exact EqvGen.refl _
    by_cases hay : a = σ⁻¹ x
    · subst hay
      rw [splice_apply_prev]
      refine EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl)) ?_
      simp only [Perm.coe_inv, Equiv.apply_symm_apply]
      exact EqvGen.rel _ _ (Or.inl rfl)
    · rw [splice_apply_of_ne σ hax hay]; exact EqvGen.rel _ _ (Or.inl rfl)
  · exact EqvGen.rel _ _ (Or.inr rfl)

theorem orbit_splice_join (σ α : Perm D) (x : D) {u v : D}
    (h : EqvGen (mapStep σ α) u v) :
    joinRel (EqvGen (mapStep (splice σ x) α)) x (σ x) u v := by
  have hJ := joinRel_equivalence (EqvGen.equivalence (mapStep (splice σ x) α)) x (σ x)
  have hT : ∀ a b, EqvGen (joinRel (EqvGen (mapStep (splice σ x) α)) x (σ x)) a b →
      joinRel (EqvGen (mapStep (splice σ x) α)) x (σ x) a b := by
    intro a b hab
    induction hab with
    | rel a b h => exact h
    | refl a => exact hJ.refl a
    | symm a b _ ih => exact hJ.symm ih
    | trans a b c _ _ h1 h2 => exact hJ.trans h1 h2
  refine hT _ _ (eqvGen_of_steps (fun a b hab ↦ EqvGen.rel _ _ ?_) h)
  rcases hab with rfl | rfl
  · by_cases hax : a = x
    · subst hax
      exact Or.inr (Or.inl ⟨EqvGen.refl _, EqvGen.refl _⟩)
    by_cases hay : a = σ⁻¹ x
    · subst hay
      simp only [Perm.coe_inv, Equiv.apply_symm_apply]
      refine Or.inr (Or.inr ⟨?_, EqvGen.refl _⟩)
      have := splice_apply_prev σ x
      exact EqvGen.rel _ _ (Or.inl this.symm)
    · left
      rw [← splice_apply_of_ne σ hax hay]
      exact EqvGen.rel _ _ (Or.inl rfl)
  · exact Or.inl (EqvGen.rel _ _ (Or.inr rfl))

/-- If the two corners opened by splicing `x` lie on different faces, splicing does not
disconnect the map. -/
theorem orbit_splice_of_not_sameCycle [Finite D] (σ α : Perm D) (x : D)
    (h : ¬ (σ * α).SameCycle (α⁻¹ x) (α⁻¹ (σ⁻¹ x))) :
    EqvGen (mapStep (splice σ x) α) x (σ x) := by
  have hφ := sameCycle_mul_swap_iff (σ * α) h
  have h1 : (σ * α * swap (α⁻¹ x) (α⁻¹ (σ⁻¹ x))).SameCycle (α⁻¹ x) (σ x) := by
    rw [hφ]
    left
    refine ⟨1, ?_⟩
    simp [Perm.mul_apply]
  have h2 : (σ * α * swap (α⁻¹ x) (α⁻¹ (σ⁻¹ x))).SameCycle (α⁻¹ x) x := by
    refine ⟨1, ?_⟩
    rw [← splice_mul]
    simp [Perm.mul_apply, splice_apply_self]
  rw [← splice_mul] at h1 h2
  exact orbit_of_sameCycle_face (h2.symm.trans h1)

/-- The number of components after splicing: unchanged or one more. -/
theorem numOrbits_splice_cases [Finite D] (σ α : Perm D) (x : D) :
    (EqvGen (mapStep (splice σ x) α) x (σ x) ∧ numOrbits (splice σ x) α = numOrbits σ α) ∨
      (¬ EqvGen (mapStep (splice σ x) α) x (σ x) ∧
        numOrbits (splice σ x) α = numOrbits σ α + 1) := by
  by_cases hx : EqvGen (mapStep (splice σ x) α) x (σ x)
  · left
    refine ⟨hx, ?_⟩
    unfold numOrbits
    congr 2
    ext u v
    constructor
    · exact orbit_splice_le σ α x
    · intro h
      have hJ := joinRel_equivalence (EqvGen.equivalence (mapStep (splice σ x) α)) x (σ x)
      rcases orbit_splice_join σ α x h with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h'
      · exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ hx (EqvGen.symm _ _ h2))
      · exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ (EqvGen.symm _ _ hx) (EqvGen.symm _ _ h2))
  · right
    refine ⟨hx, ?_⟩
    unfold numOrbits
    exact natCard_quotient_eq_add_one (orbitSetoid (splice σ x) α) (orbitSetoid σ α) x (σ x)
      (fun u v h ↦ orbit_splice_le σ α x h) (EqvGen.rel _ _ (Or.inl rfl)) hx
      (fun u v h ↦ orbit_splice_join σ α x h)

/-- **Splicing step.** The quantity `#V + #F - 2·#C` does not decrease when a moved dart is
spliced out of its vertex. -/
theorem splice_step [Finite D] (σ α : Perm D) {x : D} (hx : σ x ≠ x) :
    numCycles σ + numCycles (σ * α) + 2 * numOrbits (splice σ x) α ≤
      numCycles (splice σ x) + numCycles (splice σ x * α) + 2 * numOrbits σ α := by
  have hxy : x ≠ σ⁻¹ x := by
    intro h
    apply hx
    conv_lhs => rw [h]
    simp
  have hab : α⁻¹ x ≠ α⁻¹ (σ⁻¹ x) := fun h ↦ hxy (α⁻¹.injective h)
  rw [numCycles_splice σ hx, splice_mul]
  by_cases hS : (σ * α).SameCycle (α⁻¹ x) (α⁻¹ (σ⁻¹ x))
  · rw [numCycles_mul_swap_eq_add_one _ hS hab]
    rcases numOrbits_splice_cases σ α x with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · have h1 := numCycles_eq_numCycles_mul_swap_add_one (σ * α) hS
    rcases numOrbits_splice_cases σ α x with ⟨_, h⟩ | ⟨hn, _⟩
    · omega
    · exact absurd (orbit_splice_of_not_sameCycle σ α x hS) hn

end Splice

end GraphPuzzles.Planarity

namespace GraphPuzzles.Planarity

open Equiv Relation

variable {D : Type*}

theorem numCycles_one [Finite D] : numCycles (1 : Perm D) = Nat.card D := by
  unfold numCycles
  refine Nat.card_congr ?_
  refine (Equiv.ofBijective (Quotient.mk _) ⟨fun a b h ↦ ?_, Quotient.mk_surjective⟩).symm
  have : (1 : Perm D).SameCycle a b := Quotient.exact h
  simpa using this

theorem numOrbits_one [Finite D] (α : Perm D) :
    numOrbits 1 α = numCycles α := by
  unfold numOrbits numCycles
  congr 2
  ext u v
  constructor
  · intro h
    change EqvGen (mapStep 1 α) u v at h
    change α.SameCycle u v
    refine eqvGen_le_of_steps (Perm.SameCycle.equivalence α) (fun a b hab ↦ ?_) h
    rcases hab with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
  · exact orbit_of_sameCycle_right

/-- **Euler inequality** for combinatorial maps: `#V + #F ≤ #E + 2·#C`, i.e. the genus of every
component is non-negative. -/
theorem euler_inequality [Fintype D] [DecidableEq D] (σ α : Perm D) (hα : ∀ x, α (α x) = x) :
    numCycles σ + numCycles (σ * α) ≤ numCycles α + 2 * numOrbits σ α := by
  induction hn : σ.supportFinset.card using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases h1 : σ = 1
    · subst h1
      rw [numCycles_one, one_mul, numOrbits_one]
      have := natCard_le_two_mul_numCycles hα
      omega
    · obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
        by_contra h
        exact h1 (Equiv.ext fun x ↦ by
          by_contra hx
          exact h ⟨x, hx⟩)
      have hlt : (splice σ x).supportFinset.card < n :=
        hn ▸ Finset.card_lt_card (support_splice_ssubset σ hx)
      have := ih _ hlt (splice σ x) rfl
      have := splice_step σ α (x := x) hx
      omega

/-- A combinatorial map is planar (genus zero on every component) when the Euler inequality is an
equality. -/
def IsPlanarMap (σ α : Perm D) : Prop :=
  numCycles σ + numCycles (σ * α) = numCycles α + 2 * numOrbits σ α

/-- Splicing a dart out of its vertex preserves planarity. -/
theorem isPlanarMap_splice [Fintype D] [DecidableEq D] {σ α : Perm D} (hα : ∀ x, α (α x) = x)
    (h : IsPlanarMap σ α) (x : D) : IsPlanarMap (splice σ x) α := by
  by_cases hx : σ x = x
  · have : splice σ x = σ := by
      have hinv : σ⁻¹ x = x := by
        conv_lhs => rw [← hx]
        simp
      simp [splice, hinv]
      rfl
    rwa [this]
  · have h1 := splice_step σ α (x := x) hx
    have h2 := euler_inequality (splice σ x) α hα
    unfold IsPlanarMap at h ⊢
    omega

/-- Planarity is invariant under duality `(σ, α) ↦ (σ * α, α)`. -/
theorem isPlanarMap_dual_iff [Finite D] {σ α : Perm D} (hα : ∀ x, α (α x) = x) :
    IsPlanarMap (σ * α) α ↔ IsPlanarMap σ α := by
  unfold IsPlanarMap
  rw [dual_face hα, numOrbits_dual hα]
  constructor <;> intro h <;> omega

/-! ### Properties of splicing used for subgraphs and minors -/

section SpliceProps

variable [DecidableEq D]

theorem splice_of_fixed (σ : Perm D) {x : D} (hx : σ x = x) : splice σ x = σ := by
  have hinv : σ⁻¹ x = x := by
    conv_lhs => rw [← hx]
    simp
  simp [splice, hinv]
  rfl

theorem splice_mul_swap (σ : Perm D) (x : D) : splice σ x * swap x (σ⁻¹ x) = σ := by
  simp [splice, mul_swap_mul_self]

omit [DecidableEq D] in
theorem sameCycle_of_fixed {π : Perm D} {x u : D} (hx : π x = x) (h : π.SameCycle u x) :
    u = x := by
  obtain ⟨n, hn⟩ := h.symm
  have hp : ∀ m : ℕ, (π ^ m) x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hx]
  have : (π ^ n) x = x := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · simpa using hp m
    · rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, hp m]
  rw [this] at hn
  exact hn.symm

/-- Splicing `x` does not change which other darts share a vertex cycle. -/
theorem sameCycle_splice_iff [Finite D] (σ : Perm D) {x u w : D} (hu : u ≠ x) (hw : w ≠ x) :
    (splice σ x).SameCycle u w ↔ σ.SameCycle u w := by
  by_cases hx : σ x = x
  · rw [splice_of_fixed σ hx]
  have hxy : x ≠ σ⁻¹ x := by
    intro h
    apply hx
    conv_lhs => rw [h]
    simp
  have hfix : splice σ x x = x := splice_apply_self σ x
  have hnot : ¬ (splice σ x).SameCycle x (σ⁻¹ x) := fun h ↦
    hxy (sameCycle_of_fixed hfix h.symm).symm
  have key := sameCycle_mul_swap_iff (splice σ x) hnot u w
  rw [splice_mul_swap] at key
  rw [key]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
    · exact h
    · exact absurd (sameCycle_of_fixed hfix h1) hu
    · exact absurd (sameCycle_of_fixed hfix h2) hw

/-- Splicing preserves every function constant along the rotation. -/
theorem splice_invariant {β : Type*} (σ : Perm D) (x : D) (f : D → β) (hf : ∀ z, f (σ z) = f z)
    (z : D) : f (splice σ x z) = f z := by
  by_cases hzx : z = x
  · subst hzx; rw [splice_apply_self]
  by_cases hzy : z = σ⁻¹ x
  · subst hzy
    rw [splice_apply_prev, hf, ← hf (σ⁻¹ x)]
    simp
  · rw [splice_apply_of_ne σ hzx hzy, hf]

/-- Splicing keeps the other fixed points fixed. -/
theorem splice_apply_fixed (σ : Perm D) {x z : D} (hz : σ z = z) (hzx : z ≠ x) :
    splice σ x z = z := by
  have hzy : z ≠ σ⁻¹ x := by
    intro h
    apply hzx
    rw [← hz, h]
    simp
  rw [splice_apply_of_ne σ hzx hzy, hz]

/-- Splice a list of darts, one after another. -/
def spliceList (σ : Perm D) : List D → Perm D
  | [] => σ
  | x :: L => spliceList (splice σ x) L

theorem spliceList_apply_fixed (π : Perm D) (M : List D) {x : D} (hπ : π x = x) :
    spliceList π M x = x := by
  induction M generalizing π with
  | nil => simpa [spliceList] using hπ
  | cons z M ihM =>
    simp only [spliceList]
    by_cases hzx : x = z
    · subst hzx; exact ihM _ (splice_apply_self _ _)
    · exact ihM _ (splice_apply_fixed π hπ hzx)

theorem spliceList_apply_mem (σ : Perm D) (L : List D) : ∀ x ∈ L, spliceList σ L x = x := by
  induction L generalizing σ with
  | nil => simp
  | cons y L ih =>
    intro x hx
    simp only [spliceList]
    by_cases hxL : x ∈ L
    · exact ih _ x hxL
    · have hxy : x = y := by simpa [hxL] using hx
      subst hxy
      exact spliceList_apply_fixed _ L (splice_apply_self σ x)

theorem spliceList_invariant {β : Type*} (σ : Perm D) (L : List D) (f : D → β)
    (hf : ∀ z, f (σ z) = f z) (z : D) : f (spliceList σ L z) = f z := by
  induction L generalizing σ with
  | nil => exact hf z
  | cons y L ih => exact ih _ (splice_invariant σ y f hf)

theorem sameCycle_spliceList_iff [Finite D] (σ : Perm D) (L : List D) {u w : D}
    (hu : u ∉ L) (hw : w ∉ L) : (spliceList σ L).SameCycle u w ↔ σ.SameCycle u w := by
  induction L generalizing σ with
  | nil => rfl
  | cons y L ih =>
    simp only [List.mem_cons, not_or] at hu hw
    simp only [spliceList]
    rw [ih _ hu.2 hw.2, sameCycle_splice_iff σ hu.1 hw.1]

theorem isPlanarMap_spliceList [Fintype D] {σ α : Perm D} (hα : ∀ x, α (α x) = x)
    (h : IsPlanarMap σ α) (L : List D) : IsPlanarMap (spliceList σ L) α := by
  induction L generalizing σ with
  | nil => exact h
  | cons y L ih => exact ih (isPlanarMap_splice hα h y)

end SpliceProps

end GraphPuzzles.Planarity
