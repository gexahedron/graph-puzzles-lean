module

public import GraphPuzzles.Planarity.Map

@[expose] public section

/-!
# Transport and restriction of combinatorial maps

* Relabelling the darts along an equivalence preserves all cycle and orbit counts.
* A map whose two permutations preserve a set of darts splits as the sum of its restrictions to
  that set and its complement; all counts are additive, so (by the Euler inequality on each part)
  the map is planar iff both parts are.
-/

namespace GraphPuzzles.Planarity

open Equiv Relation

variable {D D' : Type*}

/-! ### Transport -/

section Transport

variable (ε : D ≃ D')

theorem sameCycle_permCongr_iff [Finite D] [Finite D'] (σ : Perm D) (x y : D) :
    (ε.permCongr σ).SameCycle (ε x) (ε y) ↔ σ.SameCycle x y := by
  constructor
  · intro h
    have key : ∀ u v, (ε.permCongr σ).SameCycle u v → σ.SameCycle (ε.symm u) (ε.symm v) := by
      intro u v huv
      refine SameCycle.of_steps (R := fun u v ↦ σ.SameCycle (ε.symm u) (ε.symm v))
        ⟨fun _ ↦ Perm.SameCycle.refl _ _, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
        (fun z ↦ ?_) huv
      simp only [permCongr_apply, symm_apply_apply]
      exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    simpa using key _ _ h
  · intro h
    refine SameCycle.of_steps (R := fun u v ↦ (ε.permCongr σ).SameCycle (ε u) (ε v))
      ⟨fun _ ↦ Perm.SameCycle.refl _ _, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      (fun z ↦ ?_) h
    have : ε (σ z) = ε.permCongr σ (ε z) := by simp
    rw [this]
    exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)

theorem numCycles_permCongr [Finite D] [Finite D'] (σ : Perm D) : numCycles (ε.permCongr σ) = numCycles σ := by
  unfold numCycles
  exact (Nat.card_congr (Quotient.congr ε fun a b ↦ (sameCycle_permCongr_iff ε σ a b).symm)).symm

theorem orbit_permCongr_iff (σ α : Perm D) (x y : D) :
    EqvGen (mapStep (ε.permCongr σ) (ε.permCongr α)) (ε x) (ε y) ↔ EqvGen (mapStep σ α) x y := by
  constructor
  · intro h
    have key : ∀ u v, EqvGen (mapStep (ε.permCongr σ) (ε.permCongr α)) u v →
        EqvGen (mapStep σ α) (ε.symm u) (ε.symm v) := by
      intro u v huv
      refine eqvGen_le_of_steps (p := fun u v ↦ EqvGen (mapStep σ α) (ε.symm u) (ε.symm v))
        ⟨fun _ ↦ EqvGen.refl _, fun h ↦ EqvGen.symm _ _ h, fun h1 h2 ↦ EqvGen.trans _ _ _ h1 h2⟩
        (fun a b hab ↦ ?_) huv
      rcases hab with rfl | rfl
      · exact EqvGen.rel _ _ (Or.inl (by simp))
      · exact EqvGen.rel _ _ (Or.inr (by simp))
    simpa using key _ _ h
  · intro h
    refine eqvGen_le_of_steps
      (p := fun u v ↦ EqvGen (mapStep (ε.permCongr σ) (ε.permCongr α)) (ε u) (ε v))
      ⟨fun _ ↦ EqvGen.refl _, fun h ↦ EqvGen.symm _ _ h, fun h1 h2 ↦ EqvGen.trans _ _ _ h1 h2⟩
      (fun a b hab ↦ ?_) h
    rcases hab with rfl | rfl
    · exact EqvGen.rel _ _ (Or.inl (by simp))
    · exact EqvGen.rel _ _ (Or.inr (by simp))

theorem numOrbits_permCongr [Finite D] (σ α : Perm D) :
    numOrbits (ε.permCongr σ) (ε.permCongr α) = numOrbits σ α := by
  unfold numOrbits
  exact (Nat.card_congr (Quotient.congr ε fun a b ↦ (orbit_permCongr_iff ε σ α a b).symm)).symm

theorem permCongr_mul (σ α : Perm D) :
    ε.permCongr (σ * α) = ε.permCongr σ * ε.permCongr α := by
  ext x
  simp [Perm.mul_apply]

theorem isPlanarMap_permCongr_iff [Finite D] [Finite D'] (σ α : Perm D) :
    IsPlanarMap (ε.permCongr σ) (ε.permCongr α) ↔ IsPlanarMap σ α := by
  unfold IsPlanarMap
  rw [← permCongr_mul, numCycles_permCongr, numCycles_permCongr, numCycles_permCongr,
    numOrbits_permCongr]

end Transport

/-! ### Restriction to an invariant set -/

section Restrict

/-- Splitting a quotient along a union of classes. -/
theorem natCard_quotient_split [Finite D] (r : Setoid D) (S : D → Prop)
    (hS : ∀ x y, r x y → (S x ↔ S y)) :
    Nat.card (Quotient r) =
      Nat.card (Quotient (r.comap (Subtype.val : {x // S x} → D))) +
        Nat.card (Quotient (r.comap (Subtype.val : {x // ¬ S x} → D))) := by
  classical
  let f : Quotient (r.comap (Subtype.val : {x // S x} → D)) ⊕
      Quotient (r.comap (Subtype.val : {x // ¬ S x} → D)) → Quotient r :=
    Sum.elim (Quotient.map Subtype.val fun _ _ h ↦ h)
      (Quotient.map Subtype.val fun _ _ h ↦ h)
  have hf : Function.Bijective f := by
    constructor
    · rintro (q₁ | q₁) (q₂ | q₂) h
      · induction q₁ using Quotient.inductionOn with | h a => ?_
        induction q₂ using Quotient.inductionOn with | h b => ?_
        have hab : r a.1 b.1 := Quotient.exact (show Quotient.mk r a.1 = Quotient.mk r b.1 from h)
        exact congrArg Sum.inl (Quotient.sound (s := r.comap Subtype.val) hab)
      · induction q₁ using Quotient.inductionOn with | h a => ?_
        induction q₂ using Quotient.inductionOn with | h b => ?_
        exact absurd ((hS _ _ (Quotient.exact
          (show Quotient.mk r a.1 = Quotient.mk r b.1 from h))).mp a.2) b.2
      · induction q₁ using Quotient.inductionOn with | h a => ?_
        induction q₂ using Quotient.inductionOn with | h b => ?_
        exact absurd ((hS _ _ (Quotient.exact
          (show Quotient.mk r a.1 = Quotient.mk r b.1 from h))).mpr b.2) a.2
      · induction q₁ using Quotient.inductionOn with | h a => ?_
        induction q₂ using Quotient.inductionOn with | h b => ?_
        have hab : r a.1 b.1 := Quotient.exact (show Quotient.mk r a.1 = Quotient.mk r b.1 from h)
        exact congrArg Sum.inr (Quotient.sound (s := r.comap Subtype.val) hab)
    · intro q
      induction q using Quotient.inductionOn with | h x => ?_
      by_cases hx : S x
      · exact ⟨Sum.inl (Quotient.mk _ ⟨x, hx⟩), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ ⟨x, hx⟩), rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_sum]

variable (S : D → Prop)

theorem sameCycle_closed [Finite D] {σ : Perm D} (hσ : ∀ x, S (σ x) ↔ S x) {x y : D}
    (h : σ.SameCycle x y) : S x ↔ S y :=
  SameCycle.of_steps (R := fun x y ↦ (S x ↔ S y))
    ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ (fun z ↦ (hσ z).symm) h

theorem numCycles_restrict_add [Finite D] {σ : Perm D} (hσ : ∀ x, S (σ x) ↔ S x) :
    numCycles σ = numCycles (σ.subtypePerm hσ) +
      numCycles (σ.subtypePerm (p := fun x ↦ ¬ S x) fun x ↦ not_congr (hσ x)) := by
  unfold numCycles
  rw [natCard_quotient_split (Perm.SameCycle.setoid σ) S fun x y h ↦ sameCycle_closed S hσ h]
  congr 1
  · exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b ↦ by
      change σ.SameCycle a.1 b.1 ↔ (σ.subtypePerm hσ).SameCycle a b
      simp)
  · exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b ↦ by
      change σ.SameCycle a.1 b.1 ↔ (σ.subtypePerm _).SameCycle a b
      simp)

theorem orbit_closed {σ α : Perm D} (hσ : ∀ x, S (σ x) ↔ S x) (hα : ∀ x, S (α x) ↔ S x)
    {x y : D} (h : EqvGen (mapStep σ α) x y) : S x ↔ S y := by
  refine eqvGen_le_of_steps (p := fun x y ↦ (S x ↔ S y))
    ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ (fun a b hab ↦ ?_) h
  rcases hab with rfl | rfl
  · exact (hσ a).symm
  · exact (hα a).symm

theorem orbit_restrict_iff {p : D → Prop} {σ α : Perm D} (hσ : ∀ x, p (σ x) ↔ p x)
    (hα : ∀ x, p (α x) ↔ p x) (x y : {x // p x}) :
    EqvGen (mapStep (σ.subtypePerm hσ) (α.subtypePerm hα)) x y ↔
      EqvGen (mapStep σ α) x.1 y.1 := by
  constructor
  · intro h
    refine eqvGen_le_of_steps (p := fun x y : {x // p x} ↦ EqvGen (mapStep σ α) x.1 y.1)
      ⟨fun _ ↦ EqvGen.refl _, fun h ↦ EqvGen.symm _ _ h, fun h1 h2 ↦ EqvGen.trans _ _ _ h1 h2⟩
      (fun a b hab ↦ ?_) h
    rcases hab with rfl | rfl
    · exact EqvGen.rel _ _ (Or.inl rfl)
    · exact EqvGen.rel _ _ (Or.inr rfl)
  · intro h
    have key : ∀ a b, EqvGen (mapStep σ α) a b → ∀ (ha : p a) (hb : p b),
        EqvGen (mapStep (σ.subtypePerm hσ) (α.subtypePerm hα)) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        intro ha hb
        refine EqvGen.rel _ _ ?_
        rcases hab with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      | refl a => intro _ _; exact EqvGen.refl _
      | symm a b _ ih => intro ha hb; exact EqvGen.symm _ _ (ih hb ha)
      | trans a b c hab _ ih1 ih2 =>
        intro ha hc
        have hb : p b := (orbit_closed p hσ hα hab).mp ha
        exact EqvGen.trans _ _ _ (ih1 ha hb) (ih2 hb hc)
    exact key _ _ h x.2 y.2

theorem numOrbits_restrict_add [Finite D] {σ α : Perm D} (hσ : ∀ x, S (σ x) ↔ S x)
    (hα : ∀ x, S (α x) ↔ S x) :
    numOrbits σ α = numOrbits (σ.subtypePerm hσ) (α.subtypePerm hα) +
      numOrbits (σ.subtypePerm (p := fun x ↦ ¬ S x) fun x ↦ not_congr (hσ x))
        (α.subtypePerm (p := fun x ↦ ¬ S x) fun x ↦ not_congr (hα x)) := by
  unfold numOrbits
  rw [natCard_quotient_split (orbitSetoid σ α) S fun x y h ↦ orbit_closed S hσ hα h]
  congr 1
  · exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b ↦
      (orbit_restrict_iff hσ hα a b).symm)
  · exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b ↦
      (orbit_restrict_iff _ _ a b).symm)

theorem subtypePerm_mul' {p : D → Prop} {σ α : Perm D} (hσ : ∀ x, p (σ x) ↔ p x)
    (hα : ∀ x, p (α x) ↔ p x) :
    (σ * α).subtypePerm (fun x ↦ (hσ (α x)).trans (hα x)) =
      σ.subtypePerm hσ * α.subtypePerm hα := by
  ext x
  simp

/-- A map splits along an invariant set of darts: it is planar iff both parts are. -/
theorem isPlanarMap_iff_restrict [Fintype D] [DecidableEq D] {σ α : Perm D}
    (hαα : ∀ x, α (α x) = x) (hσ : ∀ x, S (σ x) ↔ S x) (hα : ∀ x, S (α x) ↔ S x) :
    IsPlanarMap σ α ↔
      IsPlanarMap (σ.subtypePerm hσ) (α.subtypePerm hα) ∧
        IsPlanarMap (σ.subtypePerm (p := fun x ↦ ¬ S x) fun x ↦ not_congr (hσ x))
          (α.subtypePerm (p := fun x ↦ ¬ S x) fun x ↦ not_congr (hα x)) := by
  classical
  have hφ : ∀ x, S ((σ * α) x) ↔ S x := fun x ↦ (hσ (α x)).trans (hα x)
  have e1 := numCycles_restrict_add S hσ
  have e2 := numCycles_restrict_add S hφ
  have e3 := numCycles_restrict_add S hα
  have e4 := numOrbits_restrict_add S hσ hα
  have m1 := subtypePerm_mul' hσ hα
  have m2 := subtypePerm_mul' (p := fun x ↦ ¬ S x) (fun x ↦ not_congr (hσ x))
    (fun x ↦ not_congr (hα x))
  have i1 := euler_inequality (σ.subtypePerm hσ) (α.subtypePerm hα)
    (fun x ↦ Subtype.ext (hαα x.1))
  have i2 := euler_inequality (σ.subtypePerm (p := fun x ↦ ¬ S x) fun x ↦ not_congr (hσ x))
    (α.subtypePerm (p := fun x ↦ ¬ S x) fun x ↦ not_congr (hα x))
    (fun x ↦ Subtype.ext (hαα x.1))
  unfold IsPlanarMap
  rw [← m1, ← m2]
  rw [← m1] at i1
  rw [← m2] at i2
  constructor
  · intro h; omega
  · rintro ⟨h1, h2⟩; omega

end Restrict

end GraphPuzzles.Planarity
