module

public import GraphPuzzles.RemovableCircuits.RootedDefs

@[expose] public section

/-!
# The local operation: the finite checks at the digon

The digon has the `P`-link `(i, a) — (j, b)` and the `Q`-link `(i, c) — (j, d)`.  The bits `α`,
`α'` say whether the old circuit uses the link of `P`, of `Q` at the first slot of the merged
site, and `β`, `β'` do so for its second slot.  The bits `gP`, `gQ` say whether the new circuit
uses the digon link of `P`, of `Q`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Lift

/-- The rule for the digon links: none is used if the merged site is unused, otherwise exactly
one, and at a separate end it lies on the slot opposite to the external link used there. -/
def Choice (a b c d α α' β β' gP gQ : Bool) : Prop :=
  ¬ (gP = true ∧ gQ = true) ∧ ((gP || gQ) = (α || α')) ∧
    (a ≠ c → (gP = true → α = true) ∧ (gQ = true → α' = true)) ∧
    (b ≠ d → (gP = true → β = true) ∧ (gQ = true → β' = true))

instance (a b c d α α' β β' gP gQ : Bool) : Decidable (Choice a b c d α α' β β' gP gQ) := by
  unfold Choice; infer_instance

/-- Some pair of bits is an admissible choice. -/
def HasChoice (a b c d α α' β β' : Bool) : Prop := ∃ gP gQ, Choice a b c d α α' β β' gP gQ

instance (a b c d α α' β β' : Bool) : Decidable (HasChoice a b c d α α' β β') := by
  unfold HasChoice; infer_instance

/-- In an inner digon there is an admissible choice. -/
theorem exists_choice : ∀ a b c d α α' β β' : Bool, (a = c ∨ b = d) → ¬ (α = true ∧ α' = true) →
    ¬ (β = true ∧ β' = true) → (α || α') = (β || β') →
    HasChoice a b c d α α' β β' := by
  decide +kernel

/-- There are colours `u`, `v` of the two slots of the merged site that agree with the surviving
external links, are equal if no edge of the digon is exceptional, and, if equal, are the only
colours at the digon. -/
def HasColours (a b c d α α' β β' gP gQ A₀ A₁ B₀ B₁ : Bool) : Prop :=
    ∃ u v : Bool, (α = false → u = cond a A₀ A₁) ∧ (α' = false → u = cond c A₀ A₁) ∧
      (β = false → v = cond b B₀ B₁) ∧ (β' = false → v = cond d B₀ B₁) ∧
      ((A₁ = A₀ ∧ B₁ = B₀ ∧ (gP = false → cond a A₁ A₀ = cond b B₁ B₀) ∧
        (gQ = false → cond c A₁ A₀ = cond d B₁ B₀)) → v = u) ∧
      (u = v → A₀ = u ∧ A₁ = u ∧ B₀ = u ∧ B₁ = u)

instance (a b c d α α' β β' gP gQ A₀ A₁ B₀ B₁ : Bool) :
    Decidable (HasColours a b c d α α' β β' gP gQ A₀ A₁ B₀ B₁) := by
  unfold HasColours; infer_instance

/-- The colours at the digon, with `A₀, A₁` at the first site and `B₀, B₁` at the second, of which
at most one of the four edges is exceptional, give colours `u`, `v` of the merged site. -/
theorem local_colour_aux : ∀ a b c d α α' β β' gP gQ : Bool, (a = c ∨ b = d) →
    ¬ (α = true ∧ α' = true) → ¬ (β = true ∧ β' = true) → (α || α') = (β || β') →
    Choice a b c d α α' β β' gP gQ → ∀ A₀ A₁ B₀ B₁ : Bool,
    ((B₁ = B₀ ∧ (gP = false → cond a A₁ A₀ = cond b B₁ B₀) ∧
        (gQ = false → cond c A₁ A₀ = cond d B₁ B₀)) ∨
      (A₁ = A₀ ∧ (gP = false → cond a A₁ A₀ = cond b B₁ B₀) ∧
        (gQ = false → cond c A₁ A₀ = cond d B₁ B₀)) ∨
      (A₁ = A₀ ∧ B₁ = B₀ ∧ (gQ = false → cond c A₁ A₀ = cond d B₁ B₀)) ∨
      (A₁ = A₀ ∧ B₁ = B₀ ∧ (gP = false → cond a A₁ A₀ = cond b B₁ B₀))) →
    HasColours a b c d α α' β β' gP gQ A₀ A₁ B₀ B₁ := by
  decide +kernel

/-- `local_colour_aux` for colourings given as functions. -/
theorem local_colour {a b c d α α' β β' gP gQ : Bool} (hin : a = c ∨ b = d)
    (h1 : ¬ (α = true ∧ α' = true)) (h2 : ¬ (β = true ∧ β' = true)) (h3 : (α || α') = (β || β'))
    (hg : Choice a b c d α α' β β' gP gQ) (A B : Bool → Bool)
    (h : (B true = B false ∧ (gP = false → A a = B b) ∧ (gQ = false → A c = B d)) ∨
      (A true = A false ∧ (gP = false → A a = B b) ∧ (gQ = false → A c = B d)) ∨
      (A true = A false ∧ B true = B false ∧ (gQ = false → A c = B d)) ∨
      (A true = A false ∧ B true = B false ∧ (gP = false → A a = B b))) :
    ∃ u v : Bool, (α = false → u = A !a) ∧ (α' = false → u = A !c) ∧
      (β = false → v = B !b) ∧ (β' = false → v = B !d) ∧
      ((A true = A false ∧ B true = B false ∧ (gP = false → A a = B b) ∧
        (gQ = false → A c = B d)) → v = u) ∧
      (u = v → ∀ t, A t = u ∧ B t = u) := by
  have e : ∀ (X : Bool → Bool) (t : Bool), cond t (X true) (X false) = X t := by
    intro X t; cases t <;> rfl
  have e' : ∀ (X : Bool → Bool) (t : Bool), cond t (X false) (X true) = X !t := by
    intro X t; cases t <;> rfl
  have := local_colour_aux a b c d α α' β β' gP gQ hin h1 h2 h3 hg (A false) (A true) (B false)
    (B true)
  simp only [HasColours, e, e'] at this
  obtain ⟨u, v, k1, k2, k3, k4, k5, k6⟩ := this h
  refine ⟨u, v, k1, k2, k3, k4, k5, fun huv t ↦ ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := k6 huv
  cases t
  · exact ⟨m1, m3⟩
  · exact ⟨m2, m4⟩

/-- At each of the two sites the new circuit passes through both slots or through none, and no
slot is on two of its links. -/
theorem local_circuit : ∀ a b c d α α' β β' gP gQ : Bool, (a = c ∨ b = d) →
    ¬ (α = true ∧ α' = true) → ¬ (β = true ∧ β' = true) → (α || α') = (β || β') →
    Choice a b c d α α' β β' gP gQ → ∀ t : Bool,
      ¬ ((if t = a then gP else α) = true ∧ (if t = c then gQ else α') = true) ∧
      ¬ ((if t = b then gP else β) = true ∧ (if t = d then gQ else β') = true) ∧
      ((if t = a then gP else α) || (if t = c then gQ else α')) = (α || α') ∧
      ((if t = b then gP else β) || (if t = d then gQ else β')) = (α || α') := by
  decide +kernel

end Lift
end RemovableCircuits
end GraphPuzzles
