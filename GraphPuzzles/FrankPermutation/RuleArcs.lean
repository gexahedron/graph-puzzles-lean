module

public import GraphPuzzles.FrankPermutation.MatchingStatements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The path rule on one rim

One rim with successor `δ` and a chosen direction `γ`, which is `δ` or its inverse. The signs of
the labels of the sequence extend alternately along the retained arcs (`exists_signs`), and
`exists_rim` collects what the path rule needs from one rim.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Rule

variable {n : ℕ} {κ : Type}

/-- The label `z` is `k` steps after `lb x`, and no label of the sequence is nearer. -/
def Last (γ : Equiv.Perm (Fin n)) (X : Finset κ) (lb : κ → Fin n) (z : Fin n) (k : ℕ) (x : κ) :
    Prop :=
  x ∈ X ∧ (γ ^ k) (lb x) = z ∧ ∀ j < k, ∀ y ∈ X, (γ ^ j) (lb y) ≠ z

theorem exists_last {γ : Equiv.Perm (Fin n)} (hγ : ∀ x y, ∃ k : ℕ, (γ ^ k) x = y) {X : Finset κ}
    (hX : X.Nonempty) (lb : κ → Fin n) (z : Fin n) : ∃ k x, Last γ X lb z k x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hX
  have h : ∃ k : ℕ, ∃ x ∈ X, (γ ^ k) (lb x) = z :=
    (hγ (lb x₀) z).imp fun _ hk ↦ ⟨x₀, hx₀, hk⟩
  obtain ⟨x, hx, hz⟩ := Nat.find_spec h
  exact ⟨Nat.find h, x, hx, hz, fun j hj y hy e ↦ Nat.find_min h hj ⟨y, hy, e⟩⟩

theorem last_unique {γ : Equiv.Perm (Fin n)} {X : Finset κ} {lb : κ → Fin n}
    (hinj : Set.InjOn lb X) {z : Fin n} {k k' : ℕ} {x x' : κ} (h : Last γ X lb z k x)
    (h' : Last γ X lb z k' x') : k = k' ∧ x = x' := by
  have hk : k = k' := le_antisymm (not_lt.mp fun hlt ↦ h.2.2 _ hlt _ h'.1 h'.2.1)
    (not_lt.mp fun hlt ↦ h'.2.2 _ hlt _ h.1 h.2.1)
  subst hk
  exact ⟨rfl, hinj h.1 h'.1 ((γ ^ k).injective (h.2.1.trans h'.2.1.symm))⟩

/-- The signs of the labels of the sequence extend to all labels: they alternate along every step
of the rim that is not a selected edge. -/
theorem exists_signs {γ : Equiv.Perm (Fin n)} (hγ : ∀ x y, ∃ k : ℕ, (γ ^ k) x = y)
    {X : Finset κ} (hX : X.Nonempty) {lb : κ → Fin n} {Pr : κ → κ → Bool} {s : κ → ℤˣ}
    (hinj : Set.InjOn lb X) (hr : ArcRule γ X lb Pr s) :
    ∃ σ : Fin n → ℤˣ, (∀ x ∈ X, σ (lb x) = s x) ∧ ∀ z, σ (γ z) = - σ z ∨
      ∃ x ∈ X, ∃ y ∈ X, Pr x y = true ∧ lb x = z ∧ lb y = γ z := by
  choose k x h using exists_last hγ hX lb
  have val : ∀ {z j y}, Last γ X lb z j y → (-1) ^ k z * s (x z) = (-1) ^ j * s y := by
    intro z j y hl
    obtain ⟨h1, h2⟩ := last_unique hinj (h z) hl
    rw [h1, h2]
  have zero : ∀ y ∈ X, Last γ X lb (lb y) 0 y := fun y hy ↦
    ⟨hy, by simp, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  refine ⟨fun z ↦ (-1) ^ k z * s (x z), fun y hy ↦ by simp [val (zero y hy)], fun z ↦ ?_⟩
  obtain ⟨hx, hz, hmin⟩ := h z
  have hz' : (γ ^ (k z + 1)) (lb (x z)) = γ z := by
    rw [pow_succ', Equiv.Perm.mul_apply, hz]
  by_cases hy : ∃ y ∈ X, lb y = γ z
  · obtain ⟨y, hy, hyz⟩ := hy
    by_cases hsel : k z + 1 = 1 ∧ Pr (x z) y = true
    · refine Or.inr ⟨x z, hx, y, hy, hsel.2, ?_, hyz⟩
      have h0 : k z = 0 := by omega
      rw [h0] at hz
      simpa using hz
    · left
      have := hr (x z) hx y hy (k z + 1) (by omega) (hz'.trans hyz.symm) ?_ hsel
      · change (-1) ^ k (γ z) * s (x (γ z)) = _
        rw [← hyz, val (zero y hy), this, pow_succ]
        simp
      · intro j hj1 hj2 w hw e
        refine hmin (k z - j) (by omega) w hw ?_
        rw [← e, ← Equiv.Perm.mul_apply, ← pow_add, show k z - j + j = k z by omega, hz]
  · left
    have hl : Last γ X lb (γ z) (k z + 1) (x z) := by
      refine ⟨hx, hz', fun j hj w hw e ↦ ?_⟩
      rcases j with _ | j
      · exact hy ⟨w, hw, by simpa using e⟩
      · rw [pow_succ', Equiv.Perm.mul_apply] at e
        exact hmin j (by omega) w hw (γ.injective e)
    change (-1) ^ k (γ z) * s (x (γ z)) = _
    rw [val hl, pow_succ]
    simp

/-- What the path rule needs from one rim with successor `δ`: the set `S` of the first ends of the
selected edges in the direction of `δ`, and the signs `σ`. -/
theorem exists_rim {δ γ : Equiv.Perm (Fin n)} (hδ : ∀ x y, ∃ k : ℕ, (δ ^ k) x = y)
    (hγ : γ = δ ∨ γ = δ⁻¹) {X : Finset κ} (hX : X.Nonempty) {lb : κ → Fin n}
    {Pr : κ → κ → Bool} {s : κ → ℤˣ} (hinj : Set.InjOn lb X)
    (hPr : ∀ x ∈ X, ∀ y ∈ X, Pr x y = true → lb y = γ (lb x))
    (hno : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ¬ (Pr x y = true ∧ Pr y z = true))
    (hr : ArcRule γ X lb Pr s) :
    ∃ (S : Finset (Fin n)) (σ : Fin n → ℤˣ), S.card = pairCount X Pr ∧
      (∀ i ∈ S, (∃ x ∈ X, lb x = i) ∧ (∃ x ∈ X, lb x = δ i) ∧ δ i ∉ S) ∧
      (∀ x ∈ X, σ (lb x) = s x) ∧ ∀ i, i ∉ S → σ (δ i) = - σ i := by
  classical
  have hmem : ∀ e, e ∈ (X ×ˢ X).filter (fun e ↦ Pr e.1 e.2 = true) ↔
      (e.1 ∈ X ∧ e.2 ∈ X) ∧ Pr e.1 e.2 = true := by simp
  rcases hγ with rfl | rfl
  · obtain ⟨σ, h1, h2⟩ := exists_signs hδ hX hinj hr
    refine ⟨((X ×ˢ X).filter fun e ↦ Pr e.1 e.2 = true).image fun e ↦ lb e.1, σ, ?_, ?_, h1, ?_⟩
    · refine Finset.card_image_of_injOn ?_
      rintro ⟨x, y⟩ he ⟨x', y'⟩ he' (e : lb x = lb x')
      obtain ⟨⟨hx, hy⟩, hp⟩ := (hmem _).mp he
      obtain ⟨⟨hx', hy'⟩, hp'⟩ := (hmem _).mp he'
      have e1 : x = x' := hinj hx hx' e
      subst e1
      have e2 : y = y' := hinj hy hy' ((hPr _ hx _ hy hp).trans (hPr _ hx' _ hy' hp').symm)
      rw [e2]
    · intro i hi
      obtain ⟨⟨x, y⟩, he, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨⟨hx, hy⟩, hp⟩ := (hmem _).mp he
      have e1 := hPr _ hx _ hy hp
      refine ⟨⟨x, hx, rfl⟩, ⟨y, hy, e1⟩, fun hi' ↦ ?_⟩
      obtain ⟨⟨x', y'⟩, he', e⟩ := Finset.mem_image.mp hi'
      obtain ⟨⟨hx', hy'⟩, hp'⟩ := (hmem _).mp he'
      have e2 : x' = y := hinj hx' hy (e.trans e1.symm)
      subst e2
      exact hno _ hx _ hy _ hy' ⟨hp, hp'⟩
    · intro i hi
      refine (h2 i).resolve_right ?_
      rintro ⟨x, hx, y, hy, hp, rfl, -⟩
      exact hi (Finset.mem_image.mpr ⟨(x, y), (hmem _).mpr ⟨⟨hx, hy⟩, hp⟩, rfl⟩)
  · have hδ' : ∀ x y, ∃ k : ℕ, (δ⁻¹ ^ k) x = y := fun x y ↦ (hδ y x).imp fun k hk ↦ by
      rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, hk]
    have hPr' : ∀ x ∈ X, ∀ y ∈ X, Pr x y = true → lb x = δ (lb y) := fun x hx y hy hp ↦ by
      rw [hPr x hx y hy hp]
      exact (δ.apply_symm_apply _).symm
    obtain ⟨σ, h1, h2⟩ := exists_signs hδ' hX hinj hr
    refine ⟨((X ×ˢ X).filter fun e ↦ Pr e.1 e.2 = true).image fun e ↦ lb e.2, σ, ?_, ?_, h1, ?_⟩
    · refine Finset.card_image_of_injOn ?_
      rintro ⟨x, y⟩ he ⟨x', y'⟩ he' (e : lb y = lb y')
      obtain ⟨⟨hx, hy⟩, hp⟩ := (hmem _).mp he
      obtain ⟨⟨hx', hy'⟩, hp'⟩ := (hmem _).mp he'
      have e1 : y = y' := hinj hy hy' e
      subst e1
      have e2 : x = x' := hinj hx hx' ((hPr' _ hx _ hy hp).trans (hPr' _ hx' _ hy' hp').symm)
      rw [e2]
    · intro i hi
      obtain ⟨⟨x, y⟩, he, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨⟨hx, hy⟩, hp⟩ := (hmem _).mp he
      have e1 := hPr' _ hx _ hy hp
      refine ⟨⟨y, hy, rfl⟩, ⟨x, hx, e1⟩, fun hi' ↦ ?_⟩
      obtain ⟨⟨x', y'⟩, he', e⟩ := Finset.mem_image.mp hi'
      obtain ⟨⟨hx', hy'⟩, hp'⟩ := (hmem _).mp he'
      have e2 : y' = x := hinj hy' hx (e.trans e1.symm)
      subst e2
      exact hno _ hx' _ hx _ hy ⟨hp', hp⟩
    · intro i hi
      have h := h2 (δ i)
      rw [show δ⁻¹ (δ i) = i from δ.symm_apply_apply i] at h
      rcases h with h | ⟨x, hx, y, hy, hp, -, rfl⟩
      · rw [h, neg_neg]
      · exact absurd (Finset.mem_image.mpr ⟨(x, y), (hmem _).mpr ⟨⟨hx, hy⟩, hp⟩, rfl⟩) hi

end Rule
end FrankPermutation
end GraphPuzzles
