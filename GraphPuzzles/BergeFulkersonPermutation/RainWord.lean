module

public import GraphPuzzles.BergeFulkersonPermutation.RainBase

@[expose] public section

/-!
# Rainbow words on four groups: one word and all words

`IsWord J t`: every group of `t` is a permutation, the group `A` is `0123`, and `t` is constant
on the pairs of `J` (no condition on the parity at `C`). For a pairing without pairs inside a
group we construct one word (`exists_word`) and show that all words arise from it by the
permutations of the colours preserving the group joined to each terminal of `A`
(`isWord_recolour`, `exists_recolour`).
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Rain

/-- Rainbow words constant on the pairs, without the parity condition. -/
def IsWord (J : Equiv.Perm (Fin 4 × Fin 4)) (t : GWord 4) : Prop :=
  (∀ i, t (0, i) = i) ∧ (∀ g i j, t (g, i) = t (g, j) → i = j) ∧ ∀ x, t (J x) = t x

/-- The type of a colour: the group joined to the terminal of `A` with this colour. -/
def typ (J : Equiv.Perm (Fin 4 × Fin 4)) (x : Fin 4) : Fin 4 := (J (0, x)).1

variable {J : Equiv.Perm (Fin 4 × Fin 4)} {t s : GWord 4}

theorem IsWord.eq_of_fst (ht : IsWord J t) {x y : Fin 4 × Fin 4} (h : x.1 = y.1)
    (h' : t x = t y) : x = y := by
  obtain ⟨g, i⟩ := x
  obtain ⟨g', j⟩ := y
  obtain rfl : g = g' := h
  rw [ht.2.1 g i j h']

/-- The terminal of the group `y.1` with the colour of `y` is joined to `A` iff `y` is. -/
theorem IsWord.typ_eq_iff (hJ : ∀ x, J (J x) = x) (ht : IsWord J t) (y : Fin 4 × Fin 4) :
    typ J (t y) = y.1 ↔ (J y).1 = 0 := by
  constructor
  · intro h
    have h1 : J (0, t y) = y := ht.eq_of_fst h (by rw [ht.2.2, ht.1])
    rw [← h1, hJ]
  · intro h
    have h1 : J y = (0, t y) := ht.eq_of_fst h (by rw [ht.2.2, ht.1])
    rw [typ, ← h1, hJ]

theorem four_groups : ∀ a b c d : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b → c ≠ 0 → c ≠ a → c ≠ b →
    d ≠ 0 → d ≠ a → d ≠ b → c = d := by decide

section Loopless

variable (hJ : ∀ x, J (J x) = x) (hl : ∀ x, (J x).1 ≠ x.1)
include hJ hl

/-- On the terminals not joined to `A` the type of the colour is the same for all words. -/
theorem typ_eq_typ (ht : IsWord J t) (hs : IsWord J s) (y : Fin 4 × Fin 4) :
    typ J (t y) = typ J (s y) := by
  by_cases h0 : y.1 = 0
  · obtain ⟨g, i⟩ := y
    obtain rfl : g = 0 := h0
    rw [ht.1, hs.1]
  by_cases h1 : (J y).1 = 0
  · rw [(ht.typ_eq_iff hJ y).2 h1, (hs.typ_eq_iff hJ y).2 h1]
  have key : ∀ {r : GWord 4}, IsWord J r →
      typ J (r y) ≠ 0 ∧ typ J (r y) ≠ y.1 ∧ typ J (r y) ≠ (J y).1 := by
    intro r hr
    refine ⟨hl _, fun h ↦ h1 ((hr.typ_eq_iff hJ y).1 h), fun h ↦ h0 ?_⟩
    have := (hr.typ_eq_iff hJ (J y)).1 (by rw [hr.2.2]; exact h)
    rwa [hJ] at this
  obtain ⟨a1, a2, a3⟩ := key ht
  obtain ⟨b1, b2, b3⟩ := key hs
  exact four_groups y.1 (J y).1 _ _ h0 h1 (hl y).symm a1 a2 a3 b1 b2 b3

/-- Recolouring a word by a permutation of the colours, outside the pairs at `A`. -/
def recolour (J : Equiv.Perm (Fin 4 × Fin 4)) (t : GWord 4) (ρ : Fin 4 → Fin 4) : GWord 4 :=
  fun y ↦ shift (typ J) ρ y.1 (t y)

omit hJ hl in
theorem shift_injective {ρ : Fin 4 → Fin 4} (hρ : Function.Injective ρ)
    (h : ∀ x, typ J (ρ x) = typ J x) (g : Fin 4) : Function.Injective (shift (typ J) ρ g) := by
  intro x y hxy
  unfold shift at hxy
  split_ifs at hxy with h1 h2 h2
  · exact hxy
  · rw [hxy, h] at h1; exact absurd h1 h2
  · rw [← hxy, h] at h2; exact absurd h2 h1
  · exact hρ hxy

omit hl in
theorem isWord_recolour (ht : IsWord J t) {ρ : Fin 4 → Fin 4} (hρ : Function.Injective ρ)
    (h : ∀ x, typ J (ρ x) = typ J x) : IsWord J (recolour J t ρ) := by
  refine ⟨fun i ↦ ?_, fun g i j hij ↦ ht.2.1 g i j (shift_injective hρ h g hij), fun x ↦ ?_⟩
  · simp [recolour, shift, ht.1]
  · have h1 := ht.typ_eq_iff hJ x
    have h2 := ht.typ_eq_iff hJ (J x)
    rw [ht.2.2, hJ] at h2
    simp only [recolour, shift, ht.2.2, h1, h2, or_comm]

omit hl in
/-- Every colour occurs at a terminal outside `A` and not joined to `A`, in a group which
depends only on the type of the colour. -/
theorem exists_cell (ht : IsWord J t) : ∃ c : Fin 4 → Fin 4 × Fin 4,
    (∀ x, t (c x) = x) ∧ (∀ x, (c x).1 ≠ 0 ∧ (J (c x)).1 ≠ 0) ∧
    ∀ x y, typ J x = typ J y → (c x).1 = (c y).1 := by
  have hsurj : ∀ g x, ∃ i, t (g, i) = x := fun g ↦
    Finite.injective_iff_surjective.1 fun i j hij ↦ ht.2.1 g i j hij
  choose inv hinv using hsurj
  refine ⟨fun x ↦ (if typ J x = 1 then 2 else 1, inv (if typ J x = 1 then 2 else 1) x),
    fun x ↦ hinv _ _, fun x ↦ ⟨?_, fun h0 ↦ ?_⟩, fun x y h ↦ ?_⟩
  · dsimp only; split_ifs <;> decide
  · have := (ht.typ_eq_iff hJ _).2 h0
    rw [hinv] at this
    dsimp only at this
    split_ifs at this with h1
    · rw [h1] at this; exact absurd this (by decide)
    · exact h1 this
  · simp only [h]

omit hl in
theorem recolour_injective (ht : IsWord J t) {ρ σ : Fin 4 → Fin 4}
    (h : recolour J t ρ = recolour J t σ) : ρ = σ := by
  obtain ⟨c, h1, h2, -⟩ := exists_cell hJ ht
  funext x
  have h3 := congrFun h (c x)
  have h4 : ¬((c x).1 = 0 ∨ typ J x = (c x).1) := by
    have := ht.typ_eq_iff hJ (c x)
    rw [h1] at this
    rw [this]
    exact not_or.2 (h2 x)
  simpa only [recolour, shift, h1, h4, ↓reduceIte] using h3

theorem exists_recolour (ht : IsWord J t) (hs : IsWord J s) :
    ∃ ρ : Equiv.Perm (Fin 4), (∀ x, typ J (ρ x) = typ J x) ∧ recolour J t ρ = s := by
  obtain ⟨c, h1, h2, h3⟩ := exists_cell hJ ht
  have h4 : ∀ x, typ J (s (c x)) = typ J x := fun x ↦ by
    rw [typ_eq_typ hJ hl hs ht, h1]
  have hinj : Function.Injective fun x ↦ s (c x) := by
    intro x y hxy
    have hxy : s (c x) = s (c y) := hxy
    have h5 : typ J x = typ J y := by rw [← h4, hxy, h4]
    rw [← h1 x, hs.eq_of_fst (h3 x y h5) hxy, h1]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), h4, funext fun y ↦ ?_⟩
  change shift (typ J) (fun x ↦ s (c x)) y.1 (t y) = s y
  simp only [shift, ht.typ_eq_iff hJ]
  split_ifs with h0
  · rcases h0 with h0 | h0
    · obtain ⟨g, i⟩ := y
      obtain rfl : g = 0 := h0
      rw [ht.1, hs.1]
    · have h5 : J y = (0, (J y).2) := Prod.ext h0 rfl
      rw [← ht.2.2 y, ← hs.2.2 y, h5, ht.1, hs.1]
  · obtain ⟨hy, hy'⟩ := not_or.1 h0
    obtain ⟨hc, hc'⟩ := h2 (t y)
    have a1 := ht.typ_eq_iff hJ (c (t y))
    have a2 := ht.typ_eq_iff hJ y
    have a3 := ht.typ_eq_iff hJ (J y)
    rw [h1] at a1
    rw [ht.2.2, hJ] at a3
    by_cases e : (c (t y)).1 = y.1
    · rw [ht.eq_of_fst e (h1 _)]
    · have e' : (c (t y)).1 = (J y).1 := by
        by_contra e'
        exact hc' (a1.1 (four_groups y.1 (J y).1 _ _ hy hy' (hl y).symm (hl _)
          (fun h ↦ hy' (a2.1 h)) (fun h ↦ hy (a3.1 h)) hc e e'))
      rw [ht.eq_of_fst e' (by rw [h1, ht.2.2]), hs.2.2]

end Loopless

end Rain
end BergeFulkersonPermutation
end GraphPuzzles
