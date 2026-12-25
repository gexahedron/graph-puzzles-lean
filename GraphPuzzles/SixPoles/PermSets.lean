module

public import GraphPuzzles.SixPoles.KempeSets

@[expose] public section

/-!
# Permutations of the free ends acting on colour sets

A permutation `π = (π(1), …, π(6))` acts on colour vectors by `x ↦ x ∘ π` and on colour sets by
`permSet π`.  The reordered pole `P^σ` (`Pole.reorderBy`) has `Col(P^σ) = σ(Col(P))`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

/-! ## Reordering the free ends -/

/-- The type of `x ∘ σ` depends only on the type of `x`. -/
theorem typ_comp {x : Word 6} (hx : Admissible x) (σ : Fin 6 → Fin 6) :
    typ (x ∘ σ) = typ (typeWord (typ x) ∘ σ) := by
  obtain ⟨s, hs⟩ := inOrbit_typ hx
  generalize typ x = t at hs ⊢
  subst hs
  have : act s (typeWord t) ∘ σ = act s (typeWord t ∘ σ) := rfl
  rw [this, typ_act]

theorem admissible_comp {x : Word 6} (hx : Admissible x) (σ : Equiv.Perm (Fin 6)) :
    Admissible (x ∘ σ) :=
  ⟨fun i ↦ hx.1 (σ i), by rw [← hx.2]; exact Equiv.sum_comp σ x⟩

/-- `ρ(ψ(𝒳)) = (ψ ∘ ρ)(𝒳)`. -/
theorem permSet_permSet (ρ : Fin 6 → Fin 6) (ψ : Equiv.Perm (Fin 6)) (S : ColourSet) :
    permSet ρ (permSet ψ S) = permSet (ψ ∘ ρ) S := by
  ext y
  simp only [permSet, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by rw [← typ_comp (admissible_comp (admissible_typeWord t) ψ)]; rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by rw [← typ_comp (admissible_comp (admissible_typeWord t) ψ)]; rfl⟩

theorem permSet_id (S : ColourSet) : permSet id S = S := by
  ext y
  simp [permSet, typ_typeWord]

theorem permSet_symm_permSet (σ : Equiv.Perm (Fin 6)) (S : ColourSet) :
    permSet σ.symm (permSet σ S) = S := by
  rw [permSet_permSet]
  have : (σ : Fin 6 → Fin 6) ∘ σ.symm = id := by funext i; simp
  rw [this, permSet_id]

theorem permSet_permSet_symm (σ : Equiv.Perm (Fin 6)) (S : ColourSet) :
    permSet σ (permSet σ.symm S) = S := by
  have := permSet_symm_permSet σ.symm S
  rwa [Equiv.symm_symm] at this

theorem permSet_mono (π : Fin 6 → Fin 6) {S T : ColourSet} (h : S ⊆ T) :
    permSet π S ⊆ permSet π T :=
  Finset.image_subset_image h

/-- The action of a permutation of the free ends on the types. -/
def permTyp (σ : Equiv.Perm (Fin 6)) (t : Fin 31) : Fin 31 := typ (typeWord t ∘ σ)

theorem permTyp_symm (σ : Equiv.Perm (Fin 6)) (t : Fin 31) : permTyp σ.symm (permTyp σ t) = t := by
  have := permSet_symm_permSet σ {t}
  simpa [permSet, permTyp] using this

/-- `σ(Ω \ 𝒳) = Ω \ σ(𝒳)`. -/
theorem permSet_compl (σ : Equiv.Perm (Fin 6)) (S : ColourSet) :
    permSet σ (Finset.univ \ S) = Finset.univ \ permSet σ S := by
  have hinj : Function.Injective (permTyp σ) :=
    Function.LeftInverse.injective (permTyp_symm σ)
  have hsurj : Function.Surjective (permTyp σ) := fun t ↦
    ⟨permTyp σ.symm t, by simpa using permTyp_symm σ.symm t⟩
  change (Finset.univ \ S).image (permTyp σ) = Finset.univ \ S.image (permTyp σ)
  rw [Finset.image_sdiff _ _ hinj, Finset.image_univ_of_surjective hsurj]

namespace Pole

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {H : LoopMultigraph V E} (P : Pole H 6)

theorem allLive_reorderBy (hl : P.AllLive) (σ : Equiv.Perm (Fin 6)) : (P.reorderBy σ).AllLive :=
  fun t ↦ (P.live_reorderBy σ).mpr (hl (σ t))

/-- `Col(P^σ) = σ(Col(P))`. -/
theorem Col_reorderBy (hl : P.AllLive) (σ : Equiv.Perm (Fin 6)) :
    (P.reorderBy σ).Col = permSet σ P.Col := by
  ext y
  rw [Pole.mem_Col, permSet, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨typ (P.bd g), P.typ_mem_Col hg, ?_⟩
    rw [P.bd_reorderBy, typ_comp (P.admissible_bd hl hg)]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨g, hg, rfl⟩ := P.mem_Col.mp ht
    refine ⟨g, hg, ?_⟩
    rw [P.bd_reorderBy, typ_comp (P.admissible_bd hl hg)]

end Pole

/-- The reordered pole realises the image of a realisable colour set. -/
theorem Realisable.perm {X : ColourSet} (h : Realisable X) (σ : Equiv.Perm (Fin 6)) :
    Realisable (permSet σ X) := by
  obtain ⟨V, E, _, _, _, _, H, P, hl, hP⟩ := h
  exact ⟨V, E, _, _, _, _, H, P.reorderBy σ, P.allLive_reorderBy hl σ,
    by rw [P.Col_reorderBy hl, hP]⟩

end SixPoles
end GraphPuzzles
