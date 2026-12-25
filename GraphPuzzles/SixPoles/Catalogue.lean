module

public import GraphPuzzles.SixPoles.AtomicPoles
public import GraphPuzzles.SixPoles.AtomicPoleA8
public import GraphPuzzles.SixPoles.SixMinimal
public import GraphPuzzles.SixPoles.PermSets

@[expose] public section

/-!
# Theorem catalogue-reduction

The `29` colour sets `𝓔₀, …, 𝓔₂₈` of KMN13, Table 2, fall into four classes:

* (i) `i ∈ {13, 14, 15, 16, 28}`: no colourable pole has `Col(P) ⊆ 𝓔ᵢ`
  (Theorem five-obstructions);
* (ii) `17` sets disjoint from an image `π(𝓐ⱼ)` of a realisable atomic colour set;
* (iii) `𝓔₂₅`, whose complement is `τ(𝓔₁₅)` (Proposition e25);
* (iv) `𝓔₉, 𝓔₁₀, 𝓔₁₂, 𝓔₂₁, 𝓔₂₂, 𝓔₂₃`, in three complementary pairs (Proposition exact-partners).

A tuple `(π(1), …, π(6))` of the paper is the function `![π(1) - 1, …, π(6) - 1]`, which acts
on colour sets by `permSet`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open AtomicPoles

/-! ## The four classes of indices -/

/-- The indices of part (ii). -/
def SeventeenIdx (i : ℕ) : Prop :=
  i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 11 ∨ i = 17 ∨
    i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 24 ∨ i = 26 ∨ i = 27

/-- The four classes of indices, as finite sets. -/
def fiveSet : Finset ℕ := {13, 14, 15, 16, 28}
def seventeenSet : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17, 18, 19, 20, 24, 26, 27}
def sixSet : Finset ℕ := {9, 10, 12, 21, 22, 23}

theorem fiveIdx_iff (i : ℕ) : FiveIdx i ↔ i ∈ fiveSet := by simp [FiveIdx, fiveSet]
theorem seventeenIdx_iff (i : ℕ) : SeventeenIdx i ↔ i ∈ seventeenSet := by
  simp [SeventeenIdx, seventeenSet]
theorem sixIdx_iff (i : ℕ) : SixIdx i ↔ i ∈ sixSet := by simp [SixIdx, sixSet]; tauto

/-- The four classes have `5 + 17 + 1 + 6 = 29` elements and cover `{0, …, 28}`, so they
partition it. -/
theorem classes_partition :
    fiveSet ∪ seventeenSet ∪ {25} ∪ sixSet = Finset.range 29 ∧
      fiveSet.card + seventeenSet.card + ({25} : Finset ℕ).card + sixSet.card = 29 := by
  decide

/-! ## Part (ii): seventeen sets disjoint from an atomic colour set -/

/-- The indices of the five realisable atomic colour sets `𝓐₁, 𝓐₂, 𝓐₃, 𝓐₅, 𝓐₈`. -/
def AtomIdx (j : ℕ) : Prop := j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 8

/-- The atomic colour sets are realisable (by the explicit poles of `AtomicPoles`). -/
theorem realisable_atom {j : ℕ} (hj : AtomIdx j) : Realisable (Aset j) := by
  rcases hj with rfl | rfl | rfl | rfl | rfl
  exacts [realisable_A1, realisable_A2, realisable_A3, realisable_A5, realisable_A8]

/-- One row of the table of part (ii). -/
theorem entryII {i j : ℕ} (f : Fin 6 → Fin 6) (hf : Function.Bijective f) (hj : AtomIdx j)
    (hd : Eset i ∩ permSet f (Aset j) = ∅) :
    ∃ π : Equiv.Perm (Fin 6), ∃ j, AtomIdx j ∧ Realisable (Aset j) ∧
      Realisable (permSet π (Aset j)) ∧ Eset i ∩ permSet π (Aset j) = ∅ :=
  ⟨Equiv.ofBijective f hf, j, hj, realisable_atom hj, (realisable_atom hj).perm _, hd⟩

/-! The disjointness checks, one per row of the table (`π` written as `![π(1) - 1, …]`). -/

theorem disj_0 : Eset 0 ∩ permSet ![0, 1, 4, 3, 2, 5] (Aset 1) = ∅ := by decide +kernel
theorem disj_1 : Eset 1 ∩ permSet ![0, 5, 2, 3, 4, 1] (Aset 1) = ∅ := by decide +kernel
theorem disj_2 : Eset 2 ∩ permSet ![0, 1, 2, 3, 4, 5] (Aset 1) = ∅ := by decide +kernel
theorem disj_3 : Eset 3 ∩ permSet ![0, 1, 2, 3, 5, 4] (Aset 1) = ∅ := by decide +kernel
theorem disj_4 : Eset 4 ∩ permSet ![0, 1, 2, 3, 4, 5] (Aset 1) = ∅ := by decide +kernel
theorem disj_5 : Eset 5 ∩ permSet ![0, 5, 2, 3, 4, 1] (Aset 1) = ∅ := by decide +kernel
theorem disj_6 : Eset 6 ∩ permSet ![0, 5, 1, 3, 4, 2] (Aset 1) = ∅ := by decide +kernel
theorem disj_7 : Eset 7 ∩ permSet ![0, 5, 1, 3, 4, 2] (Aset 1) = ∅ := by decide +kernel
theorem disj_8 : Eset 8 ∩ permSet ![0, 5, 1, 3, 4, 2] (Aset 1) = ∅ := by decide +kernel
theorem disj_11 : Eset 11 ∩ permSet ![4, 5, 2, 3, 0, 1] (Aset 3) = ∅ := by decide +kernel
theorem disj_17 : Eset 17 ∩ permSet ![0, 1, 2, 3, 4, 5] (Aset 3) = ∅ := by decide +kernel
theorem disj_18 : Eset 18 ∩ permSet ![0, 1, 2, 3, 4, 5] (Aset 3) = ∅ := by decide +kernel
theorem disj_19 : Eset 19 ∩ permSet ![1, 5, 2, 0, 4, 3] (Aset 8) = ∅ := by decide +kernel
theorem disj_20 : Eset 20 ∩ permSet ![5, 1, 2, 3, 4, 0] (Aset 2) = ∅ := by decide +kernel
theorem disj_24 : Eset 24 ∩ permSet ![2, 5, 0, 1, 4, 3] (Aset 5) = ∅ := by decide +kernel
theorem disj_26 : Eset 26 ∩ permSet ![0, 1, 2, 3, 4, 5] (Aset 2) = ∅ := by decide +kernel
theorem disj_27 : Eset 27 ∩ permSet ![0, 1, 5, 3, 4, 2] (Aset 1) = ∅ := by decide +kernel

/-- **Theorem catalogue-reduction (ii).** For each of the `17` indices there are a permutation
`π` of the free ends and a realisable atomic colour set `𝓐ⱼ`, `j ∈ {1, 2, 3, 5, 8}`, with
`𝓔ᵢ ∩ π(𝓐ⱼ) = ∅`; the image `π(𝓐ⱼ)` is realisable as well. -/
theorem catalogue_ii {i : ℕ} (hi : SeventeenIdx i) :
    ∃ π : Equiv.Perm (Fin 6), ∃ j, AtomIdx j ∧ Realisable (Aset j) ∧
      Realisable (permSet π (Aset j)) ∧ Eset i ∩ permSet π (Aset j) = ∅ := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact entryII ![0, 1, 4, 3, 2, 5] (by decide) (Or.inl rfl) disj_0
  · exact entryII ![0, 5, 2, 3, 4, 1] (by decide) (Or.inl rfl) disj_1
  · exact entryII ![0, 1, 2, 3, 4, 5] (by decide) (Or.inl rfl) disj_2
  · exact entryII ![0, 1, 2, 3, 5, 4] (by decide) (Or.inl rfl) disj_3
  · exact entryII ![0, 1, 2, 3, 4, 5] (by decide) (Or.inl rfl) disj_4
  · exact entryII ![0, 5, 2, 3, 4, 1] (by decide) (Or.inl rfl) disj_5
  · exact entryII ![0, 5, 1, 3, 4, 2] (by decide) (Or.inl rfl) disj_6
  · exact entryII ![0, 5, 1, 3, 4, 2] (by decide) (Or.inl rfl) disj_7
  · exact entryII ![0, 5, 1, 3, 4, 2] (by decide) (Or.inl rfl) disj_8
  · exact entryII ![4, 5, 2, 3, 0, 1] (by decide) (Or.inr (Or.inr (Or.inl rfl))) disj_11
  · exact entryII ![0, 1, 2, 3, 4, 5] (by decide) (Or.inr (Or.inr (Or.inl rfl))) disj_17
  · exact entryII ![0, 1, 2, 3, 4, 5] (by decide) (Or.inr (Or.inr (Or.inl rfl))) disj_18
  · exact entryII ![1, 5, 2, 0, 4, 3] (by decide) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) disj_19
  · exact entryII ![5, 1, 2, 3, 4, 0] (by decide) (Or.inr (Or.inl rfl)) disj_20
  · exact entryII ![2, 5, 0, 1, 4, 3] (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) disj_24
  · exact entryII ![0, 1, 2, 3, 4, 5] (by decide) (Or.inr (Or.inl rfl)) disj_26
  · exact entryII ![0, 1, 5, 3, 4, 2] (by decide) (Or.inl rfl) disj_27

/-! ## Part (iii): the set `𝓔₂₅` (Proposition e25) -/

/-- `τ = (1, 4, 5, 6, 3, 2)`. -/
def tauF : Fin 6 → Fin 6 := ![0, 3, 4, 5, 2, 1]

noncomputable def tau : Equiv.Perm (Fin 6) := Equiv.ofBijective tauF (by decide)

/-- Equation (e25-comp): `Ω \ 𝓔₂₅ = τ(𝓔₁₅)`. -/
theorem e25_comp : Finset.univ \ Eset 25 = permSet tau (Eset 15) := by
  show Finset.univ \ Eset 25 = permSet tauF (Eset 15)
  decide +kernel

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
  {H : LoopMultigraph V E} {H' : LoopMultigraph V' E'}

/-- **Proposition e25.** No colourable ordered cubic `6`-pole `Q` satisfies
`Col(Q) ∩ ψ(𝓔₂₅) = ∅` for a permutation `ψ` of the free ends. -/
theorem e25_not_disjoint {Q : Pole H 6} (hl : Q.AllLive) {g : E → Color} (hg : Q.IsColouring g)
    (ψ : Equiv.Perm (Fin 6)) : ¬ Disjoint Q.Col (permSet ψ (Eset 25)) := by
  intro hd
  have hsub : Q.Col ⊆ permSet (ψ.trans tau) (Eset 15) := by
    have h1 : Q.Col ⊆ Finset.univ \ permSet ψ (Eset 25) :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd⟩
    rw [← permSet_compl, e25_comp, permSet_permSet] at h1
    exact h1
  set κ := ψ.trans tau
  have hsub' : (Q.reorderBy κ.symm).Col ⊆ Eset 15 := by
    rw [Q.Col_reorderBy hl, ← permSet_symm_permSet κ (Eset 15)]
    exact permSet_mono _ hsub
  exact Pole.five_obstructions (Q.allLive_reorderBy hl κ.symm) (Or.inr (Or.inr (Or.inl rfl)))
    hsub' g ((Q.isColouring_reorderBy κ.symm).mpr hg)

/-- **Proposition e25, consequence.** No ordered cubic `6`-pole `P` with `𝓔₂₅ ⊆ Col(P)` is
colour-disjoint from a colourable `6`-pole. -/
theorem e25_not_colourDisjoint {P : Pole H 6} (hP : Eset 25 ⊆ P.Col) {Q : Pole H' 6}
    (hl : Q.AllLive) {g : E' → Color} (hg : Q.IsColouring g) : ¬ ColourDisjoint P Q := by
  intro hd
  refine e25_not_disjoint hl hg (Equiv.refl _) ?_
  rw [show ((Equiv.refl (Fin 6) : Equiv.Perm (Fin 6)) : Fin 6 → Fin 6) = id from rfl, permSet_id]
  exact (Finset.disjoint_of_subset_left hP hd).symm

/-! ## Part (iv): three complementary pairs -/

/-- `ρ = (3, 4, 6, 5, 1, 2)`. -/
def rhoF : Fin 6 → Fin 6 := ![2, 3, 5, 4, 0, 1]

noncomputable def rho : Equiv.Perm (Fin 6) := Equiv.ofBijective rhoF (by decide)

/-- `σ = (3, 4, 5, 6, 2, 1)`. -/
def sigmaF : Fin 6 → Fin 6 := ![2, 3, 4, 5, 1, 0]

noncomputable def sigma : Equiv.Perm (Fin 6) := Equiv.ofBijective sigmaF (by decide)

/-- Equation (three-comp), first identity: `ρ(𝓔₂₃) = Ω \ 𝓔₉`. -/
theorem comp_23_9 : permSet rho (Eset 23) = Finset.univ \ Eset 9 := by
  show permSet rhoF (Eset 23) = Finset.univ \ Eset 9
  decide +kernel

/-- Equation (three-comp), second identity: `ρ(𝓔₂₂) = Ω \ 𝓔₁₀`. -/
theorem comp_22_10 : permSet rho (Eset 22) = Finset.univ \ Eset 10 := by
  show permSet rhoF (Eset 22) = Finset.univ \ Eset 10
  decide +kernel

/-- Equation (three-comp), third identity: `σ(𝓔₂₁) = Ω \ 𝓔₁₂`. -/
theorem comp_21_12 : permSet sigma (Eset 21) = Finset.univ \ Eset 12 := by
  show permSet sigmaF (Eset 21) = Finset.univ \ Eset 12
  decide +kernel

theorem compl_symm {X Y : ColourSet} (κ : Equiv.Perm (Fin 6))
    (h : permSet κ X = Finset.univ \ Y) : Finset.univ \ X = permSet κ.symm Y := by
  calc Finset.univ \ X = Finset.univ \ permSet κ.symm (permSet κ X) := by
        rw [permSet_symm_permSet]
    _ = Finset.univ \ permSet κ.symm (Finset.univ \ Y) := by rw [h]
    _ = Finset.univ \ (Finset.univ \ permSet κ.symm Y) := by rw [permSet_compl]
    _ = permSet κ.symm Y := Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)

/-- The complement of each of the six sets is an image of one of them. -/
theorem compl_partner {i : ℕ} (hi : SixIdx i) :
    ∃ κ : Equiv.Perm (Fin 6), ∃ i', SixIdx i' ∧ Finset.univ \ Eset i = permSet κ (Eset i') := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rho, 23, Or.inr (Or.inr (Or.inr (Or.inl rfl))), comp_23_9.symm⟩
  · exact ⟨rho, 22, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), comp_22_10.symm⟩
  · exact ⟨sigma, 21, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), comp_21_12.symm⟩
  · exact ⟨rho.symm, 9, Or.inl rfl, compl_symm rho comp_23_9⟩
  · exact ⟨rho.symm, 10, Or.inr (Or.inl rfl), compl_symm rho comp_22_10⟩
  · exact ⟨sigma.symm, 12, Or.inr (Or.inr (Or.inl rfl)), compl_symm sigma comp_21_12⟩

/-- **Proposition exact-partners**, first part: a colourable pole with `Col(P) ⊆ 𝓩` has
`Col(P) = 𝓩`. -/
theorem exact_partners_left {i : ℕ} (hi : SixIdx i) {P : Pole H 6} (hl : P.AllLive)
    {g : E → Color} (hg : P.IsColouring g) (hsub : P.Col ⊆ Eset i) : P.Col = Eset i :=
  (six_minimal hi).2 _ hsub (P.kempeClosed_Col hl hg)

/-- **Proposition exact-partners.** Let `𝓩` be one of the six sets and `P` a colourable pole with
`Col(P) ⊆ 𝓩`.  Then `Col(P) = 𝓩`, and every colourable pole `Q` colour-disjoint from `P` has
`Col(Q) = Ω \ 𝓩`. -/
theorem exact_partners {i : ℕ} (hi : SixIdx i) {P : Pole H 6} (hl : P.AllLive) {g : E → Color}
    (hg : P.IsColouring g) (hsub : P.Col ⊆ Eset i) :
    P.Col = Eset i ∧ ∀ {Q : Pole H' 6}, Q.AllLive → ∀ {g' : E' → Color}, Q.IsColouring g' →
      ColourDisjoint P Q → Q.Col = Finset.univ \ Eset i := by
  have hP := exact_partners_left hi hl hg hsub
  refine ⟨hP, fun {Q} hlQ {g'} hg' hd ↦ ?_⟩
  obtain ⟨κ, i', hi', hκ⟩ := compl_partner hi
  have hQ : Q.Col ⊆ permSet κ (Eset i') := by
    rw [← hκ]
    exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hP ▸ hd.symm⟩
  have hQ' : (Q.reorderBy κ.symm).Col ⊆ Eset i' := by
    rw [Q.Col_reorderBy hlQ, ← permSet_symm_permSet κ (Eset i')]
    exact permSet_mono _ hQ
  have hEq := exact_partners_left hi' (Q.allLive_reorderBy hlQ κ.symm)
    ((Q.isColouring_reorderBy κ.symm).mpr hg') hQ'
  rw [Q.Col_reorderBy hlQ] at hEq
  rw [hκ, ← hEq, permSet_permSet_symm]

/-! ## Theorem catalogue-reduction -/

/-- **Theorem catalogue-reduction.** The `29` sets `𝓔₀, …, 𝓔₂₈` fall into four classes
(`classes_partition`):
(i) for `i ∈ {13, 14, 15, 16, 28}` no colourable pole has `Col(P) ⊆ 𝓔ᵢ`;
(ii) for the `17` indices of `SeventeenIdx`, `𝓔ᵢ ∩ π(𝓐ⱼ) = ∅` for a permutation `π` and a
realisable `𝓐ⱼ`, `j ∈ {1, 2, 3, 5, 8}`;
(iii) `Ω \ 𝓔₂₅ = τ(𝓔₁₅)`, and no pole `P` with `𝓔₂₅ ⊆ Col(P)` is colour-disjoint from a
colourable pole;
(iv) `ρ(𝓔₂₃) = Ω \ 𝓔₉`, `ρ(𝓔₂₂) = Ω \ 𝓔₁₀`, `σ(𝓔₂₁) = Ω \ 𝓔₁₂`, and for each of the six sets
`𝓩`, a colourable `P` with `Col(P) ⊆ 𝓩` has `Col(P) = 𝓩`, and every colourable `Q`
colour-disjoint from `P` has `Col(Q) = Ω \ 𝓩`. -/
theorem catalogue_reduction :
    (∀ i, FiveIdx i → ∀ P : Pole H 6, P.AllLive → P.Col ⊆ Eset i → ∀ g, ¬ P.IsColouring g) ∧
    (∀ i, SeventeenIdx i → ∃ π : Equiv.Perm (Fin 6), ∃ j, AtomIdx j ∧ Realisable (Aset j) ∧
      Eset i ∩ permSet π (Aset j) = ∅) ∧
    (Omega \ Eset 25 = permSet tau (Eset 15) ∧
      ∀ P : Pole H 6, Eset 25 ⊆ P.Col → ∀ Q : Pole H' 6, Q.AllLive → ∀ g, Q.IsColouring g →
        ¬ ColourDisjoint P Q) ∧
    (permSet rho (Eset 23) = Omega \ Eset 9 ∧ permSet rho (Eset 22) = Omega \ Eset 10 ∧
      permSet sigma (Eset 21) = Omega \ Eset 12 ∧
      ∀ i, SixIdx i → ∀ P : Pole H 6, P.AllLive → ∀ g, P.IsColouring g → P.Col ⊆ Eset i →
        P.Col = Eset i ∧ ∀ Q : Pole H' 6, Q.AllLive → ∀ g', Q.IsColouring g' →
          ColourDisjoint P Q → Q.Col = Omega \ Eset i) := by
  refine ⟨fun i hi P hl h g ↦ P.five_obstructions hl hi h g, fun i hi ↦ ?_,
    ⟨e25_comp, fun P hP Q hl g hg ↦ e25_not_colourDisjoint hP hl hg⟩,
    comp_23_9, comp_22_10, comp_21_12, fun i hi P hl g hg hsub ↦ ?_⟩
  · obtain ⟨π, j, hj, hr, -, hd⟩ := catalogue_ii hi
    exact ⟨π, j, hj, hr, hd⟩
  · obtain ⟨h1, h2⟩ := exact_partners (H' := H') hi hl hg hsub
    exact ⟨h1, fun Q hlQ g' hg' hd ↦ h2 hlQ hg' hd⟩

end SixPoles
end GraphPuzzles
