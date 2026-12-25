module

public import GraphPuzzles.SixPoles.Kempe

@[expose] public section

/-!
# Kempe switches of pole colourings

For a colouring `g` and a colour `γ ≠ 0`, the pole edges not coloured `γ` form a Kempe set.
Switching the two colours other than `γ` along the Kempe paths starting at a set `A` of
terminals gives a new colouring with the same Kempe set, hence the same paths; switching twice
returns `g`.  When `A` is closed under the partner involution, the boundary word changes by
`swapAt γ A`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace Pole

variable {H : LoopMultigraph V E} {k : ℕ} (P : Pole H k)

/-- The pole edges not coloured `γ`. -/
def kset (g : E → Color) (γ : Color) : Finset E := P.Es.filter fun e ↦ g e ≠ γ

/-- The Kempe pairing of the terminals for the colour `γ`. -/
noncomputable def pairing (g : E → Color) (γ : Color) : Fin k → Fin k := P.partner (P.kset g γ)

/-- The edges switched along the Kempe paths starting in `A`. -/
noncomputable def swEdges (g : E → Color) (γ : Color) (A : Finset (Fin k)) : Finset E :=
  A.biUnion (P.pathEdges (P.kset g γ))

/-- Switch the two colours other than `γ` along the Kempe paths starting in `A`. -/
noncomputable def switch (g : E → Color) (γ : Color) (A : Finset (Fin k)) : E → Color :=
  fun e ↦ if e ∈ P.swEdges g γ A then g e + γ else g e

variable {P}

private theorem colour_third : ∀ a b c γ : Color, (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ γ ≠ 0 ∧ a ≠ γ ∧
    b ≠ γ ∧ c ≠ γ ∧ b ≠ a ∧ c ≠ a) → b = c := by
  decide

private theorem add_eq_zero_iff' : ∀ x γ : Color, x + γ = 0 ↔ x = γ := by decide

private theorem add_eq_right_iff' : ∀ x γ : Color, x + γ = γ ↔ x = 0 := by decide

private theorem add_ne_self' : ∀ x γ : Color, γ ≠ 0 → x + γ ≠ x := by decide

theorem IsColouring.kempeSet {g : E → Color} (hg : P.IsColouring g) {γ : Color} (hγ : γ ≠ 0) :
    P.KempeSet (P.kset g γ) where
  sub := Finset.filter_subset _ _
  ex := by
    intro d hd hdS
    have hdS' := Finset.mem_filter.mp hdS
    have hne : g d.1 + γ ≠ 0 := fun h ↦ hdS'.2 ((add_eq_zero_iff' _ _).mp h)
    obtain ⟨d', hv, hc⟩ := hg.exists_half hd hne
    refine ⟨d', hv, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨P.inner_closed d' (hv ▸ hd), ?_⟩
      rw [hc]
      intro h
      exact hg.1 _ hdS'.1 ((add_eq_right_iff' _ _).mp h)
    · rintro rfl
      exact add_ne_self' _ _ hγ hc.symm
  uniq := by
    intro d d' d'' hd hdS hv' hd'S hv'' hd''S hne' hne''
    have hdS' := Finset.mem_filter.mp hdS
    have hd'S' := Finset.mem_filter.mp hd'S
    have hd''S' := Finset.mem_filter.mp hd''S
    have hba : g d'.1 ≠ g d.1 := fun h ↦ hne' (hg.2.2 d d' hd hv' h.symm).symm
    have hca : g d''.1 ≠ g d.1 := fun h ↦ hne'' (hg.2.2 d d'' hd hv'' h.symm).symm
    have hbc := colour_third _ _ _ γ ⟨hg.1 _ hdS'.1, hg.1 _ hd'S'.1, hg.1 _ hd''S'.1, hγ,
      hdS'.2, hd'S'.2, hd''S'.2, hba, hca⟩
    exact hg.2.2 d' d'' (hv' ▸ hd) (hv''.trans hv'.symm) hbc

variable {g : E → Color} {γ : Color}

theorem swEdges_sub (hg : P.IsColouring g) (hγ : γ ≠ 0) (A : Finset (Fin k)) :
    P.swEdges g γ A ⊆ P.kset g γ := by
  intro e he
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp he
  exact pathEdges_sub (hg.kempeSet hγ) t ht

theorem kset_switch (hg : P.IsColouring g) (hγ : γ ≠ 0) (A : Finset (Fin k)) :
    P.kset (P.switch g γ A) γ = P.kset g γ := by
  ext e
  unfold kset
  rw [Finset.mem_filter, Finset.mem_filter]
  unfold switch
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    split_ifs at h with hs
    · exact (Finset.mem_filter.mp (swEdges_sub hg hγ A hs)).2
    · exact h
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    split_ifs with hs
    · intro h'
      exact hg.1 e he ((add_eq_right_iff' _ _).mp h')
    · exact h

theorem swEdges_switch (hg : P.IsColouring g) (hγ : γ ≠ 0) (A : Finset (Fin k)) :
    P.swEdges (P.switch g γ A) γ A = P.swEdges g γ A := by
  unfold swEdges
  rw [kset_switch hg hγ]

theorem pairing_switch (hg : P.IsColouring g) (hγ : γ ≠ 0) (A : Finset (Fin k)) :
    P.pairing (P.switch g γ A) γ = P.pairing g γ := by
  unfold pairing
  rw [kset_switch hg hγ]

theorem switch_switch (hg : P.IsColouring g) (hγ : γ ≠ 0) (A : Finset (Fin k)) :
    P.switch (P.switch g γ A) γ A = g := by
  funext e
  have h := swEdges_switch hg hγ A
  show (if e ∈ P.swEdges (P.switch g γ A) γ A then P.switch g γ A e + γ
    else P.switch g γ A e) = g e
  rw [h]
  unfold switch
  split_ifs with hs
  · rw [add_assoc, color_add_self, add_zero]
  · rfl

theorem IsColouring.switch (hg : P.IsColouring g) (hγ : γ ≠ 0) (A : Finset (Fin k)) :
    P.IsColouring (P.switch g γ A) := by
  have KS := hg.kempeSet hγ
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    unfold Pole.switch
    split_ifs with hs
    · intro h
      exact (Finset.mem_filter.mp (swEdges_sub hg hγ A hs)).2 ((add_eq_zero_iff' _ _).mp h)
    · exact hg.1 e he
  · intro e he
    unfold Pole.switch
    rw [ite_eq_right (fun hs ↦ he (KS.sub (swEdges_sub hg hγ A hs)))]
    exact hg.2.1 e he
  · -- at an ordinary vertex the two `kset` half-edges are switched together
    have hpair : ∀ x y : HalfEdge E, H.vertex x ∈ P.inner → H.vertex y = H.vertex x →
        x.1 ∈ P.swEdges g γ A → g y.1 ≠ γ → y.1 ∈ P.swEdges g γ A := by
      intro x y hx hy hxs hyγ
      by_cases hxy : y = x
      · rw [hxy]; exact hxs
      obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hxs
      have hxS := pathEdges_sub KS t hxt
      have hyS : y.1 ∈ P.kset g γ :=
        Finset.mem_filter.mpr ⟨P.inner_closed y (hy ▸ hx), hyγ⟩
      exact Finset.mem_biUnion.mpr ⟨t, ht, mem_pathEdges_of_inner KS hx hxS hy hyS hxy hxt⟩
    intro d d' hd hdd' h
    unfold Pole.switch at h
    have hgd : g d.1 ≠ 0 := hg.1 _ (P.inner_closed d hd)
    have hgd' : g d'.1 ≠ 0 := hg.1 _ (P.inner_closed d' (hdd' ▸ hd))
    by_cases hs : d.1 ∈ P.swEdges g γ A <;> by_cases hs' : d'.1 ∈ P.swEdges g γ A
    · rw [ite_eq_left hs, ite_eq_left hs'] at h
      exact hg.2.2 d d' hd hdd' (add_right_cancel h)
    · rw [ite_eq_left hs, ite_eq_right hs'] at h
      by_cases hγ' : g d'.1 = γ
      · rw [hγ'] at h
        exact absurd ((add_eq_right_iff' _ _).mp h) hgd
      · exact absurd (hpair d d' hd hdd' hs hγ') hs'
    · rw [ite_eq_right hs, ite_eq_left hs'] at h
      by_cases hγ' : g d.1 = γ
      · rw [hγ'] at h
        exact absurd ((add_eq_right_iff' _ _).mp h.symm) hgd'
      · exact absurd (hpair d' d (hdd' ▸ hd) hdd'.symm hs' hγ') hs
    · rw [ite_eq_right hs, ite_eq_right hs'] at h
      exact hg.2.2 d d' hd hdd' h

/-- The pairing is an involution. -/
theorem pairing_involutive (hg : P.IsColouring g) (hγ : γ ≠ 0) (t : Fin k) :
    P.pairing g γ (P.pairing g γ t) = t := by
  have KS := hg.kempeSet hγ
  unfold pairing
  by_cases h : P.SLive (P.kset g γ) t
  · exact (partner_facts KS h).2.1
  · rw [partner_of_not_sLive KS h, partner_of_not_sLive KS h]

/-- The pairing fixes exactly the terminals of colour `0` or `γ`. -/
theorem compat_pairing (hg : P.IsColouring g) (hγ : γ ≠ 0) :
    Compat (P.pairing g γ) γ (P.bd g) := by
  have KS := hg.kempeSet hγ
  intro t
  unfold pairing
  by_cases h : P.SLive (P.kset g γ) t
  · have hne := partner_ne KS h
    obtain ⟨d, hd, hdS⟩ := h
    have hdS' := Finset.mem_filter.mp hdS
    rw [P.bd_eq hd hdS'.1]
    simp only [hne, false_iff, not_or]
    exact ⟨hg.1 _ hdS'.1, hdS'.2⟩
  · rw [partner_of_not_sLive KS h]
    simp only [true_iff]
    by_cases hl : P.Live t
    · obtain ⟨d, hd, hdE⟩ := hl
      rw [P.bd_eq hd hdE]
      right
      by_contra hγ'
      exact h ⟨d, hd, Finset.mem_filter.mpr ⟨hdE, hγ'⟩⟩
    · left; exact P.bd_of_not_live hl

/-- The boundary of a switched colouring, for a set of terminals closed under the pairing. -/
theorem bd_switch (hg : P.IsColouring g) (hγ : γ ≠ 0) {A : Finset (Fin k)}
    (hA : ∀ t ∈ A, P.pairing g γ t ∈ A) : P.bd (P.switch g γ A) = swapAt γ A (P.bd g) := by
  have KS := hg.kempeSet hγ
  funext s
  by_cases hl : P.Live s
  · obtain ⟨d, hd, hdE⟩ := hl
    rw [P.bd_eq (g := P.switch g γ A) hd hdE]
    have key : d.1 ∈ P.swEdges g γ A ↔ (s ∈ A ∧ g d.1 ≠ γ) := by
      constructor
      · intro hs
        obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hs
        refine ⟨?_, (Finset.mem_filter.mp (pathEdges_sub KS t hdt)).2⟩
        rcases eq_or_eq_partner_of_mem KS hd hdt with rfl | rfl
        · exact ht
        · exact hA t ht
      · rintro ⟨hs, hγ'⟩
        have hdS : d.1 ∈ P.kset g γ := Finset.mem_filter.mpr ⟨hdE, hγ'⟩
        exact Finset.mem_biUnion.mpr ⟨s, hs, start_mem_pathEdges KS hd hdS⟩
    unfold swapAt
    rw [P.bd_eq (g := g) hd hdE]
    unfold Pole.switch
    have h0 : g d.1 ≠ 0 := hg.1 _ hdE
    by_cases hs : d.1 ∈ P.swEdges g γ A
    · rw [ite_eq_left hs, ite_eq_left ⟨(key.mp hs).1, h0, (key.mp hs).2⟩]
    · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs (key.mpr ⟨h.1, h.2.2⟩))]
  · rw [P.bd_of_not_live hl]
    unfold swapAt
    rw [P.bd_of_not_live hl]
    simp

end Pole
end SixPoles
end GraphPuzzles
