module

public import GraphPuzzles.GroupColourings.Subconfigs
public import GraphPuzzles.GroupColourings.StartingData

@[expose] public section

/-!
# Corollary 4.3 of GP V.3: transferring a `ℤ₃ × ℤ₃`-colouring to another exceptional group

Let `c` be a proper `ℤ₃ × ℤ₃`-colouring of a cubic graph `G` that is not `3`-edge-colourable,
let `𝓞` be the set of blocks of `C(ℤ₃ × ℤ₃)` that are not the set of colours at any vertex,
and let `A` be `ℤ₄ × ℤ₂`, `ℤ₁₀` or `ℤ₁₁`.  A mapping `ψ` of the colours such that `ψ ∘ c` is a
proper `A`-colouring exists if and only if `𝓞` contains a triangle.

The mapping `ψ` is taken on all of `ℤ₃ × ℤ₃`; its values off the colours used by `c` play no
role, so this is the same as a mapping on the set of colours used by `c`.
-/

namespace GraphPuzzles.GroupColourings

open Finset LoopMultigraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `G` is `3`-edge-colourable: it has a colouring by the configuration `I` (three colours, the
three half-edges at every vertex coloured differently). -/
def IsThreeEdgeColourable (G : LoopMultigraph V E) : Prop :=
  ∃ c : E → Fin 3, IsConfigColouring G configI c

/-- The blocks used by a colouring: the sets of colours at the vertices. -/
def usedBlocks {P : Type*} [DecidableEq P] (G : LoopMultigraph V E) (c : E → P) :
    Finset (Finset P) :=
  Finset.univ.image (colourSet G c)

theorem usedBlocks_subset_C33 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    {c : E → Pt} (hc : IsProperColouring G c) : usedBlocks G c ⊆ C33 := by
  intro b hb
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
  exact ((isProperColouring_iff_isConfigColouring_C33 G hcubic c).mp hc v).2

/-- `ψ ∘ c` is a proper `A`-colouring exactly when `ψ` is a homomorphism from the used
blocks to `C(A)`. -/
theorem isProperColouring_comp_iff (G : LoopMultigraph V E) {c : E → Pt}
    (hc : IsProperColouring G c) {A : Type*} [AddCommGroup A] (ψ : Pt → A) :
    IsProperColouring G (fun e ↦ ψ (c e)) ↔ IsHomToC A (usedBlocks G c) ψ := by
  classical
  have hinj : ∀ v, Set.InjOn (fun h : G.halfEdgesAt v ↦ c h.1.1)
      (↑(Finset.univ : Finset (G.halfEdgesAt v)) : Set (G.halfEdgesAt v)) :=
    fun v h₁ _ h₂ _ h ↦ hc.2.2 v h₁ h₂ h
  have hsum : ∀ v, ∑ y ∈ colourSet G c v, ψ y = ∑ h : G.halfEdgesAt v, ψ (c h.1.1) := by
    intro v
    rw [colourSet, Finset.sum_image (hinj v)]
  constructor
  · intro hp b hb
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨?_, ?_, ?_⟩
    · intro y hy z hz hyz
      obtain ⟨h₁, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h₂, -, rfl⟩ := Finset.mem_image.mp hz
      rw [hp.2.2 v h₁ h₂ hyz]
    · intro y hy
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hy
      exact hp.1 h.1.1
    · rw [hsum v]; exact hp.2.1 v
  · intro hh
    have hmem : ∀ v (h : G.halfEdgesAt v), c h.1.1 ∈ colourSet G c v :=
      fun v h ↦ Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩
    have hb : ∀ v, colourSet G c v ∈ usedBlocks G c :=
      fun v ↦ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    refine ⟨fun e ↦ ?_, fun v ↦ ?_, fun v h₁ h₂ h ↦ ?_⟩
    · let h : G.halfEdgesAt (G.endAt e 0) := ⟨(e, 0), rfl⟩
      exact (hh _ (hb _)).2.1 _ (hmem _ h)
    · rw [← hsum v]; exact (hh _ (hb v)).2.2
    · exact hc.2.2 v h₁ h₂ ((hh _ (hb v)).1 _ (hmem v h₁) _ (hmem v h₂) h)

/-- The used blocks of a proper `ℤ₃ × ℤ₃`-colouring of a graph that is not `3`-edge-colourable
form a configuration of class `2`. -/
theorem isClassTwo_usedBlocks (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hn : ¬ IsThreeEdgeColourable G) {c : E → Pt} : IsClassTwo (usedBlocks G c) := by
  classical
  refine ⟨?_, ?_⟩
  · by_contra hS
    apply hn
    refine ⟨fun _ ↦ 0, fun v ↦ ?_⟩
    exact absurd ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩ hS
  · rintro ⟨φ, hφ⟩
    apply hn
    refine ⟨fun e ↦ φ (c e), fun v ↦ ?_⟩
    have himg : Finset.univ.image (fun h : G.halfEdgesAt v ↦ φ (c h.1.1)) = Finset.univ := by
      have := hφ (colourSet G c v) (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
      rw [configI, Finset.mem_singleton] at this
      rw [← this, colourSet, Finset.image_image]
      rfl
    have hsurj : Function.Surjective (fun h : G.halfEdgesAt v ↦ φ (c h.1.1)) := by
      intro j
      have hj : j ∈ Finset.univ.image (fun h : G.halfEdgesAt v ↦ φ (c h.1.1)) := by
        rw [himg]; exact Finset.mem_univ _
      obtain ⟨h, -, hh⟩ := Finset.mem_image.mp hj
      exact ⟨h, hh⟩
    have hcard : Fintype.card (G.halfEdgesAt v) = Fintype.card (Fin 3) := by
      rw [Fintype.card_fin]; exact hcubic v
    refine ⟨((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩).1, ?_⟩
    rw [himg]; exact Finset.mem_singleton_self _

/-- The transfer criterion for one group `A`, given parts (iii) and (iv) of Theorem 1.2. -/
theorem transfer_of_groups (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hn : ¬ IsThreeEdgeColourable G) {c : E → Pt} (hc : IsProperColouring G c)
    {A : Type*} [AddCommGroup A]
    (hiii : ∀ {S : Finset (Finset Pt)} {x : Pt}, x ≠ 0 → (∀ b ∈ C33 \ S, x ∈ b) →
      ¬ ∃ φ : Pt → A, IsHomToC A S φ)
    (hiv : ∀ {S : Finset (Finset Pt)}, S ⊆ C33 → IsClassTwo S → HasTriangle (C33 \ S) →
      ∃ φ : Pt → A, IsHomToC A S φ) :
    (∃ ψ : Pt → A, IsProperColouring G (fun e ↦ ψ (c e))) ↔
      HasTriangle (C33 \ usedBlocks G c) := by
  have hS := usedBlocks_subset_C33 G hcubic hc
  have h2 := isClassTwo_usedBlocks G hcubic hn (c := c)
  simp only [isProperColouring_comp_iff G hc]
  constructor
  · intro hψ
    by_contra ht
    have hx := subconfigs_ii hS h2
    have hcom : HasCommonPoint (C33 \ usedBlocks G c) := by
      rcases hx with h | h
      · exact h.1
      · exact absurd h.1 ht
    obtain ⟨x, hx0, hxb⟩ := hcom
    exact hiii hx0 hxb hψ
  · intro ht
    exact hiv hS h2 ht

/-- **Corollary 4.3 (transfer).** Let `c` be a proper `ℤ₃ × ℤ₃`-colouring of a cubic graph that
is not `3`-edge-colourable, and let `𝓞` be the set of blocks of `C(ℤ₃ × ℤ₃)` that are not the
set of colours at any vertex.  For each of `A = ℤ₄ × ℤ₂`, `ℤ₁₀`, `ℤ₁₁` there is a mapping `ψ`
with `ψ ∘ c` a proper `A`-colouring if and only if `𝓞` contains a triangle. -/
theorem transfer (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hn : ¬ IsThreeEdgeColourable G) {c : E → Pt} (hc : IsProperColouring G c) :
    ((∃ ψ : Pt → ZMod 4 × ZMod 2, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) ∧
      ((∃ ψ : Pt → ZMod 10, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) ∧
      ((∃ ψ : Pt → ZMod 11, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) :=
  ⟨transfer_of_groups G hcubic hn hc (fun hx0 hx ↦ (subconfigs_iii_groups hx0 hx).1)
      (fun hS h2 ht ↦ (subconfigs_iv hS h2 ht).2.1),
    transfer_of_groups G hcubic hn hc (fun hx0 hx ↦ (subconfigs_iii_groups hx0 hx).2.1)
      (fun hS h2 ht ↦ (subconfigs_iv hS h2 ht).2.2.1),
    transfer_of_groups G hcubic hn hc (fun hx0 hx ↦ (subconfigs_iii_groups hx0 hx).2.2)
      (fun hS h2 ht ↦ (subconfigs_iv hS h2 ht).2.2.2)⟩

end GraphPuzzles.GroupColourings
