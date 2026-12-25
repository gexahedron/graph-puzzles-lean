module

public import GraphPuzzles.GroupColourings.KMPConfigs
public import GraphPuzzles.GroupColourings.QExists

@[expose] public section

/-!
# Remarks of Sections 1 and 2 (GP V.3)

* `C(A)` for a finite abelian group `A` (`CA`), and the proper `A`-colourings of a cubic graph
  are exactly its `C(A)`-colourings (`isProperColouring_iff_isConfigColouring_CA`); for
  `A = ℤ₃ × ℤ₃` this is `C33` (`C33_eq_CA`).
* The blocks of `C(ℤ₃ × ℤ₃)` are the eight lines of `AG(2,3)` avoiding the origin; they form
  four parallel pairs, and every non-zero point lies in exactly three of them.
* `C(ℤ₃ × ℤ₃)` contains copies of `A₅` and of the mitre, so Theorem 1.1 would follow from
  `A₅`-colourability (and so from the Five-Line Conjecture, by KMP+09, Theorem 3.2) and from
  the Mitre Conjecture (`properColouring_of_A5`, `properColouring_of_mitre`).
* Composing a colouring with a homomorphism gives a colouring (`IsHom.configColouring`); a
  configuration of class `1` admits a homomorphism to every configuration with a block of size
  `3` (`IsClassOne.exists_isHom`); hence a cubic graph that is not `3`-edge-colourable can be
  coloured only by configurations of class `2` (`isClassTwo_of_configColouring`).
* Section 2: three values of `ℤ₃` are all distinct or all equal if and only if they sum to `0`
  (`weak_iff`), and `deg_Q(C) = |V(C)|` (`qdeg_M_eq_card`).
-/

namespace GraphPuzzles.GroupColourings

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### `C(A)` -/

/-- The configuration `C(A)` of a finite abelian group: the three-element sets of non-zero
elements with sum zero. -/
def CA (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A] : Finset (Finset A) :=
  univ.powerset.filter fun t ↦ t.card = 3 ∧ (0 : A) ∉ t ∧ ∑ a ∈ t, a = 0

theorem mem_CA {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] (t : Finset A) :
    t ∈ CA A ↔ t.card = 3 ∧ (0 : A) ∉ t ∧ ∑ a ∈ t, a = 0 := by
  simp [CA]

/-- **Section 1.** The proper `A`-colourings of a cubic graph are exactly its
`C(A)`-colourings. -/
theorem isProperColouring_iff_isConfigColouring_CA {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) (c : E → A) :
    IsProperColouring G c ↔ IsConfigColouring G (CA A) c := by
  constructor
  · rintro ⟨h0, hs, hi⟩ v
    have hinj : Function.Injective (fun h : G.halfEdgesAt v ↦ c h.1.1) :=
      fun h₁ h₂ h ↦ hi v h₁ h₂ h
    refine ⟨hinj, (mem_CA _).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; exact hcubic v
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun h ↦ h0 _
    · rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]; exact hs v
  · intro hc
    refine ⟨?_, ?_, ?_⟩
    · intro e h0
      have he : c e ∈ Finset.univ.image
          (fun h : G.halfEdgesAt (G.endAt e 0) ↦ c h.1.1) :=
        Finset.mem_image.mpr ⟨⟨(e, 0), rfl⟩, Finset.mem_univ _, rfl⟩
      rw [h0] at he
      exact ((mem_CA _).mp (hc (G.endAt e 0)).2).2.1 he
    · intro v
      obtain ⟨hinj, hm⟩ := hc v
      have := ((mem_CA _).mp hm).2.2
      rwa [Finset.sum_image (fun x _ y _ h ↦ hinj h)] at this
    · intro v h₁ h₂ h
      exact (hc v).1 h

/-- `C33` is `C(ℤ₃ × ℤ₃)`. -/
theorem C33_eq_CA : C33 = CA (ZMod 3 × ZMod 3) := by decide +kernel

/-! ### The Möbius–Kantor configuration -/

/-- **Section 1.** The blocks of `C(ℤ₃ × ℤ₃)` are the eight lines of `AG(2,3)` that avoid the
origin; they form four parallel pairs (each block is disjoint from exactly one other block),
and every non-zero point lies in exactly three blocks. -/
theorem C33_structure :
    C33 = AG23.filter (fun t ↦ (0 : Pt) ∉ t) ∧ C33.card = 8 ∧
    (∀ b ∈ C33, (C33.filter fun b' ↦ Disjoint b b').card = 1) ∧
    ∀ x : Pt, x ≠ 0 → (C33.filter fun b ↦ x ∈ b).card = 3 := by
  refine ⟨by decide +kernel, C33_card, ?_, by decide +kernel⟩
  intro b hb
  obtain ⟨i, rfl⟩ := mem_C33.mp hb
  revert i
  decide +kernel

/-! ### Colourings and homomorphisms -/

section Hom

variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

theorem IsConfigColouring.mono {G : LoopMultigraph V E} {B B' : Finset (Finset P)} {c : E → P}
    (hc : IsConfigColouring G B c) (h : B ⊆ B') : IsConfigColouring G B' c :=
  fun v ↦ ⟨(hc v).1, h (hc v).2⟩

/-- **Section 1.** Composing a colouring of a cubic graph by `S` with a homomorphism
`S → T` gives a colouring by `T`, when the blocks of `T` have three points. -/
theorem IsHom.configColouring {G : LoopMultigraph V E} (hcubic : ∀ v, G.degree v = 3)
    {S : Finset (Finset P)} {T : Finset (Finset Q)} (hT : ∀ b ∈ T, b.card = 3) {φ : P → Q}
    (hφ : IsHom S T φ) {c : E → P} (hc : IsConfigColouring G S c) :
    IsConfigColouring G T (fun e ↦ φ (c e)) := by
  intro v
  have himg : (Finset.univ.image fun h : G.halfEdgesAt v ↦ φ (c h.1.1)) =
      (Finset.univ.image fun h : G.halfEdgesAt v ↦ c h.1.1).image φ := by
    rw [Finset.image_image]; rfl
  have hmem : (Finset.univ.image fun h : G.halfEdgesAt v ↦ φ (c h.1.1)) ∈ T := by
    rw [himg]; exact hφ _ (hc v).2
  refine ⟨?_, hmem⟩
  have hcard : (Finset.univ.image fun h : G.halfEdgesAt v ↦ φ (c h.1.1)).card =
      (Finset.univ : Finset (G.halfEdgesAt v)).card := by
    rw [hT _ hmem, Finset.card_univ]; exact (hcubic v).symm
  intro h₁ h₂ h
  exact Finset.card_image_iff.mp hcard (Finset.mem_coe.mpr (Finset.mem_univ h₁))
    (Finset.mem_coe.mpr (Finset.mem_univ h₂)) h

/-- **Section 1.** A configuration of class `1` admits a homomorphism to every configuration
that has a block of three points. -/
theorem IsClassOne.exists_isHom {S : Finset (Finset P)} (h : IsClassOne S)
    {T : Finset (Finset Q)} {b : Finset Q} (hb : b ∈ T) (hb3 : b.card = 3) :
    ∃ φ : P → Q, IsHom S T φ := by
  obtain ⟨-, ψ, hψ⟩ := h
  let e : Fin 3 ≃ b := (b.equivFinOfCardEq hb3).symm
  refine ⟨fun x ↦ (e (ψ x)).1, fun s hs ↦ ?_⟩
  have hs' : s.image ψ = Finset.univ := Finset.mem_singleton.mp (hψ s hs)
  have : s.image (fun x ↦ (e (ψ x)).1) = b := by
    have hc : s.image (fun x ↦ (e (ψ x)).1) = (s.image ψ).image (fun i ↦ (e i).1) := by
      rw [Finset.image_image]; rfl
    rw [hc, hs']
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
  rw [this]; exact hb

/-- **Section 1.** A cubic graph that is not `3`-edge-colourable can be coloured only by
configurations of class `2`. -/
theorem isClassTwo_of_configColouring {G : LoopMultigraph V E} (hcubic : ∀ v, G.degree v = 3)
    [Nonempty V] (hn : ¬ IsThreeEdgeColourable G) {S : Finset (Finset P)} {c : E → P}
    (hc : IsConfigColouring G S c) : IsClassTwo S := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨⟨_, (hc v).2⟩, fun ⟨ψ, hψ⟩ ↦ hn ⟨_, hψ.configColouring hcubic ?_ hc⟩⟩
  intro b hb
  rw [Finset.mem_singleton.mp hb]
  rfl

end Hom

/-! ### Copies of `A₅` and of the mitre in `C(ℤ₃ × ℤ₃)` -/

theorem nonempty_of_isIso {P : Type*} [DecidableEq P] {T : Finset (Finset P)}
    {S : Finset (Finset Pt)} (h : IsIso T S) (hS : (pointsOf S).Nonempty) : Nonempty P := by
  obtain ⟨φ, hφ, -⟩ := h
  obtain ⟨y, hy⟩ := hS
  obtain ⟨x, -, -⟩ := hφ.surjOn (Finset.mem_coe.mpr hy)
  exact ⟨x⟩

/-- **Section 1.** `C(ℤ₃ × ℤ₃)` contains a copy of `A₅` and a copy of the mitre. -/
theorem C33_contains_A5_mitre : A5 ⊆ C33 ∧ IsA5Config A5 ∧ Mx (2, 1) ⊆ C33 ∧
    IsMitreConfig (Mx (2, 1)) ∧ IsIso (Mx (2, 1)) mitre :=
  ⟨A5_subset_C33, isA5Config_A5, Mx_subset _, isMitreConfig_Mx, Mx_isIso_mitre (by decide)⟩

/-- **Section 1.** An `A₅`-colourable cubic graph has a proper `ℤ₃ × ℤ₃`-colouring. -/
theorem properColouring_of_A5 {P : Type*} [DecidableEq P] (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) {T : Finset (Finset P)} (hT : IsIso T A5) {c : E → P}
    (hc : IsConfigColouring G T c) : ∃ c' : E → Pt, IsProperColouring G c' := by
  have := nonempty_of_isIso hT ⟨(1, 0), by decide⟩
  obtain ⟨c', hc'⟩ := hT.configColouring hc
  exact ⟨c', (isProperColouring_iff_isConfigColouring_C33 G hcubic c').mpr
    (hc'.mono A5_subset_C33)⟩

/-- **Section 1.** A cubic graph with a colouring by the mitre has a proper
`ℤ₃ × ℤ₃`-colouring. -/
theorem properColouring_of_mitre {P : Type*} [DecidableEq P] (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) {T : Finset (Finset P)} (hT : IsIso T mitre) {c : E → P}
    (hc : IsConfigColouring G T c) : ∃ c' : E → Pt, IsProperColouring G c' := by
  have hT' : IsIso T (Mx (2, 1)) := hT.trans (Mx_isIso_mitre (by decide)).symm
  have := nonempty_of_isIso hT' ⟨(1, 0), by decide⟩
  obtain ⟨c', hc'⟩ := hT'.configColouring hc
  exact ⟨c', (isProperColouring_iff_isConfigColouring_C33 G hcubic c').mpr
    (hc'.mono (Mx_subset _))⟩

/-! ### Section 2 -/

/-- **Section 2, weak `3`-edge-colourings.** Three values of `ℤ₃` are either all distinct or
all equal if and only if their sum is `0`. -/
theorem weak_iff : ∀ a b c : ZMod 3,
    ((a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨ (a = b ∧ b = c)) ↔ a + b + c = 0 := by
  decide

/-- **Section 2.** `deg_Q(C) = |V(C)|` for every circuit `C` of `F`. -/
theorem qdeg_M_eq_card (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) {M : Finset E}
    (hM : ∀ v, G.degreeIn M v = 1) (C : Circ G M) :
    qdeg G M M C = (Finset.univ.filter fun v ↦ circ G M v = C).card := by
  obtain ⟨Fr⟩ := exists_frame G hcubic M hM
  rw [Fr.qdeg_eq M (Finset.Subset.refl _)]
  congr 1
  ext v
  simp [Fr.mE_mem v]

end GraphPuzzles.GroupColourings
