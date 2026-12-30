module

public import GraphPuzzles.NineHalves.S6Statements
public import GraphPuzzles.NineHalves.S2SymBasic
public import GraphPuzzles.NineHalves.S2Statements
public import GraphPuzzles.NineHalves.S2NumMain
public import GraphPuzzles.NineHalves.S2GenMain
public import GraphPuzzles.NineHalves.S2FiveMain

@[expose] public section

/-!
# Substantial cuts and the region: single facts

* The full labels, the parts on the rims and the long path of a vertex set under the exchange of the
  rims and under a renaming of the labels.
* `IsSubstantial` under the complement, `reverse`, `swap` and `relabel`; the shape of a shore of a
  substantial cut (`IsSubstantial.shape`).
* `IsRegion` under `reverse`, `swap` and `relabel`, and its consequences that do not need v1 Lemma 4.6.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S6Reg

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ}

/-! ### Vertex sets under the two bijections of the vertices -/

theorem onRim_map_swapV (X : Finset (Frame.Vertex n)) (c : Bool) :
    Frame.onRim c (X.map (Frame.swapV n).toEmbedding) = Frame.onRim (!c) X := by
  ext u
  rw [S2Cut.mem_onRim, S2Cut.mem_onRim, S2Sym.mem_map_swapV]

theorem fullLabels_map_swapV (X : Finset (Frame.Vertex n)) :
    Frame.fullLabels (X.map (Frame.swapV n).toEmbedding) = Frame.fullLabels X := by
  ext u
  rw [S2Cut.mem_fullLabels, S2Cut.mem_fullLabels, S2Sym.mem_map_swapV, S2Sym.mem_map_swapV]
  exact and_comm

theorem fullLabels_univ : Frame.fullLabels (Finset.univ : Finset (Frame.Vertex n)) = Finset.univ := by
  ext u
  simp [S2Cut.mem_fullLabels]

/-- The split label and the rim of the long path are unique. -/
theorem isLongPath_unique {X : Finset (Frame.Vertex n)} {c c' : Bool} {t t' : Fin n}
    (h : Frame.IsLongPath X c t) (h' : Frame.IsLongPath X c' t') : c = c' ∧ t = t' := by
  have ht : t = t' := (h'.1 t).1 ((h.1 t).2 rfl)
  subst ht
  refine ⟨?_, rfl⟩
  have hs := (h.1 t).2 rfl
  have h1 := h.2
  have h2 := h'.2
  unfold Frame.IsSplit at hs
  cases c <;> cases c' <;> first | rfl | exact absurd (by tauto) hs

variable [NeZero n] (F : Frame n)

/-! ### Substantial cuts -/

variable {F} in
theorem IsSubstantial.compl {Z : Finset (Frame.Vertex n)} (h : F.IsSubstantial Z) :
    F.IsSubstantial Zᶜ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, h5, h6⟩ := S2Gen.preSubmodStatement _ _ F.graph Z Z
  exact ⟨h6.2 h1, h5.trans h2, h4, by rwa [compl_compl]⟩

/-- A shore of a cut with five edges has odd order. -/
theorem odd_card_of_cutCard {Z : Finset (Frame.Vertex n)} (h : cutCard F.graph Z = 5) :
    Odd Z.card := by
  have h1 := ((S2Gen.preParityStatement _ _ F.graph (S2Num.degree_graph F)).2 Z).1
  rw [h] at h1
  exact Nat.not_even_iff_odd.1 fun k ↦ absurd (h1.1 k) (by decide)

variable {F} in
theorem IsSubstantial.odd {Z : Finset (Frame.Vertex n)} (h : F.IsSubstantial Z) : Odd Z.card :=
  odd_card_of_cutCard F h.2.1

variable {F} in
/-- By v1 Lemma 4.6 a shore of a substantial cut of a counterexample has at least nine vertices. -/
theorem IsSubstantial.nine_le (hSeven : AcSevenStatement) (hF : F.IsCounter)
    {Z : Finset (Frame.Vertex n)} (h : F.IsSubstantial Z) : 9 ≤ Z.card := by
  have h1 := hSeven n F hF Z h.1 h.2.1
  have h2 := h.2.2.1
  obtain ⟨k, hk⟩ := IsSubstantial.odd h
  omega

variable {F} in
theorem isSubstantial_reverse (c : Bool) (Z : Finset (Frame.Vertex n)) :
    (F.reverse c).IsSubstantial Z ↔ F.IsSubstantial Z := by
  unfold Frame.IsSubstantial
  rw [S2Sym.isCyclicCut_reverse, S2Sym.cutCard_reverse]

theorem isSubstantial_swap (Z : Finset (Frame.Vertex n)) :
    F.swap.IsSubstantial (Z.map (Frame.swapV n).toEmbedding) ↔ F.IsSubstantial Z := by
  unfold Frame.IsSubstantial
  rw [S2Sym.isCyclicCut_swap, S2Sym.cutCard_swap, Finset.card_compl, Finset.card_compl,
    Finset.card_map]

variable {F} in
/-- The shape of a shore `Z` of a substantial cut, with `I = Frame.fullLabels Z`. -/
theorem IsSubstantial.shape {Z : Finset (Frame.Vertex n)} (h : F.IsSubstantial Z)
    (hcyc : NoCyclicCutBelow F.graph 5) (hn : 7 ≤ n) :
    Z.card = 2 * (Frame.fullLabels Z).card + 1 ∧ ∃ c t, Frame.IsLongPath Z c t ∧
      t ∉ Frame.fullLabels Z ∧ Frame.onRim c Z = insert t (Frame.fullLabels Z) ∧
      Frame.onRim (!c) Z = Frame.fullLabels Z ∧
      F.IsInterval c (insert t (Frame.fullLabels Z)) ∧ F.IsInterval (!c) (Frame.fullLabels Z) ∧
      F.succ c t ∈ Frame.fullLabels Z ∧ F.pred c t ∈ Frame.fullLabels Z ∧
      Z = insert (c, t) (Frame.lift (Frame.fullLabels Z)) := by
  obtain ⟨-, -, hint, c, t, h1, h2, h3, h4, h5, h6, -⟩ :=
    S2Five.preFivecutStatement n F hcyc hn Z h.1 h.2.1
  obtain ⟨-, -, -, h7, h8⟩ := S2Five.preLongPathStatement n Z c t h1
  exact ⟨h7, c, t, h1, h2, h3, h4, h3 ▸ (hint c).1, h4 ▸ (hint (!c)).1, h5, h6, h8⟩

/-- The labels that are full in the complement of a shore with split label `t`. -/
theorem fullLabels_compl {Z : Finset (Frame.Vertex n)} {c : Bool} {t : Fin n}
    (h : Frame.IsLongPath Z c t) :
    Frame.IsLongPath Zᶜ (!c) t ∧ Frame.fullLabels Zᶜ = (insert t (Frame.fullLabels Z))ᶜ :=
  ⟨(S2Five.preLongPathStatement n Z c t h).1, (S2Five.preLongPathStatement n Z c t h).2.1⟩

/-! ### The region -/

variable {F}

variable {X : Finset (Frame.Vertex n)} {I : Finset (Fin n)}

/-- In the global case the region is the set of all labels. -/
theorem IsRegion.eq_univ (h : F.IsRegion X I) (hX : X = Finset.univ) : I = Finset.univ := by
  rw [h.full, hX, fullLabels_univ]

/-- A region exists. -/
theorem exists_isRegion (hF : F.IsCounter) : ∃ X I, F.IsRegion X I := by
  classical
  by_cases h : ∃ Z, F.IsSubstantial Z
  · obtain ⟨Z, hZ⟩ := h
    obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image (Finset.univ.filter F.IsSubstantial)
      Finset.card ⟨Z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ⟩⟩
    exact ⟨X, _, hF, rfl, .inl ⟨(Finset.mem_filter.1 hX).2, fun Y hY ↦
      hmin Y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hY⟩)⟩⟩
  · exact ⟨Finset.univ, _, hF, rfl, .inr ⟨not_exists.1 h, rfl⟩⟩

/-- Transfer of the region along a bijection of the vertices that preserves counterexamples and
substantial cuts. -/
theorem isRegion_map {F F' : Frame n} (f : Frame.Vertex n ≃ Frame.Vertex n)
    (hC : F'.IsCounter ↔ F.IsCounter)
    (hS : ∀ Z, F'.IsSubstantial (Z.map f.toEmbedding) ↔ F.IsSubstantial Z)
    {X : Finset (Frame.Vertex n)} {I I' : Finset (Fin n)}
    (hI : I' = Frame.fullLabels (X.map f.toEmbedding) ↔ I = Frame.fullLabels X) :
    F'.IsRegion (X.map f.toEmbedding) I' ↔ F.IsRegion X I := by
  have hsurj : ∀ Z : Finset (Frame.Vertex n), ∃ Y : Finset (Frame.Vertex n),
      Y.map f.toEmbedding = Z := fun Z ↦
    ⟨Z.map f.symm.toEmbedding, by ext v; simp [Finset.mem_map_equiv]⟩
  have hall : ∀ P : Finset (Frame.Vertex n) → Prop,
      (∀ Z, P Z) ↔ ∀ Z : Finset (Frame.Vertex n), P (Z.map f.toEmbedding) := fun P ↦
    ⟨fun h Z ↦ h _, fun h Z ↦ by obtain ⟨Y, rfl⟩ := hsurj Z; exact h Y⟩
  have huniv : X.map f.toEmbedding = Finset.univ ↔ X = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, ← Finset.card_eq_iff_eq_univ, Finset.card_map]
  have hcases : ((F'.IsSubstantial (X.map f.toEmbedding) ∧
        ∀ Z, F'.IsSubstantial Z → (X.map f.toEmbedding).card ≤ Z.card) ∨
      ((∀ Z, ¬ F'.IsSubstantial Z) ∧ X.map f.toEmbedding = Finset.univ)) ↔
      ((F.IsSubstantial X ∧ ∀ Z, F.IsSubstantial Z → X.card ≤ Z.card) ∨
        ((∀ Z, ¬ F.IsSubstantial Z) ∧ X = Finset.univ)) := by
    rw [hall fun Z ↦ F'.IsSubstantial Z → (X.map f.toEmbedding).card ≤ Z.card,
      hall fun Z ↦ ¬ F'.IsSubstantial Z, huniv]
    simp only [hS, Finset.card_map]
  exact ⟨fun h ↦ ⟨hC.1 h.counter, hI.1 h.full, hcases.1 h.cases⟩,
    fun h ↦ ⟨hC.2 h.counter, hI.2 h.full, hcases.2 h.cases⟩⟩

variable (F X I)

theorem isRegion_reverse (c : Bool) : (F.reverse c).IsRegion X I ↔ F.IsRegion X I := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, h2, ?_⟩
  · exact (S2Sym.isCounter_reverse F c).1 h1
  · simpa only [isSubstantial_reverse] using h3
  · exact (S2Sym.isCounter_reverse F c).2 h1
  · simpa only [isSubstantial_reverse] using h3

theorem isRegion_swap :
    F.swap.IsRegion (X.map (Frame.swapV n).toEmbedding) I ↔ F.IsRegion X I :=
  isRegion_map (Frame.swapV n) (S2Sym.isCounter_swap F) (isSubstantial_swap F)
    (by rw [fullLabels_map_swapV])

end S6Reg
end NineHalves
end GraphPuzzles
