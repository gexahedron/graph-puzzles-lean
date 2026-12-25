module

public import GraphPuzzles.CompatibleDecompositions.Faces

@[expose] public section

/-!
# From a basis face to a compatible partition (Proposition 2.5 of the paper)

`reduction_of_gapCondition` is the proof of Proposition 2.5 after the application of
Lemma 2.3: given selected positions with palettes satisfying rule (i) of Definition 2.2 and the
gap condition of Lemma 2.3, whose switch-column classes span `Q`, the colour classes of a
suitable proper colouring of `Γ` are even.

The colouring of the unselected positions is a list colouring: an unselected position next to
`s` selected positions has at most `2 - s` unselected neighbours, and the colours outside the
palettes of its selected neighbours number at least `4`, `2` or `1` for `s = 0, 1, 2` (the last
by the gap condition).  The paper colours the maximal runs of unselected positions in their
order along `Γ`; we colour them greedily in an arbitrary order, which uses the same bounds.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Greedy list colouring: if every vertex of `U` has fewer neighbours in `U` than colours in
its list, the vertices of `U` can be coloured properly from their lists. -/
theorem exists_listColouring (Γ : SimpleGraph E) [DecidableRel Γ.Adj] (L : E → Finset (Fin 4)) :
    ∀ U : Finset E, (∀ g ∈ U, (U.filter (Γ.Adj g)).card < (L g).card) →
      ∃ col : E → Fin 4, (∀ g ∈ U, col g ∈ L g) ∧
        ∀ g ∈ U, ∀ h ∈ U, Γ.Adj g h → col g ≠ col h := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | insert a s ha ih =>
    intro hdeg
    obtain ⟨col, hcolL, hcolP⟩ := ih (fun g hg ↦ by
      have h1 := hdeg g (Finset.mem_insert_of_mem hg)
      have h2 : (s.filter (Γ.Adj g)).card ≤ ((insert a s).filter (Γ.Adj g)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))
      omega)
    let forb := (s.filter (Γ.Adj a)).image col
    have hforb : forb.card < (L a).card := by
      have h1 := hdeg a (Finset.mem_insert_self a s)
      have h2 : (s.filter (Γ.Adj a)).card ≤ ((insert a s).filter (Γ.Adj a)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))
      have h3 : forb.card ≤ (s.filter (Γ.Adj a)).card := Finset.card_image_le
      omega
    obtain ⟨x, hxL, hxf⟩ : ∃ x ∈ L a, x ∉ forb := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card (show L a ⊆ forb from hcon)
      omega
    refine ⟨Function.update col a x, ?_, ?_⟩
    · intro g hg
      by_cases hga : g = a
      · subst hga; simpa using hxL
      · rw [Function.update_of_ne hga]
        exact hcolL g ((Finset.mem_insert.mp hg).resolve_left hga)
    · intro g hg h hh hgh
      by_cases hga : g = a <;> by_cases hha : h = a
      · subst hga; subst hha; exact (Γ.loopless.irrefl _ hgh).elim
      · subst hga
        have hhs : h ∈ s := (Finset.mem_insert.mp hh).resolve_left hha
        rw [Function.update_self, Function.update_of_ne hha]
        intro hx
        exact hxf (Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhs, hgh⟩, hx.symm⟩)
      · subst hha
        have hgs : g ∈ s := (Finset.mem_insert.mp hg).resolve_left hga
        rw [Function.update_self, Function.update_of_ne hga]
        intro hx
        exact hxf (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgs, hgh.symm⟩, hx⟩)
      · rw [Function.update_of_ne hga, Function.update_of_ne hha]
        exact hcolP g ((Finset.mem_insert.mp hg).resolve_left hga) h
          ((Finset.mem_insert.mp hh).resolve_left hha) hgh

namespace Palette

/-- The other colour of a palette. -/
noncomputable def other (p : Palette) (a : Fin 4) : Fin 4 :=
  if h : (p.1.erase a).Nonempty then (p.1.erase a).min' h else a

theorem other_mem {p : Palette} {a : Fin 4} (ha : a ∈ p.1) : other p a ∈ p.1 := by
  have hne : (p.1.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha, p.2]; decide
  simp only [other, dite_eq_left hne]
  exact Finset.mem_of_mem_erase (Finset.min'_mem _ hne)

theorem other_ne {p : Palette} {a : Fin 4} (ha : a ∈ p.1) : other p a ≠ a := by
  have hne : (p.1.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha, p.2]; decide
  simp only [other, dite_eq_left hne]
  exact Finset.ne_of_mem_erase (Finset.min'_mem _ hne)

/-- A colour of a palette. -/
noncomputable def first (p : Palette) : Fin 4 :=
  p.1.min' (by rw [← Finset.card_pos, p.2]; decide)

theorem first_mem (p : Palette) : first p ∈ p.1 := Finset.min'_mem _ _

/-- Two palettes that are not complementary have a common colour, so together they contain at
most three colours. -/
theorem card_union_le_three : ∀ p q : Palette, q ≠ compl p → (p.1 ∪ q.1).card ≤ 3 := by
  decide

theorem disjoint_compl (p : Palette) : Disjoint p.1 (compl p).1 := by
  rw [compl_val]; exact Finset.disjoint_sdiff

end Palette

namespace TransitionSystem

variable {G : LoopMultigraph V E} (T : TransitionSystem G)

open Classical in
/-- The colouring of Proposition 2.5 before switching: selected positions get a colour of their
palette, unselected positions avoid the palettes of their selected neighbours. -/
theorem exists_initial_colouring {I : Finset E} {p : E → Palette}
    (hcompl : ∀ i ∈ I, ∀ j ∈ I, T.conflict.Adj i j → p j = (p i).compl)
    (hgap : T.GapCondition I p) :
    ∃ c : E → Fin 4, ProperColouring T c ∧ (∀ i ∈ I, c i ∈ (p i).1) ∧
      ∀ g, g ∉ I → ∀ i ∈ I, T.conflict.Adj g i → c g ∉ (p i).1 := by
  let U : Finset E := Finset.univ \ I
  let L : E → Finset (Fin 4) := fun g ↦
    Finset.univ \ (I.filter (T.conflict.Adj g)).biUnion (fun i ↦ (p i).1)
  have hdeg : ∀ g ∈ U, (U.filter (T.conflict.Adj g)).card < (L g).card := by
    intro g hg
    have hgI : g ∉ I := (Finset.mem_sdiff.mp hg).2
    set A := I.filter (T.conflict.Adj g)
    set B := U.filter (T.conflict.Adj g)
    have hAB : A.card + B.card ≤ 2 := by
      rw [← Finset.card_union_of_disjoint]
      · refine le_trans (Finset.card_le_card ?_) (T.card_nbrs_le_two g)
        intro x hx
        rw [mem_nbrs]
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_filter.mp hx).2
        · exact (Finset.mem_filter.mp hx).2
      · rw [Finset.disjoint_left]
        intro x hxA hxB
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).2 (Finset.mem_filter.mp hxA).1
    have hL : (L g).card = 4 - (A.biUnion fun i ↦ (p i).1).card := by
      simp only [L]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      rfl
    have hbu : (A.biUnion fun i ↦ (p i).1).card ≤ 2 * A.card := by
      refine (Finset.card_biUnion_le).trans ?_
      rw [Finset.sum_congr rfl (fun i _ ↦ (p i).2), Finset.sum_const, smul_eq_mul, mul_comm]
    rcases Nat.lt_or_ge A.card 2 with hA | hA
    · omega
    · have hA2 : A.card = 2 := by omega
      have hB : B.card = 0 := by omega
      obtain ⟨i, j, hij, hAij⟩ := Finset.card_eq_two.mp hA2
      have hiA : i ∈ A := by rw [hAij]; simp
      have hjA : j ∈ A := by rw [hAij]; simp
      have hgap' := hgap g i j ⟨hgI, (Finset.mem_filter.mp hiA).1, (Finset.mem_filter.mp hjA).1,
        hij, (Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hjA).2⟩
      have h3 := Palette.card_union_le_three (p i) (p j) hgap'
      have : (A.biUnion fun i ↦ (p i).1) = (p i).1 ∪ (p j).1 := by
        rw [hAij, Finset.biUnion_insert, Finset.singleton_biUnion]
      rw [hB, hL, this]
      omega
  obtain ⟨col, hcolL, hcolP⟩ := exists_listColouring T.conflict L U hdeg
  let c : E → Fin 4 := fun e ↦ if e ∈ I then Palette.first (p e) else col e
  refine ⟨c, ?_, ?_, ?_⟩
  · intro e f hef
    by_cases he : e ∈ I <;> by_cases hf : f ∈ I
    · simp only [c, he, hf, ite_true]
      intro h
      have h1 := Palette.first_mem (p e)
      have h2 := Palette.first_mem (p f)
      rw [← h, hcompl e he f hf hef] at h2
      exact Finset.disjoint_left.mp (Palette.disjoint_compl (p e)) h1 h2
    · simp only [c, he, hf, ite_true, ite_false]
      intro h
      have hL := hcolL f (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf⟩)
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_filter, not_exists, not_and] at hL
      exact hL e ⟨he, hef.symm⟩ (h ▸ Palette.first_mem (p e))
    · simp only [c, he, hf, ite_true, ite_false]
      intro h
      have hL := hcolL e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩)
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_filter, not_exists, not_and] at hL
      exact hL f ⟨hf, hef⟩ (h.symm ▸ Palette.first_mem (p f))
    · simp only [c, he, hf, ite_false]
      exact hcolP e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩) f
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf⟩) hef
  · intro i hi
    simp only [c, hi, ite_true]
    exact Palette.first_mem _
  · intro g hg i hi hgi
    simp only [c, hg, ite_false]
    have hL := hcolL g (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg⟩)
    simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_filter, not_exists, not_and] at hL
    exact hL i ⟨hi, hgi⟩

/-- Switching the colours of a set `J` of selected positions within their palettes adds the
corresponding switch columns to the parity matrix. -/
theorem parityMat_switchSet (c : E → Fin 4) (p : E → Palette) (J : Finset E)
    (hJ : ∀ i ∈ J, c i ∈ (p i).1) :
    parityMat G (fun e ↦ if e ∈ J then Palette.other (p e) (c e) else c e) =
      parityMat G c + ∑ i ∈ J, swCol G i (Palette.vec (p i)) := by
  rw [parityMat_eq_sum, parityMat_eq_sum,
    ← Finset.sum_add_sum_compl J (fun e ↦ swCol G e (Pi.single (c e) 1)),
    ← Finset.sum_add_sum_compl J (fun e ↦ swCol G e (Pi.single
      (if e ∈ J then Palette.other (p e) (c e) else c e) 1))]
  have h1 : ∑ e ∈ Jᶜ, swCol G e (Pi.single
      (if e ∈ J then Palette.other (p e) (c e) else c e) 1) =
      ∑ e ∈ Jᶜ, swCol G e (Pi.single (c e) 1) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [Finset.mem_compl.mp he]
  have h2 : ∑ e ∈ J, swCol G e (Pi.single
      (if e ∈ J then Palette.other (p e) (c e) else c e) 1) =
      ∑ e ∈ J, swCol G e (Pi.single (c e) 1) + ∑ i ∈ J, swCol G i (Palette.vec (p i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    simp only [he, ite_true]
    have hsw := parityMat_switch G (fun _ ↦ c e) e (p e) (hJ e he)
      (Palette.other_mem (hJ e he)) (Palette.other_ne (hJ e he))
    rw [parityMat_update] at hsw
    have hcol := add_left_cancel hsw
    funext v γ
    have := congrFun (congrFun hcol v) γ
    simp only [swCol, tens, Pi.add_apply] at this ⊢
    rw [← this]
    ring_nf
    rw [show (2 : F₂) = 0 from rfl]
    ring
  rw [h1, h2]
  abel

/-- **Proposition 2.5 (after Lemma 2.3).**  Selected positions `I` with palettes satisfying
rule (i) and the gap condition, whose switch-column classes span `Q`, give a compatible
partition into at most four even subgraphs. -/
theorem reduction_of_gapCondition (hEul : Eulerian G) {I : Finset E} {p : E → Palette}
    (hcompl : ∀ i ∈ I, ∀ j ∈ I, T.conflict.Adj i j → p j = (p i).compl)
    (hgap : T.GapCondition I p)
    (hspan : Submodule.span F₂ (Set.range (T.faceFamily I p)) = ⊤) :
    ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c := by
  classical
  obtain ⟨c₀, hprop₀, hsel₀, hunsel₀⟩ := T.exists_initial_colouring hcompl hgap
  -- the class of `M(c₀)` is a combination of the classes of the face
  have hmem : (LN G T).mkQ ⟨parityMat G c₀, parityMat_mem_N G hEul c₀⟩ ∈
      Submodule.span F₂ (Set.range (T.faceFamily I p)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hmem
  let a' : E → F₂ := fun i ↦ if h : i ∈ I then a ⟨i, h⟩ else 0
  let J : Finset E := I.filter fun i ↦ a' i = 1
  have hJI : J ⊆ I := Finset.filter_subset _ _
  have hsumJ : (∑ i : I, a i • T.faceFamily I p i) =
      (LN G T).mkQ (∑ i ∈ J, swN G i (p i)) := by
    rw [map_sum]
    have h1 : (∑ i : I, a i • T.faceFamily I p i) =
        ∑ i ∈ I, a' i • cls G T i (p i) := by
      rw [← Finset.sum_coe_sort I]
      apply Finset.sum_congr rfl
      intro i _
      simp [a', faceFamily]
    rw [h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have ha2 : a' i = 0 ∨ a' i = 1 := by generalize a' i = x; revert x; decide
    rcases ha2 with h0 | h1
    · rw [h0, zero_smul, ite_eq_right (by decide)]
    · rw [h1, one_smul, ite_eq_left rfl]; rfl
  -- switching on `J`
  let c₁ : E → Fin 4 := fun e ↦ if e ∈ J then Palette.other (p e) (c₀ e) else c₀ e
  have hM₁ : parityMat G c₁ = parityMat G c₀ + ∑ i ∈ J, swCol G i (Palette.vec (p i)) :=
    parityMat_switchSet c₀ p J (fun i hi ↦ hsel₀ i (hJI hi))
  have hM₁L : parityMat G c₁ ∈ Lsp G T := by
    let x : N V := ⟨parityMat G c₀, parityMat_mem_N G hEul c₀⟩ + ∑ i ∈ J, swN G i (p i)
    have hx : x ∈ LN G T := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_add, ← hsumJ, ha,
        ← two_smul F₂, show (2 : F₂) = 0 from rfl, zero_smul]
    have hxval : (x : Mat V) = parityMat G c₁ := by
      rw [hM₁]
      simp [x, swN]
    rw [← hxval]
    exact hx
  have hprop₁ : ProperColouring T c₁ := by
    intro e f hef
    have hsel₁ : ∀ i ∈ I, c₁ i ∈ (p i).1 := by
      intro i hi
      simp only [c₁]
      split_ifs
      · exact Palette.other_mem (hsel₀ i hi)
      · exact hsel₀ i hi
    have hunsel₁ : ∀ g, g ∉ I → c₁ g = c₀ g := by
      intro g hg
      simp only [c₁, show g ∉ J from fun h ↦ hg (hJI h), ite_false]
    by_cases he : e ∈ I <;> by_cases hf : f ∈ I
    · intro h
      have h1 := hsel₁ e he
      have h2 := hsel₁ f hf
      rw [← h, hcompl e he f hf hef] at h2
      exact Finset.disjoint_left.mp (Palette.disjoint_compl (p e)) h1 h2
    · intro h
      rw [hunsel₁ f hf] at h
      exact hunsel₀ f hf e he hef.symm (h ▸ hsel₁ e he)
    · intro h
      rw [hunsel₁ e he] at h
      exact hunsel₀ e he f hf hef (h.symm ▸ hsel₁ f hf)
    · rw [hunsel₁ e he, hunsel₁ f hf]
      exact hprop₀ e f hef
  obtain ⟨c₂, hprop₂, hM₂⟩ := exists_proper_add_of_mem_Lsp T hM₁L c₁ hprop₁
  refine ⟨c₂, ?_, ?_⟩
  · rw [isEven_classes_iff, hM₂, ← two_smul F₂, show (2 : F₂) = 0 from rfl, zero_smul]
  · intro v t ht e he f hf hef
    exact hprop₂ e f ⟨hef, v, t, ht, he, hf⟩

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
