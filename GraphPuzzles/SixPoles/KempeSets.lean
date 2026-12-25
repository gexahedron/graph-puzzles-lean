module

public import GraphPuzzles.SixPoles.KempeChecks
public import GraphPuzzles.SixPoles.Table

@[expose] public section

/-!
# Kempe-closed colour sets of degree six

Section 2 of the paper.

* `KempeClosed X` is the paper's definition: `X` is nonempty, and for every `x ∈ X` (the
  representative `typeWord t`) and every colour `r` the positions where `x` differs from `r`
  are partitioned into pairs `{i, j}` (an involution `m` whose fixed points are the positions of
  colour `r`) such that `S₃·X` contains the `{i,j}`-switch of `x` with respect to `r`, which
  interchanges the two colours other than `r` in the positions `i, j` (`swapAt r {i, j} x`).
  Since the switch is admissible, it lies in `S₃·X` exactly when its type lies in `X`.
* `kempeClosed_Col`: the colour set of a colourable `6`-pole is Kempe-closed
  (KMN13, Proposition 1; the last assertion of Lemma kempe-decomp).
* Lemma prop-rules: conditions (i)–(iii) are necessary for Kempe-closedness, and together with
  nonemptiness sufficient.  The case analysis of the paper's proof is a finite check over the
  `31` types, the three colours and the `76` involutions of the six positions
  (`nec1B`, `nec2B`, `nec3B`, `convB`), each proved by `decide +kernel`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

/-! ## Kempe-closed colour sets -/

/-- **Kempe-closed** colour sets (Section 2 of the paper). -/
def KempeClosed (X : ColourSet) : Prop :=
  X.Nonempty ∧ ∀ t ∈ X, ∀ r : Color, r ≠ 0 → ∃ m : Fin 6 → Fin 6, (∀ i, m (m i) = i) ∧
    (∀ i, m i = i ↔ typeWord t i = r) ∧
      ∀ i, m i ≠ i → typ (swapAt r {i, m i} (typeWord t)) ∈ X

/-- A colour set is **realisable** if it is the colour set of an ordered cubic `6`-pole. -/
def Realisable (X : ColourSet) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
    (H : LoopMultigraph V E) (P : Pole H 6), P.AllLive ∧ P.Col = X

/-- Two ordered `6`-poles are **colour-disjoint** if their colour sets are disjoint. -/
def ColourDisjoint {V E V' E' : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E'] {H : LoopMultigraph V E}
    {H' : LoopMultigraph V' E'} (P : Pole H 6) (Q : Pole H' 6) : Prop :=
  Disjoint P.Col Q.Col

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace Pole

variable {H : LoopMultigraph V E} {P : Pole H 6}

/-- **KMN13, Proposition 1** (last assertion of Lemma kempe-decomp): the colour set of a
colourable ordered cubic `6`-pole is Kempe-closed. -/
theorem kempeClosed_Col (hl : P.AllLive) {g₀ : E → Color} (hg₀ : P.IsColouring g₀) :
    KempeClosed P.Col := by
  refine ⟨⟨_, typ_mem_Col hg₀⟩, fun t ht r hr ↦ ?_⟩
  obtain ⟨g, hg, hgt⟩ := mem_Col.mp ht
  obtain ⟨s, hs⟩ := inOrbit_typ (admissible_bd hl hg)
  rw [hgt] at hs
  -- recolour `g` so that its boundary word is the representative `typeWord t`
  set g' : E → Color := fun e ↦ cperm (permInv s) (g e) with hg'def
  have hg' : P.IsColouring g' := hg.permute _
  have hbd : P.bd g' = typeWord t := by
    rw [hg'def, bd_cperm, ← hs, act_permInv]
  have hinv := pairing_involutive hg' hr
  have hcomp := compat_pairing hg' hr
  refine ⟨P.pairing g' r, hinv, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hcomp i, hbd]
    exact ⟨fun h ↦ h.resolve_left ((admissible_typeWord t).1 i), Or.inr⟩
  · have hcl : ∀ s ∈ ({i, P.pairing g' r i} : Finset (Fin 6)),
        P.pairing g' r s ∈ ({i, P.pairing g' r i} : Finset (Fin 6)) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl
      · right; rfl
      · left; exact hinv _
    have h := typ_mem_Col (hg'.switch hr {i, P.pairing g' r i})
    rwa [bd_switch hg' hr hcl, hbd] at h

end Pole

theorem inLeB_of_mem {p : Fin 15} {y : Fin 31} (h : y ∈ Le p) : inLeB p y = true := by
  simp only [Le, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at h
  simp only [inLeB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
    true_and, Bool.and_eq_true]
  rcases h with h | ⟨q, hq, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, hq, rfl⟩

/-! ## Lemma prop-rules -/

/-- Condition (i) of Lemma prop-rules: `|L_e ∩ Y| ≠ 1` for every pair `e`. -/
def PR1 (Y : ColourSet) : Prop := ∀ p : Fin 15, (Le p ∩ Y).card ≠ 1

/-- Condition (ii): if `A ∈ Y`, then `Y ⊇ {A, B_e, B_f, B_g}` for a perfect matching
`{e, f, g}` (necessarily of the bichromatic graph of `Y`). -/
def PR2 (Y : ColourSet) : Prop := tA ∈ Y → ∃ q : Fin 15, ∀ f, pairIn f q = true → tB f ∈ Y

/-- Condition (iii): if `B_e ∈ Y`, then `Y ⊇ {A, B_e, B_f, B_g}` for a perfect matching
`{e, f, g}`, or `Y ⊇ {B_f : f ∈ E(C)}` for a `4`-cycle `C = u v a b` through `e = uv`. -/
def PR3 (Y : ColourSet) : Prop := ∀ p : Fin 15, tB p ∈ Y →
  (tA ∈ Y ∧ ∃ q, pairIn p q = true ∧ ∀ f, pairIn f q = true → tB f ∈ Y) ∨
  ∃ a b : Fin 6, Distinct4 (pr p).1 (pr p).2 a b ∧ ∀ f ∈ square (pr p).1 (pr p).2 a b, tB f ∈ Y

/-- **Lemma prop-rules (i).** -/
theorem KempeClosed.pr1 {Y : ColourSet} (hY : KempeClosed Y) : PR1 Y := by
  intro p hcard
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hyL : y ∈ Le p ∩ Y := hy ▸ Finset.mem_singleton_self y
  obtain ⟨hyLe, hyY⟩ := Finset.mem_inter.mp hyL
  obtain ⟨m, hinv, hcomp, hsw⟩ := hY.2 y hyY _ ((admissible_typeWord y).1 (pr p).1)
  have h := nec1B_eq
  simp only [nec1B, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h p y with h1 | h1
  · rw [inLeB_of_mem hyLe] at h1; exact Bool.noConfusion h1
  rcases h1 m (mem_invList m hinv) with h2 | h2
  · rw [compatB_iff.mpr hcomp] at h2; exact Bool.noConfusion h2
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨i, _, ⟨hi, hz⟩, hne⟩ := h2
  have hzY := hsw i hi
  have hzL : swt y (typeWord y (pr p).1) i (m i) ∈ Le p ∩ Y :=
    Finset.mem_inter.mpr ⟨mem_Le_of_inLeB hz, hzY⟩
  rw [hy, Finset.mem_singleton] at hzL
  exact hne hzL

/-- **Lemma prop-rules (i)**, second assertion: if `Y ⊆ X` and `|L_e ∩ X| = 2`, then `Y`
contains both members of `L_e ∩ X` or neither. -/
theorem KempeClosed.pr1_of_subset {X Y : ColourSet} (hY : KempeClosed Y) (hYX : Y ⊆ X)
    {p : Fin 15} (h2 : (Le p ∩ X).card = 2) : Le p ∩ Y = ∅ ∨ Le p ∩ Y = Le p ∩ X := by
  have hsub : Le p ∩ Y ⊆ Le p ∩ X := Finset.inter_subset_inter_left hYX
  have hle := Finset.card_le_card hsub
  have h1 := hY.pr1 p
  rcases Nat.lt_or_ge (Le p ∩ Y).card 1 with h | h
  · left; exact Finset.card_eq_zero.mp (by omega)
  · right; exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- **Lemma prop-rules (ii).** -/
theorem KempeClosed.pr2 {Y : ColourSet} (hY : KempeClosed Y) : PR2 Y := by
  intro hA
  obtain ⟨m, hinv, hcomp, hsw⟩ := hY.2 tA hA c₃ c₃_ne_zero
  have h := nec2B_eq
  simp only [nec2B, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h m (mem_invList m hinv) with h1 | h1
  · rw [compatB_iff.mpr hcomp] at h1; exact Bool.noConfusion h1
  simp only [List.any_eq_true, List.mem_finRange, true_and, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', true_implies] at h1
  obtain ⟨q, hq⟩ := h1
  refine ⟨q, fun f hf ↦ ?_⟩
  rcases hq f with h3 | h3
  · rw [hf] at h3; exact Bool.noConfusion h3
  obtain ⟨i, hi, hz⟩ := hit_of_hitB h3
  rw [← hz]
  exact hsw i hi

/-- **Lemma prop-rules (iii).** -/
theorem KempeClosed.pr3 {Y : ColourSet} (hY : KempeClosed Y) : PR3 Y := by
  intro p hB
  obtain ⟨m, hinv, hcomp, hsw⟩ := hY.2 (tB p) hB c₃ c₃_ne_zero
  have h := nec3B_eq
  simp only [nec3B, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h p m (mem_invList m hinv) with (h1 | h1) | h1
  · rw [compatB_iff.mpr hcomp] at h1; exact Bool.noConfusion h1
  · left
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      true_implies] at h1
    obtain ⟨q, ⟨hpq, hA⟩, hq⟩ := h1
    obtain ⟨i, hi, hz⟩ := hit_of_hitB hA
    refine ⟨hz ▸ hsw i hi, q, hpq, fun f hf ↦ ?_⟩
    rcases hq f with (h3 | h3) | h3
    · rw [hf] at h3; exact Bool.noConfusion h3
    · rw [h3]; exact hB
    · obtain ⟨j, hj, hz'⟩ := hit_of_hitB h3
      rw [← hz']
      exact hsw j hj
  · right
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h1
    obtain ⟨a, _, b, _, hd, hsq⟩ := h1
    refine ⟨a, b, hd, fun f hf ↦ ?_⟩
    rcases hsq f with (h3 | h3) | h3
    · exact absurd hf h3
    · rw [h3]; exact hB
    · obtain ⟨j, hj, hz'⟩ := hit_of_hitB h3
      rw [← hz']
      exact hsw j hj

theorem someMB_sound {X : ColourSet} {t : Fin 31} {r : Color} {ok : Fin 31 → Bool}
    (h : someMB t r ok = true) (hok : ∀ w, ok w = true → w ∈ X) :
    ∃ m : Fin 6 → Fin 6, (∀ i, m (m i) = i) ∧ (∀ i, m i = i ↔ typeWord t i = r) ∧
      ∀ i, m i ≠ i → typ (swapAt r {i, m i} (typeWord t)) ∈ X := by
  simp only [someMB, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨m, hm, hc, hsw⟩ := h
  refine ⟨m, invList_invol m hm, compatB_iff.mp hc, fun i hi ↦ ?_⟩
  rcases hsw i (mem_fins i) with h' | h'
  · exact absurd h' hi
  · exact hok _ h'

theorem exists_ne_of_card_ne_one {S : ColourSet} {t : Fin 31} (ht : t ∈ S) (h : S.card ≠ 1) :
    ∃ z ∈ S, z ≠ t := by
  by_contra hz
  have hz' : ∀ z ∈ S, z = t := fun z hzS ↦ by
    by_contra hne
    exact hz ⟨z, hzS, hne⟩
  exact h (Finset.card_eq_one.mpr ⟨t, Finset.eq_singleton_iff_unique_mem.mpr ⟨ht, hz'⟩⟩)

/-- **Lemma prop-rules, converse.** A nonempty colour set satisfying (i), (ii) and (iii) is
Kempe-closed. -/
theorem kempeClosed_of_rules {X : ColourSet} (hne : X.Nonempty) (h1 : PR1 X) (h2 : PR2 X)
    (h3 : PR3 X) : KempeClosed X := by
  refine ⟨hne, fun t ht r hr ↦ ?_⟩
  have hc' := convOK_all t (mem_cols r hr)
  simp only [convOK, Bool.or_eq_true] at hc'
  rcases hc' with ((hα | hβ) | hγ) | hδ
  · exact someMB_sound hα fun w hw ↦ by rw [of_decide_eq_true hw]; exact ht
  · simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', true_implies] at hβ
    obtain ⟨p, ⟨-, htL⟩, hz⟩ := hβ
    obtain ⟨z, hzS, hzt⟩ := exists_ne_of_card_ne_one
      (Finset.mem_inter.mpr ⟨mem_Le_of_inLeB htL, ht⟩) (h1 p)
    obtain ⟨hzL, hzX⟩ := Finset.mem_inter.mp hzS
    rcases hz z with (h4 | h4) | h4
    · rw [inLeB_of_mem hzL] at h4; exact Bool.noConfusion h4
    · exact absurd (of_decide_eq_true h4) hzt
    · refine someMB_sound h4 fun w hw ↦ ?_
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with rfl | rfl
      · exact ht
      · exact hzX
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies] at hγ
    obtain ⟨rfl, hq⟩ := hγ
    obtain ⟨q, hqX⟩ := h2 ht
    refine someMB_sound (hq q) fun w hw ↦ ?_
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    obtain ⟨f, hf, rfl⟩ := hw
    exact hqX f hf
  · simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, true_implies, Bool.or_eq_true,
      Bool.not_eq_true'] at hδ
    obtain ⟨p, ⟨rfl, hmat⟩, hsq⟩ := hδ
    rcases h3 p ht with ⟨hA, q, hpq, hqX⟩ | ⟨a, b, hd, hsqX⟩
    · rcases hmat q with h4 | h4
      · rw [hpq] at h4; exact Bool.noConfusion h4
      refine someMB_sound h4 fun w hw ↦ ?_
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true] at hw
      rcases hw with rfl | ⟨f, hf, rfl⟩
      · exact hA
      · exact hqX f hf
    · rcases hsq a (mem_fins a) b (mem_fins b) with h4 | h4
      · simp only [decide_eq_false_iff_not] at h4; exact absurd hd h4
      refine someMB_sound h4 fun w hw ↦ ?_
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      obtain ⟨f, hf, rfl⟩ := hw
      exact hsqX f hf

/-- **Lemma prop-rules.** A nonempty colour set is Kempe-closed if and only if it satisfies
conditions (i), (ii) and (iii). -/
theorem kempeClosed_iff_rules {X : ColourSet} :
    KempeClosed X ↔ X.Nonempty ∧ PR1 X ∧ PR2 X ∧ PR3 X :=
  ⟨fun h ↦ ⟨h.1, h.pr1, h.pr2, h.pr3⟩, fun ⟨h0, h1, h2, h3⟩ ↦ kempeClosed_of_rules h0 h1 h2 h3⟩

end SixPoles
end GraphPuzzles
