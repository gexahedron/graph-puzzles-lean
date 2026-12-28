module

public import GraphPuzzles.FrankNonStrong.FourCuts

@[expose] public section

/-!
# Cyclic 4-edge cuts: colour patterns, Lemma 6.3

* `Pat`: a pattern of four colours, with the finite checks;
* `critical_colouring`: a critical edge inside one part colours the other part;
* `kempe_end`: the other end of the path of a terminal, and the switch;
* `patterns`: Lemma 6.3;
* `iso_eq`, `hetero_ne`: the colours of the pairs on the two shores.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

/-! ### Four colours -/

/-- `IsPattern` for the four colours `κ 0, …, κ 3`. -/
def Pat (κ : Fin 4 → Fin 3) (t : Fin 4) : Prop :=
  if t = 0 then ∀ i, κ i = κ 0
  else (∀ i, κ i = κ 0 ↔ i = 0 ∨ i = t) ∧ ∀ i i', i ≠ 0 → i ≠ t → i' ≠ 0 → i' ≠ t → κ i = κ i'

instance (κ : Fin 4 → Fin 3) (t : Fin 4) : Decidable (Pat κ t) := by
  unfold Pat; infer_instance

theorem exists_other (k : Fin 4) : ∃ m : Fin 4, m ≠ 0 ∧ m ≠ k := by revert k; decide

theorem four_eta (κ : Fin 4 → Fin 3) : κ = ![κ 0, κ 1, κ 2, κ 3] := by
  funext i
  fin_cases i <;> rfl

theorem pat_exists (κ : Fin 4 → Fin 3)
    (h : ∀ a, (∑ i, if κ i = a then 1 else 0) % 2 = 0) :
    ∃ t, Pat κ t ∧ ∀ t', Pat κ t' → t' = t := by
  have key : ∀ x y z w : Fin 3,
      (∀ a, ((if x = a then 1 else 0) + (if y = a then 1 else 0) + (if z = a then 1 else 0) +
        if w = a then 1 else 0) % 2 = 0) →
      ∃ t, Pat ![x, y, z, w] t ∧ ∀ t', Pat ![x, y, z, w] t' → t' = t := by decide
  rw [four_eta κ]
  refine key _ _ _ _ fun a ↦ ?_
  have := h a
  rwa [Fin.sum_univ_four] at this

/-- The equalities between the four colours are determined by the pattern. -/
theorem pat_eq {κ : Fin 4 → Fin 3} {t : Fin 4} (h : Pat κ t) (i i' : Fin 4) :
    κ i = κ i' ↔ t = 0 ∨ ((i = 0 ∨ i = t) ↔ (i' = 0 ∨ i' = t)) := by
  unfold Pat at h
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte] at h
    simp [ht, h i, h i']
  · simp only [ht, ↓reduceIte] at h
    simp only [ht, false_or]
    by_cases h1 : i = 0 ∨ i = t <;> by_cases h2 : i' = 0 ∨ i' = t
    · simp only [h1, h2, iff_true]
      rw [(h.1 i).2 h1, (h.1 i').2 h2]
    · simp only [h1, h2, iff_false, not_true_eq_false]
      rw [(h.1 i).2 h1]
      exact fun h' ↦ h2 ((h.1 i').1 (Eq.symm h'))
    · simp only [h1, h2, iff_true, iff_false]
      rw [(h.1 i').2 h2]
      exact fun h' ↦ h1 ((h.1 i).1 h')
    · simp only [h1, h2, iff_true]
      push Not at h1 h2
      exact h.2 i i' h1.1 h1.2 h2.1 h2.2

/-- A switch of the two occurring colours at two terminals changes the pattern. -/
theorem pat_switch {κ κ' : Fin 4 → Fin 3} {t k : Fin 4} {a b : Fin 3} (hab : a ≠ b)
    (h : ∀ i, κ i = a ∨ κ i = b) (h0 : κ 0 = a) (h0' : κ' 0 = b)
    (hr : ∀ i, i ≠ 0 → i ≠ k → κ' i = κ i) (ht : Pat κ t) : ¬ Pat κ' t := by
  intro ht'
  obtain ⟨m, hm0, hmk⟩ := exists_other k
  have h1 := (pat_eq ht 0 m).trans (pat_eq ht' 0 m).symm
  rw [h0, h0', hr m hm0 hmk] at h1
  rcases h m with h2 | h2 <;> rw [h2] at h1
  · exact hab (h1.1 rfl).symm
  · exact hab (h1.2 rfl)

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B : Finset V} {j : Fin 4 → E}

theorem isPattern_iff {c : E → Fin 3} {t : Fin 4} : IsPattern j c t ↔ Pat (fun i ↦ c (j i)) t :=
  Iff.rfl

/-- The colours of the terminals can be prescribed up to the pattern. -/
theorem recolour (hj : IsNumbering G S j) {t : Fin 4} (h : HasPattern G S j t)
    {κ : Fin 4 → Fin 3} (hκ : Pat κ t) : ∃ c, IsShoreColouring G S c ∧ ∀ i, c (j i) = κ i := by
  obtain ⟨c, hc, ht⟩ := h
  obtain ⟨σ, hσ⟩ := exists_perm κ (fun i ↦ c (j i)) fun i i' ↦
    (pat_eq hκ i i').trans (pat_eq (isPattern_iff.1 ht) i i').symm
  refine ⟨_, permute σ hc, fun i ↦ ?_⟩
  simp only [meets_of_port (num_port hj i), ↓reduceIte]
  exact hσ i

/-! ### Existence of colourings -/

/-- If both ends of a critical edge are outside `T`, then `T` has a colouring. -/
theorem critical_colouring (hres : ColourRestrictStatement.{u, v}) (hG : IsSnark G)
    (hcrit : IsCritical G) {T : Finset V} {e : E} (h0 : G.endAt e 0 ∉ T) (h1 : G.endAt e 1 ∉ T) :
    ∃ c, IsShoreColouring G T c := by
  obtain ⟨c, hc⟩ := (hres V E G ({G.endAt e 0, G.endAt e 1} : Finset V)ᶜ hG.cubic hG.simple).2.2.1
    (hcrit e).2
  refine ⟨_, restrict (fun x hx ↦ ?_) hc⟩
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h ↦ h0 (h ▸ hx), fun h ↦ h1 (h ▸ hx)⟩

theorem shore_colouring (hres : ColourRestrictStatement.{u, v}) (hG : IsSnark G)
    (hcrit : IsCritical G) (hS : IsShore G S 4) : ∃ c, IsShoreColouring G S c := by
  obtain ⟨C, ⟨e, he⟩, -, -, hC⟩ := hS.1.2
  have := hC e he
  unfold Inside at this
  simp only [Finset.mem_compl] at this
  exact critical_colouring hres hG hcrit this.1 this.2

/-- The three numbers of terminals of the three colours. -/
theorem card_ports_colours (c : E → Fin 3) :
    cutCard G S = ∑ a, ((ports G S).filter fun e ↦ c e = a).card :=
  Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _

theorem even_count (hpar : ParityStatement.{u, v}) (hG : IsSnark G) (h4 : cutCard G S = 4)
    {c : E → Fin 3} (hc : IsShoreColouring G S c) (a : Fin 3) :
    ((ports G S).filter fun e ↦ c e = a).card % 2 = 0 := by
  have h := hpar V E G S c hG.cubic hG.simple hc
  have hs := card_ports_colours (G := G) (S := S) c
  rw [Fin.sum_univ_three, h4] at hs
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [h a]
  omega

theorem pattern_unique (hpar : ParityStatement.{u, v}) (hG : IsSnark G) (h4 : cutCard G S = 4)
    (hj : IsNumbering G S j) {c : E → Fin 3} (hc : IsShoreColouring G S c) :
    ∃ t, IsPattern j c t ∧ ∀ t', IsPattern j c t' → t' = t := by
  refine pat_exists (fun i ↦ c (j i)) fun a ↦ ?_
  rw [← num_card hj fun e ↦ c e = a]
  exact even_count hpar hG h4 hc a

/-! ### Kempe paths of terminals -/

/-- The path from the terminal `e` ends at exactly one other terminal `f`; the switch changes the
colours of these two terminals only. -/
theorem kempe_end (hk : KempeStatement.{u, v}) (hG : IsSnark G) {c : E → Fin 3}
    (hc : IsShoreColouring G S c) {a b : Fin 3} (hab : a ≠ b) {e : E} (he : e ∈ ports G S)
    (hce : c e = a ∨ c e = b) :
    ∃ f ∈ ports G S, f ≠ e ∧ (c f = a ∨ c f = b) ∧ SameKempe G S c a b e f ∧
      SameKempe G S c a b f e ∧
      (∀ g ∈ ports G S, SameKempe G S c a b e g → g = e ∨ g = f) ∧
      ∃ c', IsShoreColouring G S c' ∧ c' e = Equiv.swap a b (c e) ∧
        c' f = Equiv.swap a b (c f) ∧ (∀ g ∈ ports G S, g ≠ e → g ≠ f → c' g = c g) ∧
        ∀ x y, SameKempe G S c' a b x y ↔ SameKempe G S c a b x y := by
  obtain ⟨hsymm, hend, -⟩ := hk V E G S c a b hG.cubic hG.simple hc hab
  obtain ⟨f, ⟨hf, hfe, hsame⟩, huniq⟩ := hend e he hce
  have huniq' : ∀ g ∈ ports G S, SameKempe G S c a b e g → g = e ∨ g = f := fun g hg h ↦ by
    by_cases hge : g = e
    · exact .inl hge
    · exact .inr (huniq g ⟨hg, hge, h⟩)
  refine ⟨f, hf, hfe, sameKempe_colour hsame hfe, hsame, hsymm _ _ hsame, huniq',
    swapOn G S c a b (SameKempe G S c a b e), swapOn_colouring hc (closed_sameKempe e), ?_, ?_, fun g hg hge hgf ↦ ?_,
    sameKempe_congr swapOn_mem⟩
  · exact ite_eq_left ⟨Relation.ReflTransGen.refl, meets_of_port he⟩
  · exact ite_eq_left ⟨hsame, meets_of_port hf⟩
  · exact ite_eq_right fun h ↦ (huniq' g hg h.1).elim hge hgf

theorem second_pattern (hpar : ParityStatement.{u, v}) (hk : KempeStatement.{u, v})
    (hG : IsSnark G) (h4 : cutCard G S = 4) (hj : IsNumbering G S j) {t : Fin 4}
    (h : HasPattern G S j t) : ∃ t', t' ≠ t ∧ HasPattern G S j t' := by
  obtain ⟨c, hc, ht⟩ := h
  obtain ⟨b, hb, hall⟩ : ∃ b, c (j 0) ≠ b ∧ ∀ i, c (j i) = c (j 0) ∨ c (j i) = b := by
    by_cases h0 : t = 0
    · obtain ⟨b, hb, -⟩ := exists_third (c (j 0)) (c (j 0))
      exact ⟨b, hb, fun i ↦ .inl ((pat_eq (isPattern_iff.1 ht) i 0).2 (.inl h0))⟩
    · obtain ⟨m, hm0, hmt⟩ := exists_other t
      have hp := pat_eq (isPattern_iff.1 ht)
      refine ⟨c (j m), fun h' ↦ ?_, fun i ↦ ?_⟩
      · have := (hp 0 m).1 h'
        simp [h0, hm0, hmt] at this
      · by_cases hi : i = 0 ∨ i = t
        · exact .inl ((hp i 0).2 (.inr (by simp [hi])))
        · exact .inr ((hp i m).2 (.inr (by simp [hi, hm0, hmt])))
  obtain ⟨f, hf, hfe, -, -, -, -, c', hc', h1, -, h3, -⟩ :=
    kempe_end hk hG hc hb (num_port hj 0) (.inl rfl)
  obtain ⟨k, rfl⟩ := num_exists hj hf
  obtain ⟨t', ht', -⟩ := pattern_unique hpar hG h4 hj hc'
  refine ⟨t', fun h' ↦ ?_, c', hc', ht'⟩
  refine pat_switch (κ := fun i ↦ c (j i)) (κ' := fun i ↦ c' (j i)) (k := k) hb hall rfl
    (by simp only [h1, Equiv.swap_apply_left])
    (fun i hi hik ↦ h3 _ (num_port hj i) (fun h ↦ hi (hj.1 h)) fun h ↦ hik (hj.1 h))
    (isPattern_iff.1 ht) (isPattern_iff.1 (h' ▸ ht'))

/-- No pattern occurs on both shores. -/
theorem pattern_disjoint (hG : IsSnark G) (hj : IsNumbering G S j) (t : Fin 4) :
    ¬ (HasPattern G S j t ∧ HasPattern G Sᶜ j t) := by
  rintro ⟨⟨c, hc, ht⟩, h'⟩
  obtain ⟨c', hc', heq⟩ := recolour (num_compl hj) h' (isPattern_iff.1 ht)
  have hg := glue hc hc' fun e h1 h2 ↦ by
    have he : e ∈ ports G S := (port_or_inside h1).resolve_right fun h ↦ by
      unfold Meets at h2
      unfold Inside at h
      simp only [Finset.mem_compl] at h2
      tauto
    obtain ⟨i, rfl⟩ := num_exists hj he
    exact (heq i).symm
  rw [Finset.union_compl] at hg
  exact hG.uncolourable (colourable_of_univ hg)

/-- **Lemma 6.3** (`fc:lem:patterns`), the two patterns of a shore. -/
theorem two_patterns (hres : ColourRestrictStatement.{u, v}) (hpar : ParityStatement.{u, v})
    (hk : KempeStatement.{u, v}) (hG : IsSnark G) (hcrit : IsCritical G) (hS : IsShore G S 4)
    (hj : IsNumbering G S j) : ∃ t t', t ≠ t' ∧ ∀ i, HasPattern G S j i ↔ i = t ∨ i = t' := by
  have hex : ∀ S, IsShore G S 4 → IsNumbering G S j →
      ∃ t t', t ≠ t' ∧ HasPattern G S j t ∧ HasPattern G S j t' := by
    intro S hS hj
    obtain ⟨c, hc⟩ := shore_colouring hres hG hcrit hS
    obtain ⟨t, ht, -⟩ := pattern_unique hpar hG hS.2 hj hc
    obtain ⟨t', hne, ht'⟩ := second_pattern hpar hk hG hS.2 hj ⟨c, hc, ht⟩
    exact ⟨t, t', hne.symm, ⟨c, hc, ht⟩, ht'⟩
  obtain ⟨t, t', hne, h1, h2⟩ := hex S hS hj
  obtain ⟨s, s', hne', h3, h4⟩ := hex Sᶜ (shore_compl hS) (num_compl hj)
  have hd := pattern_disjoint hG hj
  refine ⟨t, t', hne, fun i ↦ ⟨fun hi ↦ ?_, ?_⟩⟩
  · have e1 : t ≠ s := fun h ↦ hd s ⟨h ▸ h1, h3⟩
    have e2 : t ≠ s' := fun h ↦ hd s' ⟨h ▸ h1, h4⟩
    have e3 : t' ≠ s := fun h ↦ hd s ⟨h ▸ h2, h3⟩
    have e4 : t' ≠ s' := fun h ↦ hd s' ⟨h ▸ h2, h4⟩
    have e5 : i ≠ s := fun h ↦ hd s ⟨h ▸ hi, h3⟩
    have e6 : i ≠ s' := fun h ↦ hd s' ⟨h ▸ hi, h4⟩
    omega
  · rintro (rfl | rfl) <;> assumption

/-! ### The colours of the pairs -/

/-- In every colouring of a shore with the patterns `0` and `1` the terminals of a pair have equal
colours. -/
theorem iso_eq (hP : PatternsStatement.{u, v}) (hG : IsSnark G) (hcrit : IsCritical G)
    (hS : IsShore G S 4) (hj : IsNumbering G S j) (h0 : HasPattern G S j 0)
    (h1 : HasPattern G S j 1) {c : E → Fin 3} (hc : IsShoreColouring G S c) :
    c (j 0) = c (j 1) ∧ c (j 2) = c (j 3) := by
  obtain ⟨hu, ⟨t, t', hne, hall⟩, -⟩ := hP V E G hG hcrit S j hS hj
  obtain ⟨s, hs, -⟩ := hu c hc
  have e0 := (hall 0).1 h0
  have e1 := (hall 1).1 h1
  have es := (hall s).1 ⟨c, hc, hs⟩
  have hs' : s = 0 ∨ s = 1 := by omega
  have hp := pat_eq (isPattern_iff.1 hs)
  rcases hs' with rfl | rfl <;> exact ⟨(hp 0 1).2 (by decide), (hp 2 3).2 (by decide)⟩

theorem isochromatic_iff (hj : IsNumbering G S j) :
    IsIsochromatic G S ↔ HasPattern G S j 0 := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun i ↦ h _ (num_port hj i) _ (num_port hj 0)⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun e he f hf ↦ ?_⟩
    obtain ⟨i, rfl⟩ := num_exists hj he
    obtain ⟨i', rfl⟩ := num_exists hj hf
    exact (h i).trans (h i').symm

/-- In every colouring of the shore `B` the terminals of a pair have different colours, and `B` has
exactly the patterns `2` and `3`. -/
theorem hetero_ne (hP : PatternsStatement.{u, v}) (hB : IsFourSetting G B j) {c : E → Fin 3}
    (hc : IsShoreColouring G B c) : c (j 0) ≠ c (j 1) ∧ c (j 2) ≠ c (j 3) := by
  obtain ⟨hu, -, hd⟩ := hP V E G hB.snark hB.critical B j hB.shore hB.numbering
  obtain ⟨s, hs, -⟩ := hu c hc
  have h0 : s ≠ 0 := fun h ↦ hB.hetero ((isochromatic_iff hB.numbering).2 ⟨c, hc, h ▸ hs⟩)
  have h1 : s ≠ 1 := fun h ↦ hd 1 ⟨⟨c, hc, h ▸ hs⟩, hB.pairs⟩
  have hp := pat_eq (isPattern_iff.1 hs)
  have hs' : s = 2 ∨ s = 3 := by omega
  rcases hs' with rfl | rfl <;>
    exact ⟨fun h ↦ absurd ((hp 0 1).1 h) (by decide), fun h ↦ absurd ((hp 2 3).1 h) (by decide)⟩

/-- The patterns of the two shores: `0`, `1` on `Bᶜ` and `2`, `3` on `B`. -/
theorem setting_patterns (hP : PatternsStatement.{u, v}) (hB : IsFourSetting G B j) :
    HasPattern G B j 2 ∧ HasPattern G Bᶜ j 0 := by
  obtain ⟨-, ⟨t, t', hne, hall⟩, hd⟩ := hP V E G hB.snark hB.critical B j hB.shore hB.numbering
  obtain ⟨-, ⟨s, s', hne', hall'⟩, -⟩ := hP V E G hB.snark hB.critical Bᶜ j
    (shore_compl hB.shore) (num_compl hB.numbering)
  have h0 : ¬ (0 = t ∨ 0 = t') := fun h ↦
    hB.hetero ((isochromatic_iff hB.numbering).2 ((hall 0).2 h))
  have h1 := (hall' 1).1 hB.pairs
  have hdis : ∀ i, ¬ ((i = t ∨ i = t') ∧ (i = s ∨ i = s')) := fun i h ↦
    hd i ⟨(hall i).2 h.1, (hall' i).2 h.2⟩
  have d1 := hdis t
  have d2 := hdis t'
  rw [hall, hall']
  omega

end Four
end FrankNonStrong
end GraphPuzzles
