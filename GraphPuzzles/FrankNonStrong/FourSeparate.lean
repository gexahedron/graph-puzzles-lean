module

public import GraphPuzzles.FrankNonStrong.FourPatterns

@[expose] public section

/-!
# Cyclic 4-edge cuts: Lemma 6.4

* `link_colours`: the colours of the two or three edges between the parts `T` and `B \ T`;
* `separate`: Lemma 6.4.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B T : Finset V} {j : Fin 4 → E}

/-- The edges between `T` and `B \ T`, for `T ⊆ B`. -/
def linkSet (G : LoopMultigraph V E) (B T : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ Crosses G T e ∧ Inside G B e

theorem linkSet_sdiff (B T : Finset V) : linkSet G B (B \ T) = linkSet G B T := by
  ext e
  simp only [linkSet, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Crosses, Inside, Finset.mem_sdiff]
  tauto

/-- The terminals of `T ⊆ B` are two terminals `p`, `q` of `B` and the edges between `T` and
`B \ T`. -/
theorem ports_link (hT : T ⊆ B) {p q : E} (hp : p ∈ ports G B) (hq : q ∈ ports G B)
    (hpT : innerEnd G B p ∈ T) (hqT : innerEnd G B q ∈ T)
    (hall : ∀ e ∈ ports G B, innerEnd G B e ∈ T → e = p ∨ e = q) :
    ports G T = {p, q} ∪ linkSet G B T ∧ Disjoint ({p, q} : Finset E) (linkSet G B T) := by
  have hcross : ∀ e ∈ ports G B, innerEnd G B e ∈ T → Crosses G T e := fun e he h ↦
    (crosses_port he T).2 fun h' ↦ innerEnd_compl_notMem he (hT (h'.1 h))
  constructor
  · ext e
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, linkSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      rcases port_or_inside (meets_mono hT (meets_of_port he)) with h | h
      · refine .inl (hall e h ?_)
        by_contra hno
        refine (crosses_port h T).1 (mem_ports.1 he) ⟨fun h' ↦ absurd h' hno, fun h' ↦ ?_⟩
        exact absurd (hT h') (innerEnd_compl_notMem h)
      · exact .inr ⟨mem_ports.1 he, h⟩
    · rintro ((rfl | rfl) | h)
      · exact mem_ports.2 (hcross _ hp hpT)
      · exact mem_ports.2 (hcross _ hq hqT)
      · exact mem_ports.2 h.1
  · rw [Finset.disjoint_left]
    intro e he h
    have h' := (Finset.mem_filter.1 h).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact inside_not_port h' hp
    · exact inside_not_port h' hq

/-- If the terminals `p`, `q` have equal colours, then two edges between the parts have equal
colours and three have different colours. -/
theorem link_colours (hpar : ParityStatement.{u, v}) (hG : IsSnark G) (hT : T ⊆ B) {p q : E}
    (hpq : p ≠ q) (hp : p ∈ ports G B) (hq : q ∈ ports G B) (hpT : innerEnd G B p ∈ T)
    (hqT : innerEnd G B q ∈ T) (hall : ∀ e ∈ ports G B, innerEnd G B e ∈ T → e = p ∨ e = q)
    {c : E → Fin 3} (hc : IsShoreColouring G T c) (hcpq : c p = c q)
    (h23 : (linkSet G B T).card = 2 ∨ (linkSet G B T).card = 3) :
    ∀ e ∈ linkSet G B T, ∀ f ∈ linkSet G B T,
      (c e = c f ↔ (linkSet G B T).card = 2 ∨ e = f) := by
  obtain ⟨h1, h2⟩ := ports_link hT hp hq hpT hqT hall
  set L := linkSet G B T with hL
  have hcount : ∀ a, (L.filter fun e ↦ c e = a).card % 2 = T.card % 2 := by
    intro a
    have h3 := hpar V E G T c hG.cubic hG.simple hc a
    rw [h1, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter h2)] at h3
    have h4 : (({p, q} : Finset E).filter fun e ↦ c e = a).card % 2 = 0 := by
      rw [Finset.card_filter, Finset.sum_pair hpq, hcpq]
      split_ifs <;> rfl
    omega
  have hsum : L.card = ∑ a, (L.filter fun e ↦ c e = a).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
  rw [Fin.sum_univ_three] at hsum
  have c0 := hcount 0
  have c1 := hcount 1
  have c2 := hcount 2
  have hle : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  intro e he f hf
  have hpos : 0 < (L.filter fun x ↦ c x = c e).card :=
    Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, rfl⟩⟩
  rcases h23 with h23 | h23
  · simp only [h23, true_or, iff_true]
    have hfull : (L.filter fun x ↦ c x = c e).card = L.card := by
      rcases hle (c e) with h | h | h <;> rw [h] at hpos ⊢ <;> omega
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ L) hfull.ge
    rw [← this] at hf
    exact (Finset.mem_filter.1 hf).2.symm
  · simp only [h23, Nat.reduceEqDiff, false_or]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hone : (L.filter fun x ↦ c x = c e).card ≤ 1 := by
      rcases hle (c e) with h | h | h <;> rw [h] at hpos ⊢ <;> omega
    exact Finset.card_le_one.1 hone e (Finset.mem_filter.2 ⟨he, rfl⟩) f
      (Finset.mem_filter.2 ⟨hf, h.symm⟩)

/-- A set with two vertices and at most five cut edges spans an edge. -/
theorem exists_inside (hG : IsSnark G) {a b : V} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T)
    (h5 : cutCard G T ≤ 5) : ∃ e, Inside G T e := by
  have h1 := Forest.cutCountStatement V E G hG.cubic T
  have h2 : 2 ≤ T.card := by
    rw [← Finset.card_pair hab]
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h3 : 0 < insideCard G Finset.univ T := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.1 h3
  exact ⟨e, (Finset.mem_filter.1 he).2⟩

/-- **Lemma 6.4** (`fc:lem:separate`). -/
theorem separate (hcuts : CutsStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hres : ColourRestrictStatement.{u, v}) (hpar : ParityStatement.{u, v})
    (hd : DistinctPorts G B) (hP : PatternsStatement.{u, v}) (hB : IsFourSetting G B j)
    {R : Finset V} (h0 : innerEnd G B (j 0) ∈ R) (h1 : innerEnd G B (j 1) ∈ R)
    (h2 : innerEnd G B (j 2) ∉ R) (h3 : innerEnd G B (j 3) ∉ R) : 5 < cutCard G R := by
  by_contra h5
  push Not at h5
  have hG := hB.snark
  have hj := hB.numbering
  have hin : ∀ i, innerEnd G B (j i) ∈ B := fun i ↦ innerEnd_mem (num_port hj i)
  have hout : ∀ i, innerEnd G Bᶜ (j i) ∈ Bᶜ := fun i ↦ innerEnd_mem (num_port (num_compl hj) i)
  have hne : ∀ i i', i ≠ i' → innerEnd G B (j i) ≠ innerEnd G B (j i') := fun i i' h ↦
    hd _ (num_port hj i) _ (num_port hj i') fun h' ↦ h (hj.1 h')
  obtain ⟨hB2, hA0⟩ := setting_patterns hP hB
  -- the number of edges between the parts
  have hk2 := two_le_split hcuts hbasic hG hB.shore (hin 0) h0 (hin 2) h2
  have hsplit := cut_split hj R
  have hk3 : between G (B ∩ R) (B \ R) ≤ 3 := by
    rw [Fin.sum_univ_four] at hsplit
    simp only [h0, h1, h2, h3, true_iff, false_iff] at hsplit
    by_cases ha : ∃ a ∈ Bᶜ, a ∈ R
    · by_cases hb : ∃ b ∈ Bᶜ, b ∉ R
      · obtain ⟨a, ha, haR⟩ := ha
        obtain ⟨b, hb, hbR⟩ := hb
        have := two_le_split hcuts hbasic hG (shore_compl hB.shore) ha haR hb hbR
        omega
      · push Not at hb
        simp only [hb _ (hout _), not_true_eq_false, ↓reduceIte] at hsplit
        omega
    · push Not at ha
      simp only [ha _ (hout _), not_false_eq_true, ↓reduceIte] at hsplit
      omega
  set T := B ∩ R with hTdef
  set W := B \ R with hWdef
  have hTB : T ⊆ B := Finset.inter_subset_left
  have hWB : W ⊆ B := Finset.sdiff_subset
  have hWT : B \ T = W := by ext x; simp [hTdef, hWdef]
  have hTW : B \ W = T := by ext x; simp [hTdef, hWdef]
  have hiT : ∀ i, innerEnd G B (j i) ∈ T ↔ innerEnd G B (j i) ∈ R := fun i ↦ by simp [hTdef, hin i]
  have hiW : ∀ i, innerEnd G B (j i) ∈ W ↔ innerEnd G B (j i) ∉ R := fun i ↦ by simp [hWdef, hin i]
  have hdT := cut_sub hj hTB
  have hdW := cut_sub hj hWB
  rw [hWT, Fin.sum_univ_four] at hdT
  rw [hTW, between_comm, Fin.sum_univ_four] at hdW
  simp only [hiT, hiW, h0, h1, h2, h3, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hdT hdW
  have hallT : ∀ e ∈ ports G B, innerEnd G B e ∈ T → e = j 0 ∨ e = j 1 := by
    intro e he h
    obtain ⟨i, rfl⟩ := num_exists hj he
    rw [hiT] at h
    fin_cases i
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd h h2
    · exact absurd h h3
  have hallW : ∀ e ∈ ports G B, innerEnd G B e ∈ W → e = j 2 ∨ e = j 3 := by
    intro e he h
    obtain ⟨i, rfl⟩ := num_exists hj he
    rw [hiW] at h
    fin_cases i
    · exact absurd h0 h
    · exact absurd h1 h
    · exact .inl rfl
    · exact .inr rfl
  have hj01 : j 0 ≠ j 1 := fun h ↦ absurd (hj.1 h) (by decide)
  have hj23 : j 2 ≠ j 3 := fun h ↦ absurd (hj.1 h) (by decide)
  have hLT : (linkSet G B T).card + 2 = cutCard G T := by
    obtain ⟨h, h'⟩ := ports_link hTB (num_port hj 0) (num_port hj 1) ((hiT 0).2 h0)
      ((hiT 1).2 h1) hallT
    change _ = (ports G T).card
    rw [h, Finset.card_union_of_disjoint h', Finset.card_pair hj01, Nat.add_comm]
  have hLW : linkSet G B W = linkSet G B T := by rw [← hWT, linkSet_sdiff]
  have h23 : (linkSet G B T).card = 2 ∨ (linkSet G B T).card = 3 := by omega
  -- the two colourings
  obtain ⟨e₁, he₁⟩ := exists_inside hG (T := W) (hne 2 3 (by decide)) ((hiW 2).2 h2) ((hiW 3).2 h3)
    (by omega)
  obtain ⟨e₂, he₂⟩ := exists_inside hG (T := T) (hne 0 1 (by decide)) ((hiT 0).2 h0) ((hiT 1).2 h1)
    (by omega)
  have hnotT : ∀ x ∈ W, x ∉ Bᶜ ∪ T := fun x hx h ↦ by
    simp only [hWdef, hTdef, Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl,
      Finset.mem_inter] at hx h
    tauto
  have hnotW : ∀ x ∈ T, x ∉ Bᶜ ∪ W := fun x hx h ↦ by
    simp only [hWdef, hTdef, Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl,
      Finset.mem_inter] at hx h
    tauto
  obtain ⟨c₁, hc₁⟩ := critical_colouring hres hG hB.critical (hnotT _ he₁.1) (hnotT _ he₁.2)
  obtain ⟨c₂, hc₂⟩ := critical_colouring hres hG hB.critical (hnotW _ he₂.1) (hnotW _ he₂.2)
  have hiso : ∀ {S : Finset V} {c : E → Fin 3}, IsShoreColouring G (Bᶜ ∪ S) c →
      c (j 0) = c (j 1) ∧ c (j 2) = c (j 3) := by
    intro S c hc
    have := iso_eq hP hG hB.critical (shore_compl hB.shore) (num_compl hj) hA0 hB.pairs
      (restrict (Finset.subset_union_left) hc)
    simpa only [meets_of_port (num_port (num_compl hj) _), ↓reduceIte] using this
  have hr₁ := restrict (Finset.subset_union_right : T ⊆ Bᶜ ∪ T) hc₁
  have hr₂ := restrict (Finset.subset_union_right : W ⊆ Bᶜ ∪ W) hc₂
  have hmT : ∀ i, innerEnd G B (j i) ∈ T → Meets G T (j i) := fun i h ↦
    meets_of_at h (innerEnd_at _)
  have hmW : ∀ i, innerEnd G B (j i) ∈ W → Meets G W (j i) := fun i h ↦
    meets_of_at h (innerEnd_at _)
  have hk₁ := link_colours hpar hG hTB hj01 (num_port hj 0) (num_port hj 1) ((hiT 0).2 h0)
    ((hiT 1).2 h1) hallT hr₁
    (by simp only [hmT 0 ((hiT 0).2 h0), hmT 1 ((hiT 1).2 h1), ↓reduceIte]; exact (hiso hc₁).1) h23
  have hk₂ := link_colours hpar hG hWB hj23 (num_port hj 2) (num_port hj 3) ((hiW 2).2 h2)
    ((hiW 3).2 h3) hallW hr₂
    (by simp only [hmW 2 ((hiW 2).2 h2), hmW 3 ((hiW 3).2 h3), ↓reduceIte]; exact (hiso hc₂).2)
    (by rw [hLW]; exact h23)
  rw [hLW] at hk₂
  obtain ⟨σ, hσ⟩ := exists_perm (ι := {e // e ∈ linkSet G B T})
    (fun e ↦ if Meets G T e.1 then c₁ e.1 else 0) (fun e ↦ if Meets G W e.1 then c₂ e.1 else 0)
    fun e f ↦ (hk₁ e.1 e.2 f.1 f.2).trans (hk₂ e.1 e.2 f.1 f.2).symm
  have hg := glue hr₁ (permute σ hr₂) fun e hT hW ↦ by
    have he : e ∈ linkSet G B T := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      unfold Meets at hT hW
      unfold Crosses Inside
      simp only [hWdef, hTdef, Finset.mem_sdiff, Finset.mem_inter] at hT hW ⊢
      tauto
    have := hσ ⟨e, he⟩
    simp only [hW, ↓reduceIte] at this ⊢
    exact this.symm
  have hun : T ∪ W = B := by
    ext x
    simp only [hWdef, hTdef, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  rw [hun] at hg
  refine (hetero_ne hP hB hg).1 ?_
  simp only [hmT 0 ((hiT 0).2 h0), hmT 1 ((hiT 1).2 h1), ↓reduceIte]
  exact (hiso hc₁).1

end Four
end FrankNonStrong
end GraphPuzzles
