module

public import GraphPuzzles.FrankNonStrong.FourBasic

@[expose] public section

/-!
# Cyclic 4-edge cuts: counting edges of cuts, and Lemma 6.2

* `cut_add`: `d(T) + d(S \ T) = d(S) + 2 e(T, S \ T)`;
* `cut_split`: the edges of a cut `δ(S)` inside `Bᶜ`, inside `B` and between them;
* `fourShore`: Lemma 6.2.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B : Finset V}

theorem cut_add {T : Finset V} (hT : T ⊆ S) :
    cutCard G T + cutCard G (S \ T) = cutCard G S + 2 * between G T (S \ T) := by
  unfold cutCard between
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h0 := @hT (G.endAt e 0)
  have h1 := @hT (G.endAt e 1)
  simp only [Crosses, Finset.mem_sdiff]
  by_cases a : G.endAt e 0 ∈ T <;> by_cases b : G.endAt e 1 ∈ T <;>
    by_cases c : G.endAt e 0 ∈ S <;> by_cases d : G.endAt e 1 ∈ S <;> simp_all

theorem between_comm (X Y : Finset V) : between G X Y = between G Y X := by
  unfold between
  congr 1
  ext e
  simp only [Finset.mem_filter]
  tauto

/-- The edges of the cut of `S` have both ends in `Bᶜ`, both ends in `B`, or belong to the cut of
`B`. -/
theorem cut_split₀ (S B : Finset V) :
    cutCard G S = between G (Bᶜ ∩ S) (Bᶜ \ S) + between G (B ∩ S) (B \ S) +
      ((ports G B).filter (Crosses G S)).card := by
  unfold cutCard between ports
  rw [Finset.filter_filter]
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Crosses, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
  by_cases a : G.endAt e 0 ∈ B <;> by_cases b : G.endAt e 1 ∈ B <;>
    by_cases c : G.endAt e 0 ∈ S <;> by_cases d : G.endAt e 1 ∈ S <;> simp [a, b, c, d]

theorem num_port {j : Fin 4 → E} (h : IsNumbering G B j) (i : Fin 4) : j i ∈ ports G B :=
  h.2 ▸ Finset.mem_image_of_mem j (Finset.mem_univ i)

theorem num_compl {j : Fin 4 → E} (h : IsNumbering G B j) : IsNumbering G Bᶜ j :=
  ⟨h.1, h.2.trans ports_compl.symm⟩

theorem num_exists {j : Fin 4 → E} (h : IsNumbering G B j) {e : E} (he : e ∈ ports G B) :
    ∃ i, e = j i := by
  rw [← h.2] at he
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 he
  exact ⟨i, hi.symm⟩

theorem num_card {j : Fin 4 → E} (h : IsNumbering G B j) (p : E → Prop)
    [DecidablePred p] : ((ports G B).filter p).card = ∑ i, if p (j i) then 1 else 0 := by
  rw [← h.2, Finset.card_filter, Finset.sum_image fun a _ b _ hab ↦ h.1 hab]

theorem crosses_port {e : E} (h : e ∈ ports G B) (S : Finset V) :
    Crosses G S e ↔ ¬ (innerEnd G B e ∈ S ↔ innerEnd G Bᶜ e ∈ S) := by
  unfold Crosses
  rcases ends_cases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> tauto

theorem cut_split {j : Fin 4 → E} (h : IsNumbering G B j) (S : Finset V) :
    cutCard G S = between G (Bᶜ ∩ S) (Bᶜ \ S) + between G (B ∩ S) (B \ S) +
      ∑ i, if (innerEnd G B (j i) ∈ S ↔ innerEnd G Bᶜ (j i) ∈ S) then 0 else 1 := by
  rw [cut_split₀ S B, num_card h]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := crosses_port (num_port h i) S
  by_cases hc : Crosses G S (j i)
  · simp [hc, this.1 hc]
  · simp [hc, not_not.1 (fun h' ↦ hc (this.2 h'))]

/-- The number of cut edges of a subset of `B`. -/
theorem cut_sub {j : Fin 4 → E} (h : IsNumbering G B j) {T : Finset V} (hT : T ⊆ B) :
    cutCard G T = between G T (B \ T) + ∑ i, if innerEnd G B (j i) ∈ T then 1 else 0 := by
  rw [cut_split h T]
  have h1 : Bᶜ ∩ T = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
    exact fun hx hxT ↦ hx (hT hxT)
  have h2 : between G (∅ : Finset V) (Bᶜ \ T) = 0 := by simp [between]
  rw [h1, h2, Finset.inter_eq_right.2 hT, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : innerEnd G Bᶜ (j i) ∉ T := fun h' ↦ innerEnd_compl_notMem (num_port h i) (hT h')
  simp only [this, iff_false]
  split_ifs <;> rfl

theorem cut_single (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : ∀ v, G.degree v = 3) (v : V) :
    cutCard G {v} = 3 := by
  rw [← h3 v, ← card_at hl]
  unfold cutCard
  congr 1
  ext e
  have := hl e
  simp only [Crosses, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
  constructor
  · tauto
  · rintro (h | h)
    · exact .inl ⟨h, fun h' ↦ this (h.trans h'.symm)⟩
    · exact .inr ⟨fun h' ↦ this (h'.trans h.symm), h⟩

theorem shore_compl {k : ℕ} (h : IsShore G S k) : IsShore G Sᶜ k :=
  ⟨⟨h.1.2, by rw [compl_compl]; exact h.1.1⟩, cutCard_compl.trans h.2⟩

/-- A set with a circuit in a snark has at least five vertices. -/
theorem five_le (hbasic : SnarkBasicStatement.{u, v}) (hG : IsSnark G) (h : HasCycle G S) :
    5 ≤ S.card :=
  ((hbasic V E G).2 hG).2.2.2.2.1 5 hG.girth S h

/-- A cut with three edges has a shore with one vertex. -/
theorem three_le (hcuts : CutsStatement.{u, v}) (hG : IsSnark G) (h : S.Nonempty)
    (h' : Sᶜ.Nonempty) : 3 ≤ cutCard G S ∧ (cutCard G S = 3 → S.card = 1 ∨ Sᶜ.card = 1) :=
  (hcuts V E G hG).1 S h fun h1 ↦ by simp [h1] at h'

/-- **Lemma 6.2** (`fc:lem:shore`), (i). -/
theorem distinct (hcuts : CutsStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hG : IsSnark G) (hS : IsShore G S 4) : DistinctPorts G S := by
  intro e he f hf hef hv
  have hl := hG.simple.loopless
  set v := innerEnd G S e with hvdef
  have hvS : v ∈ S := innerEnd_mem he
  have hate : AtVertex G e v := innerEnd_at e
  have hatf : AtVertex G f v := hv ▸ innerEnd_at f
  -- at most one edge at `v` is not `e` or `f`
  have hone : ∀ g h, AtVertex G g v → AtVertex G h v → g ≠ e → g ≠ f → h ≠ e → h ≠ f → g = h := by
    intro g h hg hh h1 h2 h3 h4
    by_contra hne
    have hsub : ({e, f, g, h} : Finset E) ⊆
        Finset.univ.filter fun e ↦ G.endAt e 0 = v ∨ G.endAt e 1 = v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← at_iff]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h5 := Finset.card_le_card hsub
    rw [card_at hl, hG.cubic, Finset.card_insert_of_notMem (by simp [hef, h1.symm, h3.symm]),
      Finset.card_insert_of_notMem (by simp [h2.symm, h4.symm]), Finset.card_pair hne] at h5
    omega
  have hcut := cut_add (G := G) (Finset.singleton_subset_iff.2 hvS)
  rw [cut_single hl hG.cubic, hS.2] at hcut
  have hbet : between G {v} (S \ {v}) ≤ 1 := by
    refine Finset.card_le_one.2 fun g hg h hh ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_sdiff] at hg hh
    have key : ∀ g, (G.endAt g 0 = v ∧ G.endAt g 1 ∈ S ∧ G.endAt g 1 ≠ v ∨
        (G.endAt g 0 ∈ S ∧ G.endAt g 0 ≠ v) ∧ G.endAt g 1 = v) →
        AtVertex G g v ∧ g ∉ ports G S := by
      intro g hg
      refine ⟨at_iff.2 (by tauto), inside_not_port ?_⟩
      unfold Inside
      rcases hg with ⟨h, h', _⟩ | ⟨⟨h, _⟩, h'⟩
      · exact ⟨h ▸ hvS, h'⟩
      · exact ⟨h, h' ▸ hvS⟩
    have h1 := key g hg
    have h2 := key h hh
    exact hone g h h1.1 h2.1 (fun h ↦ h1.2 (h ▸ he)) (fun h ↦ h1.2 (h ▸ hf))
      (fun h ↦ h2.2 (h ▸ he)) fun h ↦ h2.2 (h ▸ hf)
  have hcyc : HasCycle G (S \ {v}) := by
    obtain ⟨C, hC, hCs, hCe, hCi⟩ := hS.1.1
    refine ⟨C, hC, hCs, hCe, fun g hg ↦ ?_⟩
    have hno : ¬ AtVertex G g v := by
      intro hat
      have hs := hCe v
      rw [Finset.sum_eq_single g] at hs
      · have := hl g
        rw [at_iff] at hat
        rw [edgeIncidence_eq] at hs
        rcases hat with h | h
        · rw [ite_eq_left h, ite_eq_right fun h' ↦ this (h.trans h'.symm)] at hs
          exact absurd hs (by decide)
        · rw [ite_eq_left h, ite_eq_right fun h' ↦ this (h'.trans h.symm)] at hs
          exact absurd hs (by decide)
      · intro h hh hhg
        have : ¬ AtVertex G h v := fun hat' ↦ hhg (hone h g hat' hat
          (fun x ↦ inside_not_port (hCi h hh) (x ▸ he)) (fun x ↦ inside_not_port (hCi h hh) (x ▸ hf))
          (fun x ↦ inside_not_port (hCi g hg) (x ▸ he))
          fun x ↦ inside_not_port (hCi g hg) (x ▸ hf))
        rw [at_iff] at this
        push Not at this
        rw [edgeIncidence_eq, ite_eq_right this.1, ite_eq_right this.2, add_zero]
      · exact fun h ↦ absurd hg h
    rw [at_iff] at hno
    push Not at hno
    have := hCi g hg
    unfold Inside at this ⊢
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨⟨this.1, hno.1⟩, this.2, hno.2⟩
  have h5 := five_le hbasic hG hcyc
  have h6 := five_le hbasic hG hS.1.2
  have h7 : Sᶜ.card ≤ (S \ {v})ᶜ.card :=
    Finset.card_le_card (Finset.compl_subset_compl.2 Finset.sdiff_subset)
  have h8 := three_le hcuts hG (S := S \ {v}) (Finset.card_pos.1 (by omega))
    (Finset.card_pos.1 (by omega))
  have := h8.2 (by omega)
  omega

/-- **Lemma 6.2** (`fc:lem:shore`), (ii). -/
theorem two_le_between (hcuts : CutsStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hG : IsSnark G) (hS : IsShore G S 4) {T : Finset V} (hT : T ⊂ S) (hne : T.Nonempty) :
    2 ≤ between G T (S \ T) := by
  have hcut := cut_add (G := G) hT.1
  rw [hS.2] at hcut
  have h5 := five_le hbasic hG hS.1.1
  have h6 := five_le hbasic hG hS.1.2
  have hne' : (S \ T).Nonempty := Finset.sdiff_nonempty.2 hT.2
  have hcard := Finset.card_sdiff_add_card_eq_card hT.1
  have key : ∀ T' ⊆ S, T'.Nonempty → 3 ≤ cutCard G T' ∧ (cutCard G T' = 3 → T'.card = 1) := by
    intro T' hT' hn
    have h7 : Sᶜ.card ≤ T'ᶜ.card := Finset.card_le_card (Finset.compl_subset_compl.2 hT')
    have h8 := three_le hcuts hG hn (Finset.card_pos.1 (by omega : 0 < T'ᶜ.card))
    exact ⟨h8.1, fun h ↦ (h8.2 h).resolve_right (by omega)⟩
  have h1 := key T hT.1 hne
  have h2 := key (S \ T) Finset.sdiff_subset hne'
  by_contra hlt
  have := h1.2 (by omega)
  have := h2.2 (by omega)
  omega

/-- The form in which Lemma 6.2(ii) is applied: a set `S` that splits the shore `B`. -/
theorem two_le_split (hcuts : CutsStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hG : IsSnark G) (hB : IsShore G B 4) {a b : V} (ha : a ∈ B) (haS : a ∈ S) (hb : b ∈ B)
    (hbS : b ∉ S) : 2 ≤ between G (B ∩ S) (B \ S) := by
  have h : B \ S = B \ (B ∩ S) := by ext x; simp
  rw [h]
  refine two_le_between hcuts hbasic hG hB ⟨Finset.inter_subset_left, fun h' ↦ ?_⟩
    ⟨a, Finset.mem_inter.2 ⟨ha, haS⟩⟩
  exact hbS (Finset.mem_inter.1 (h' hb)).2

end Four
end FrankNonStrong
end GraphPuzzles
