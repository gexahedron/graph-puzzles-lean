module

public import GraphPuzzles.FrankNonStrong.RimTwo
public import GraphPuzzles.FrankNonStrong.StatementsRepair
public import GraphPuzzles.FrankNonStrong.StatementsCuts

@[expose] public section

/-!
# Theorem 5.1

The conclusion of the proof of Theorem 5.1 of *Graph Puzzles IV.10*.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A circuit of a 2-factor as a cyclic sequence. -/
theorem exists_cycSeq (hR : ReadingStatement.{u, v}) (hs : G.IsSimple) {F : Finset E}
    (hF : IsTwoFactor G F) {K : Finset V} (hK : K ∈ comps G F) :
    ∃ r : ℕ → V, (∀ i, r i ∈ K) ∧ (∀ i j, r i = r j ↔ i % K.card = j % K.card) ∧
      (∀ i, IsNbr G (r i) (r (i + 1))) ∧ CycSeq G r K.card := by
  obtain ⟨h3, h4, h5⟩ := hR V E G F K hs hK fun v _ ↦ hF v
  obtain ⟨m, hm⟩ := Fact.mem_comps.1 hK
  have hmK : m ∈ K := (Fact.comp_eq_iff hK m).1 hm
  have h6 := hF m
  rw [degIn_eq hs] at h6
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (F.filter fun e ↦ AtVertex G e m).card)
  rw [Finset.mem_filter] at he
  obtain ⟨x, hx⟩ := at_iff.1 he.2
  obtain ⟨r, hr, -, -⟩ := h4 m hmK e he.1 x hx
  have hinj := (h5 r hr).1
  have hstep : ∀ i, IsNbr G (r i) (r (i + 1)) := fun i ↦ by
    obtain ⟨e, -, he⟩ := hr.step i
    exact ⟨e, he⟩
  refine ⟨r, fun i ↦ ?_, hinj, hstep, h3, fun i hi j hj hij ↦ ?_, fun i _ ↦ hstep i, ?_⟩
  · have h7 : r (i % K.card) ∈ K := by
      have h8 := Finset.mem_image_of_mem r (Finset.mem_range.2 (Nat.mod_lt i (by omega : 0 < K.card)))
      rwa [hr.image] at h8
    rwa [(hinj (i % K.card) i).2 (Nat.mod_mod _ _)] at h7
  · have := (hinj i j).1 hij
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · have h7 := hstep (K.card - 1)
    rw [show K.card - 1 + 1 = 0 + K.card by omega, hr.period] at h7
    exact h7

/-- **Theorem 5.1.** -/
theorem nearHam_core (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hOrd : OrderStatement.{u, v}) (hBip : BipStatement.{u, v}) (hFive : NoFiveStatement.{u, v})
    (hLarge : NoLargeStatement.{u, v}) : NearHamStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 hN hPet
  by_contra hP
  have ce : IsCounterexample G := ⟨hG, h5, hPet, hN, hP⟩
  have hs := hG.simple
  have hcard := hOrd V E G ce
  have hg6 := girthSix_core hB hR hGap hRule hOrd V E G ce
  have h6 := (hFive V E G ce).2
  have hrim := everyRim_core hB hR hGap hRule V E G hG h5 hN hP
  have hbip : ∀ x, IsBipOn G (closedNbhd G x)ᶜ := fun x ↦
    hBip V E G hG h6 hg6 hP x (hrim x) fun X hX _ ↦ by
      by_contra hcon
      push Not at hcon
      exact hLarge V E G ce X ⟨hX, hcon.1, hcon.2⟩
  have hlong : ∀ (L : ℕ) (s : ℕ → V), CycSeq G s L → Odd L → Fintype.card V ≤ 2 * L :=
    fun L s h1 h2 ↦ odd_long hG hbip h1 h2
  -- the Hamilton path and the 2-factor
  obtain ⟨w⟩ := ((hB V E G).2 hG).2.1
  obtain ⟨C, hC⟩ := hrim w
  obtain ⟨m, hm⟩ := exists_nbr hG w
  obtain ⟨r, hr0, c⟩ := exists_reading hB hR hG hC (m := m)
    (by obtain ⟨e, he⟩ := hm; exact (joins_ne hs he).symm)
  subst hr0
  obtain ⟨J, -, hJ, hF, K₁, K₂, hne, hodd, -, -⟩ :=
    hamPathFactor_core hB V E G hG _ (spokePath_ham c hm)
  have hK₁ : K₁ ∈ oddComponents G Jᶜ := by rw [hodd]; simp
  have hK₂ : K₂ ∈ oddComponents G Jᶜ := by rw [hodd]; simp
  obtain ⟨hc₁, ho₁⟩ := Finset.mem_filter.1 hK₁
  obtain ⟨hc₂, ho₂⟩ := Finset.mem_filter.1 hK₂
  obtain ⟨a, haK, hai, haa, hac⟩ := exists_cycSeq hR hs hF hc₁
  obtain ⟨b, hbK, hbi, hbb, hbc⟩ := exists_cycSeq hR hs hF hc₂
  have hdisj : Disjoint K₁ K₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne (((Fact.comp_eq_iff hc₁ x).2 h1).symm.trans ((Fact.comp_eq_iff hc₂ x).2 h2))
  have hle := Finset.card_le_univ (K₁ ∪ K₂)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have hl₁ := hlong _ _ hac ho₁
  have hl₂ := hlong _ _ hbc ho₂
  have hk : K₂.card = K₁.card := by omega
  have hab : ∀ i j, a i ≠ b j := fun i j h ↦
    Finset.disjoint_left.1 hdisj (haK i) (h ▸ hbK j)
  -- an edge between the two circuits belongs to the matching
  have hcross : ∀ {K : Finset V}, K ∈ comps G Jᶜ → ∀ {x y : V}, x ∉ K → y ∈ K → IsNbr G x y →
      ∃ e ∈ J, G.Joins e x y := by
    rintro K hK x y hx hy ⟨e, he⟩
    refine ⟨e, ?_, he⟩
    by_contra heJ
    obtain ⟨z, rfl⟩ := Fact.mem_comps.1 hK
    exact Iso.not_crosses_comp z (Finset.mem_compl.2 heJ)
      ((crosses_joins he).2 ⟨fun h ↦ absurd h hx, fun h ↦ absurd hy h⟩)
  refine TwoCyc.false (G := G) (M := fun x y ↦ ∃ e ∈ J, G.Joins e x y) (a := a) (b := b)
    (k := K₁.card) ⟨ho₁, by omega, hai, by rwa [hk] at hbi, hab, haa, hbb, fun i ↦ ?_, fun j ↦ ?_,
      ?_, ?_, ?_, fun L s h1 h2 ↦ ?_, fun x y z t h1 h2 h3 h4 h7 h8 ↦
        no_four hB hG hg6 h1 h2 h3 h4 h7 h8⟩
  · obtain ⟨j, -, hj⟩ := nbr_on hbc ho₂ (hbip (a i)) fun j _ h ↦ hab i j h.symm
    exact ⟨j, hcross hc₂ (Finset.disjoint_left.1 hdisj (haK i)) (hbK j) hj⟩
  · obtain ⟨i, -, hi⟩ := nbr_on hac ho₁ (hbip (b j)) fun i _ h ↦ hab i j h
    exact ⟨i, hcross hc₁ (Finset.disjoint_right.1 hdisj (hbK j)) (haK i) hi⟩
  · rintro x y ⟨e, -, he⟩
    exact ⟨e, he⟩
  · rintro x y ⟨e, h1, he⟩
    exact ⟨e, h1, joins_symm he⟩
  · rintro x y z ⟨e, h1, he⟩ ⟨f, h2, hf⟩
    have h3 := hJ x
    rw [degIn_eq hs] at h3
    obtain ⟨g, hg⟩ := Finset.card_eq_one.1 h3
    have h4 : e ∈ J.filter fun e ↦ AtVertex G e x := Finset.mem_filter.2 ⟨h1, at_iff.2 ⟨_, he⟩⟩
    have h7 : f ∈ J.filter fun e ↦ AtVertex G e x := Finset.mem_filter.2 ⟨h2, at_iff.2 ⟨_, hf⟩⟩
    rw [hg, Finset.mem_singleton] at h4 h7
    subst h4
    subst h7
    exact joins_right hs he hf
  · have := hlong L s h1 h2
    omega

end Rim
end FrankNonStrong
end GraphPuzzles
