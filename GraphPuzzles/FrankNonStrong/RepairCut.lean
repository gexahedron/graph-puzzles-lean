module

public import GraphPuzzles.FrankNonStrong.RepairSecond

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The second repair: the cut

"The remaining edges" and "The cut" of the proof of Lemma 5.16. Without a Frank pair some unit arc of
the rim is not deletable in `g'`. It is the only exit of a set `S`, and the divergences (2) give the
size of the cut and the form of `S`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

namespace Setup

variable {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E} {F U : E → ℤ}
  {σ : V → Bool} {i₁ i₂ : ℕ} {a₃ p' q' : V}

/-- The edges outside `D_*` are deletable in `f'` or in `g'`. -/
theorem exists_bad (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q')
    (hStr : StrongStatement.{u, v}) (hU : UnitStatement.{u, v}) (hZ : ZeroStatement.{u, v})
    (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5) (hP : ¬ HasPair G) :
    ∃ j < n, Odd j ∧ (j = 1 ∨ σ (r j) = false) ∧ ¬ IsDeletable G
      (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) (ed j) := by
  by_contra hcon
  push Not at hcon
  refine hP ⟨_, _, S.fp_strong hStr hG, S.gp_strong, fun e ↦ ?_⟩
  by_cases he : e ∈ C
  · obtain ⟨i, hi, rfl⟩ := S.frame.edAll e he
    by_cases h : Even i ∨ (i ≠ 1 ∧ σ (r i) = true)
    · exact .inl (S.fp_del_rim hStr hU hZ hG h5 hi h)
    · right
      push Not at h
      refine hcon i hi h.1 ?_
      by_cases h1 : i = 1
      · exact .inl h1
      · exact .inr (Bool.eq_false_iff.mpr (h.2 h1))
  · by_cases h : e = ou (r i₂)
    · subst h; exact .inl (S.fp_del_spoke hStr hU hG h5)
    · exact .inr (S.gp_del he h)

/-- The arcs of `D_*` pass the local test in `g'`. -/
theorem gp_local (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {j : ℕ} (hj : j < n)
    (ho : Odd j) (h : j = 1 ∨ σ (r j) = false) :
    PassesLocal G (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) (ed j) := by
  have F' := S.frame
  have hs := F'.simple
  have h3 := F'.three
  obtain ⟨no, hno⟩ := F'.odd
  obtain ⟨jo, hjo⟩ := ho
  have hj1 : j + 1 < n := by omega
  have hpos := S.gp_ed_pos j
  refine passes hs S.gp_ne hpos (b := r (j + 1)) (e₁ := ou (r j)) (e₂ := ou (r (j + 1)))
    (by rw [value_other hs _ (F'.edJoin j)]; exact neg_neg_of_pos hpos)
    (S.ou_ne_ed (F'.ne j) j) ?_ (S.ou_ne_ed (F'.ne _) j) ?_
  · rw [S.gp_ou (F'.ne j)]
    rcases h with rfl | h
    · simp only [true_or, or_true, ↓reduceIte, signOf_true S.signs.one]; norm_num
    · have hc : ¬ (ou (r j) = ou (r i₁) ∨ ou (r j) = ou (r 1) ∨ ou (r j) = ou (r 2)) := by
        rintro (h1 | h1 | h1)
        · have ha := (F'.anchor_iff (F'.ne i₁)).mp S.signs.anchor₁
          have ha' := (F'.anchor_iff (F'.ne j)).mpr (h1 ▸ ha)
          by_cases h2 : r j = r i₁
          · rw [h2, S.signs.pos₁] at h; cases h
          · exact S.ou_spoke_ne ha' S.signs.anchor₁ h2 h1
        · have h4 := F'.mate_joins S.mateP
          rw [← h1] at h4
          rcases joins_ends h4 (F'.ouAt _ (F'.ne j)) with h2 | h2
          · rw [h2, S.signs.one] at h; cases h
          · obtain ⟨e, he, ⟨eo, heo⟩, -, hr⟩ := S.rankP
            have := F'.inj_lt hj he (h2.trans hr.symm)
            omega
        · have h4 := F'.mate_joins S.mateQ
          rw [← h1] at h4
          rcases joins_ends h4 (F'.ouAt _ (F'.ne j)) with h2 | h2
          · have := F'.inj_lt hj (by omega) h2
            omega
          · rw [h2, S.q_ne.2.2.2.2.2.1] at h; cases h
      simp only [hc, ↓reduceIte, signOf_false h]; norm_num
  · rw [S.gp_ou (F'.ne _)]
    by_cases h1 : j = 1
    · subst h1
      simp only [or_true, ↓reduceIte, signOf_false S.neg_two]; norm_num
    · have h := h.resolve_left h1
      have hp : σ (r (j + 1)) = true := by
        have := S.signs.pair j hj ⟨jo, hjo⟩
        rw [h] at this
        simpa using this.symm
      have hc : ¬ (ou (r (j + 1)) = ou (r i₁) ∨ ou (r (j + 1)) = ou (r 1) ∨
          ou (r (j + 1)) = ou (r 2)) := by
        rintro (h1 | h1 | h1)
        · have ha := (F'.anchor_iff (F'.ne i₁)).mp S.signs.anchor₁
          have ha' := (F'.anchor_iff (F'.ne (j + 1))).mpr (h1 ▸ ha)
          by_cases h2 : r (j + 1) = r i₁
          · have := F'.inj_lt hj1 S.signs.lt₁ h2
            obtain ⟨k, hk⟩ := S.signs.odd₁
            omega
          · exact S.ou_spoke_ne ha' S.signs.anchor₁ h2 h1
        · have h4 := F'.mate_joins S.mateP
          rw [← h1] at h4
          rcases joins_ends h4 (F'.ouAt _ (F'.ne _)) with h2 | h2
          · have := F'.inj_lt hj1 (by omega) h2
            omega
          · rw [h2, S.p_ne.2.2.2.2.2] at hp; cases hp
        · have h4 := F'.mate_joins S.mateQ
          rw [← h1] at h4
          rcases joins_ends h4 (F'.ouAt _ (F'.ne _)) with h2 | h2
          · rw [h2, S.neg_two] at hp; cases hp
          · obtain ⟨e, he, ⟨eo, heo⟩, -, hr⟩ := S.rankQ
            have := F'.inj_lt hj1 he (h2.trans hr.symm)
            omega
      simp only [hc, ↓reduceIte, signOf_true hp]; norm_num

/-- **"The cut"**: the set `S` of Lemma 5.16. -/
theorem exists_set (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q')
    (hW : WeightStatement.{u, v}) (h5 : NoCyclicCutBelow G 5) {j : ℕ} (hj : j < n) (ho : Odd j)
    (h : j = 1 ∨ σ (r j) = false) (hbad : ¬ IsDeletable G
      (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) (ed j)) :
    ∃ X, IsRepairSet G w r p' q' i₁ X := by
  have F' := S.frame
  have hs := F'.simple
  have h3 := F'.three
  have hN : Fintype.card V - 1 = n := by rw [F'.card]; rfl
  obtain ⟨no, hno⟩ := F'.odd
  obtain ⟨jo, hjo⟩ := ho
  obtain ⟨X, hX⟩ : ∃ X, IsOnlyExit G
      (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) X (ed j) := by
    by_contra hcon
    exact hbad ((deletable V E G _ S.gp_strong (ed j)).1.mpr hcon)
  have hcyc := cyclicExit V E G _ S.gp_strong (ed j) X (S.gp_local hj ⟨jo, hjo⟩ h) hX
  have h5X := h5 X hcyc
  have hgj : |gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1) (ed j)| = 1 := by
    rw [abs_value (joins_left (F'.edJoin j)) (S.gp_ed hj)]
    have he : ¬ Even j := Nat.not_even_iff_odd.mpr ⟨jo, hjo⟩
    rcases h with h | h
    · simp only [h, ↓reduceIte]; norm_num
    · simp only [h, he, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  obtain ⟨-, -, hle⟩ := hW V E G _ S.gp_ne (ed j) X hX
  rw [hgj, S.gp_sum] at hle
  have ht : ∀ i, tail G (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) (ed i) =
      r i := fun i ↦ (tail_iff hs (S.gp_ne _) _).mpr (S.gp_ed_pos i)
  have hh : ∀ i, head G (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) (ed i) =
      r (i + 1) := fun i ↦ by
    rw [head_iff hs (S.gp_ne _), value_other hs _ (F'.edJoin i)]
    exact neg_neg_of_pos (S.gp_ed_pos i)
  obtain ⟨⟨hin, hout⟩, honly⟩ := hX
  rw [ht] at hin
  rw [hh] at hout
  have hstep : ∀ i < n, r i ∈ X → i ≠ j → r (i + 1) ∈ X := by
    intro i hi h1 h2
    by_contra h4
    exact h2 (F'.ed_inj hi hj (honly (ed i) ⟨by rwa [ht], by rwa [hh]⟩))
  refine ⟨X, by rw [hN]; exact S.signs.lt₁, S.signs.odd₁, S.signs.anchor₁, hcyc, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have : (cutCard G X : ℤ) ≤ 6 := by split_ifs at hle <;> omega
    omega
  · by_contra h4
    simp only [h4, ↓reduceIte] at hle
    split_ifs at hle <;> omega
  · intro h4
    simp only [h4, ↓reduceIte] at hle
    split_ifs at hle <;> omega
  · intro h4
    simp only [h4, ↓reduceIte] at hle
    split_ifs at hle <;> omega
  · obtain ⟨e, he, heo, -, hr⟩ := S.rankQ
    exact ⟨e, by rw [hN]; exact he, heo, hr⟩
  · intro h6
    rw [h6] at hle
    have hw : w ∈ X := by
      by_contra h4
      simp only [h4, ↓reduceIte] at hle
      split_ifs at hle <;> omega
    have hm : r 0 ∈ X := by
      by_contra h4
      simp only [h4, ↓reduceIte] at hle
      split_ifs at hle <;> omega
    refine ⟨hw, ?_⟩
    have hj1 : j + 1 < n := by omega
    have hex : ∃ t, j + 1 ≤ t ∧ r (t + 1) ∈ X := by
      refine ⟨n - 1, by omega, ?_⟩
      rw [show n - 1 + 1 = 0 + n by omega, F'.per]
      exact hm
    classical
    let t := Nat.find hex
    obtain ⟨ht1, ht2⟩ : j + 1 ≤ t ∧ r (t + 1) ∈ X := Nat.find_spec hex
    have htn : t ≤ n - 1 := Nat.find_min' hex ⟨by omega, by
      rw [show n - 1 + 1 = 0 + n by omega, F'.per]
      exact hm⟩
    have hlow : ∀ i ≤ j, r i ∈ X := by
      intro i
      induction i with
      | zero => exact fun _ ↦ hm
      | succ i ih => exact fun hi ↦ hstep i (by omega) (ih (by omega)) (by omega)
    have hmid : ∀ i, j + 1 ≤ i → i ≤ t → r i ∉ X := by
      intro i h1 h2 h4
      by_cases h7 : i = j + 1
      · exact hout (h7 ▸ h4)
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        exact Nat.find_min hex (show k < t by omega) ⟨by omega, h4⟩
    have hhigh : ∀ d, t + 1 + d < n → r (t + 1 + d) ∈ X := by
      intro d
      induction d with
      | zero => exact fun _ ↦ ht2
      | succ d ih => exact fun hd ↦ hstep (t + 1 + d) (by omega) (ih (by omega)) (by omega)
    have htout : r t ∉ X := hmid t ht1 le_rfl
    have hcross : Crosses G X (ed t) := by
      rcases F'.edJoin t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> unfold Crosses <;> rw [h1, h2]
      · exact .inr ⟨htout, ht2⟩
      · exact .inl ⟨ht2, htout⟩
    have hne : ed t ≠ ed j := fun h1 ↦ by
      have := F'.ed_inj (by omega) hj h1; omega
    have hc := cut_le _ S.gp_ne ⟨⟨by rwa [ht], by rwa [hh]⟩, honly⟩ hcross hne
    rw [hgj, S.gp_sum, h6, abs_value (joins_left (F'.edJoin t)) (S.gp_ed (by omega))] at hc
    have hval : ¬ Even t ∧ σ (r t) = false := by
      have h1 : t ≠ 1 := by omega
      simp only [h1, ↓reduceIte] at hc
      constructor
      · intro h2
        simp only [h2, ↓reduceIte] at hc
        norm_num at hc
        split_ifs at hc <;> omega
      · by_contra h2
        have h4 : ¬ Even t := by
          intro h2
          simp only [h2, ↓reduceIte] at hc
          norm_num at hc
          split_ifs at hc <;> omega
        have h7 : σ (r t) = true := by simpa using h2
        simp only [h4, h7, ↓reduceIte] at hc
        norm_num at hc
        split_ifs at hc <;> omega
    refine ⟨j + 1, t, by omega, ⟨jo + 1, by omega⟩, ht1, Nat.not_even_iff_odd.mp hval.1,
      by omega, ?_, ?_, ?_⟩
    · intro i hi
      rw [hN] at hi
      constructor
      · intro h1
        constructor
        · by_contra h2
          exact h1 (hlow i (by omega))
        · by_contra h2
          refine h1 ?_
          have := hhigh (i - (t + 1)) (by omega)
          rwa [show t + 1 + (i - (t + 1)) = i by omega] at this
      · exact fun h1 ↦ hmid i h1.1 h1.2
    · intro h1
      have := hval.2
      rw [h1, S.signs.pos₁] at this; cases this
    · intro h1
      have := hval.2
      rw [h1, S.q_ne.2.2.2.2.2.1] at this; cases this

end Setup

/-- **Lemma 5.16, second repair** (`nh:repair`). -/
theorem repair (hStr : StrongStatement.{u, v}) (hW : WeightStatement.{u, v})
    (hU : UnitStatement.{u, v}) (hZ : ZeroStatement.{u, v}) (hB : SnarkBasicStatement.{u, v})
    (hR : ReadingStatement.{u, v}) (hCon : ContactAssignStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hEnd : EndTypesStatement.{u, v}) : RepairStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 h6 hP w C r p' q' hS
  obtain ⟨n, ed, ou, F, U, σ, i₁, i₂, a₃, S, -, -⟩ :=
    exists_setup hB hR hGaps hRule hEnd hCon hG h5 h6 hP hS
  obtain ⟨j, hj, ho, h, hbad⟩ := S.exists_bad hStr hU hZ hG h5 hP
  obtain ⟨X, hX⟩ := S.exists_set hW h5 hj ho h hbad
  exact ⟨S.na0, i₁, X, hX⟩

end Repair
end FrankNonStrong
end GraphPuzzles
