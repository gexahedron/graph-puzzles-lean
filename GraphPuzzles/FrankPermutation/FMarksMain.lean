module

public import GraphPuzzles.FrankPermutation.FMarksLocal

@[expose] public section

/-!
# Two marks with the contact edges in `Q`

The contract theorem `twoMarksQStatement` (Lemma 3.2 of *Graph Puzzles IV.9* in the case
`ya, bz ∈ Q`). The end of the proof replaces the passages of the paper by two auxiliary
assignments on a shore `Y` without the ends of the root spoke: `F` on `Q ∩ T`, and `F` on the
spokes outside `T`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FMarks

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow BergeFulkersonPermutation

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n} {T : Finset (PEdge n)} {a b : Bool × Fin n}
  {U F : PEdge n → ℤ} {e₁ e₂ : PEdge n} {y z : Bool × Fin n}

namespace Ctx

theorem sum_div_U (C : Ctx π r T a b U F e₁ e₂ y z) (X : Finset (Bool × Fin n)) :
    ∑ v ∈ X, divergence (permGraph π) U v =
      (if a ∈ X then 1 else 0) - (if b ∈ X then 1 else 0) := by
  have h : ∀ v, divergence (permGraph π) U v =
      (if v = a then 1 else 0) - (if v = b then 1 else 0) := by
    intro v
    rw [C.mark.div v]
    have := C.mark.ne
    by_cases ha : v = a
    · subst ha; simp [this]
    · by_cases hb : v = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem sum_div_f (C : Ctx π r T a b U F e₁ e₂ y z) (X : Finset (Bool × Fin n)) :
    ∑ v ∈ X, divergence (permGraph π) (fOf F U) v =
      2 * ((if a ∈ X then 1 else 0) - (if b ∈ X then 1 else 0)) := by
  simp only [div_fOf, C.hFd, zero_add, ← Finset.mul_sum, C.sum_div_U]

theorem sum_div_g (C : Ctx π r T a b U F e₁ e₂ y z) (X : Finset (Bool × Fin n)) :
    ∑ v ∈ X, divergence (permGraph π) (gOf F U) v =
      -((if a ∈ X then 1 else 0) - (if b ∈ X then 1 else 0)) := by
  simp only [div_gOf, C.hFd, mul_zero, zero_sub, Finset.sum_neg_distrib, C.sum_div_U]

/-- Every edge of `K` outside `Q` is a spoke. -/
theorem spoke_of {e : PEdge n} (h : e ∈ KSet π r) (hQ : e ∉ QSet π r) : ∃ i, e = .inr i := by
  rcases Finset.mem_union.1 h with h | h
  · exact absurd h hQ
  · obtain ⟨i, hi, -⟩ := (Finset.mem_filter.1 h).2
    exact ⟨i, hi⟩

/-- The end of the proof: a shore without the ends of the root spoke whose cut consists of rim
edges of weight one in `f` contains both marks or none. -/
theorem no_shore (C : Ctx π r T a b U F e₁ e₂ y z) {Y : Finset (Bool × Fin n)}
    (hY : ∀ v ∈ Y, lab π v ≠ r)
    (hc : ∀ e, Crosses (permGraph π) Y e → |fOf F U e| = 1 ∧ ∀ i, e ≠ .inr i) :
    ∑ v ∈ Y, divergence (permGraph π) U v = 0 := by
  let h : PEdge n → ℤ := fun e ↦ if e ∈ QSet π r ∧ e ∈ T then F e else 0
  let k : PEdge n → ℤ := fun e ↦ if e ∈ KSet π r ∧ e ∉ QSet π r ∧ e ∉ T then F e else 0
  have s1 : ∑ v ∈ Y, divergence (permGraph π) (fun e ↦ h e + U e) v = 0 := by
    refine sum_div_eq_zero fun e he ↦ ?_
    obtain ⟨h1, h2⟩ := hc e he
    have hQ : e ∈ KSet π r → e ∈ QSet π r := fun hK ↦ by
      by_contra hQ
      obtain ⟨i, hi⟩ := spoke_of hK hQ
      exact h2 i hi
    rcases C.types e with ⟨-, h3, h4⟩ | ⟨hT, h3, h4⟩ | ⟨-, hT, h3, h4⟩
    · unfold fOf at h1
      rcases h4 with h4 | h4 <;> rw [h3, h4] at h1 <;> norm_num at h1
    · simp only [h, hQ (C.mark.sub hT), hT, and_self, ↓reduceIte]
      unfold fOf at h1
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rw [h3, h4] at h1 ⊢ <;>
        first | rfl | norm_num at h1
    · simp only [h, hT, and_false, ↓reduceIte, h4, add_zero]
  have s2 : ∑ v ∈ Y, divergence (permGraph π) k v = 0 := by
    refine sum_div_eq_zero fun e he ↦ ?_
    simp only [k]
    split_ifs with hk
    · obtain ⟨i, hi⟩ := spoke_of hk.1 hk.2.1
      exact absurd hi ((hc e he).2 i)
    · rfl
  have s3 : ∀ v ∈ Y, divergence (permGraph π) (fun e ↦ h e + U e) v +
      divergence (permGraph π) k v = 2 * divergence (permGraph π) U v := by
    intro v hv
    obtain ⟨ej, ei, eo, hs, hj, hi, ho, oj, oi, oo, ht⟩ := C.frame v
    have hadd : ∀ e, ov (permGraph π) (fun e ↦ h e + U e) e v =
        ov (permGraph π) h e v + ov (permGraph π) U e v := by
      intro e; unfold ov; split_ifs <;> ring
    have hh : ∀ e, ov (permGraph π) h e v =
        if e ∈ QSet π r ∧ e ∈ T then ov (permGraph π) F e v else 0 := by
      intro e
      by_cases hq : e ∈ QSet π r ∧ e ∈ T
      · unfold ov; simp only [h, hq, and_self, ↓reduceIte]
      · unfold ov; simp only [h, hq, ↓reduceIte, ite_self, sub_zero]
    have hk : ∀ e, ov (permGraph π) k e v =
        if e ∈ KSet π r ∧ e ∉ QSet π r ∧ e ∉ T then ov (permGraph π) F e v else 0 := by
      intro e
      by_cases hq : e ∈ KSet π r ∧ e ∉ QSet π r ∧ e ∉ T
      · unfold ov; simp only [k, hq, not_false_eq_true, and_self, ↓reduceIte]
      · unfold ov; simp only [k, hq, ↓reduceIte, ite_self, sub_zero]
    have hdQ := hs.deg (QSet π r)
    have hjQ : ej ∉ QSet π r := fun h ↦ hj (Finset.mem_union_left _ h)
    have hv' := hY v hv
    simp only [C.degQ v, hv', ↓reduceIte, Cover.ind, hjQ, zero_add] at hdQ
    rw [hs.div, hs.div, hs.div]
    simp only [hadd, hh, hk, oj, oi, oo, hi, ho, true_and, ite_self]
    have h1 := C.h₁
    have h2 := C.h₂
    by_cases qi : ei ∈ QSet π r
    · have qo : eo ∉ QSet π r := fun q ↦ by simp [qi, q] at hdQ
      rcases ht with ⟨-, -, -, ht | ht⟩ | ht | ht
      · simp [qi, qo, ht.1, ht.2.1]
        omega
      · simp [qi, qo, ht.1, ht.2.1]
        omega
      · simp [qi, qo, ht.2.2.2.2.1, ht.2.2.2.2.2.1]
        omega
      · exact absurd (ht.2.2.2.2.2.2 ▸ h2) qo
    · have qo : eo ∈ QSet π r := by
        by_contra q; simp [qi, q] at hdQ
      rcases ht with ⟨-, -, -, ht | ht⟩ | ht | ht
      · simp [qi, qo, ht.1, ht.2.1]
        omega
      · simp [qi, qo, ht.1, ht.2.1]
        omega
      · exact absurd (ht.2.2.2.2.2.2 ▸ h1) qi
      · simp [qi, qo, ht.2.2.2.2.1, ht.2.2.2.2.2.1]
        omega
  have s4 := Finset.sum_congr rfl s3
  rw [Finset.sum_add_distrib, s1, s2, ← Finset.mul_sum] at s4
  omega

/-- The cut of a set with only one exit is cyclic and has at least four edges; the total weight of
the other edges of the cut. -/
theorem cut_facts (C : Ctx π r T a b U F e₁ e₂ y z) (hce : CyclicExitStatement.{0, 0})
    (hmc : ModelCutsStatement) (how : OutWeightStatement.{0, 0}) {w : PEdge n → ℤ}
    (hw : ∀ e, w e ≠ 0) (hs : IsStrong (permGraph π) (orientationOf w)) {e : PEdge n}
    {X : Finset (Bool × Fin n)} (hp : PassesLocal (permGraph π) (orientationOf w) e)
    (hX : IsOnlyExit (permGraph π) (orientationOf w) X e) :
    IsCyclicCut (permGraph π) X ∧ 4 ≤ cutCard (permGraph π) X ∧
      cutCard (permGraph π) X =
        ((Finset.univ.filter (Crosses (permGraph π) X)).erase e).card + 1 ∧
      ∑ e' ∈ (Finset.univ.filter (Crosses (permGraph π) X)).erase e, |w e'| =
        |w e| - ∑ v ∈ X, divergence (permGraph π) w v := by
  have hc := hce _ _ (permGraph π) _ hs e X hp hX
  refine ⟨hc, ((hmc n π (by have := C.hn; omega)).2.2 C.hn X hc).1, ?_, ?_⟩
  · refine (Finset.card_erase_add_one ?_).symm
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨h1, h2⟩ := hX.1
    unfold tail at h1
    unfold head at h2
    rcases Fin.exists_fin_two.mp ⟨orientationOf w e, rfl⟩ with h | h
    · rw [h] at h1 h2; exact .inl ⟨h1, h2⟩
    · rw [h] at h1 h2; exact .inr ⟨h2, h1⟩
  · rw [← outWeight_compl hX]
    exact ((how _ _ (permGraph π) w X).2.2.2 hw e hX).2

theorem card_le_sum {w : PEdge n → ℤ} (hw : ∀ e, w e ≠ 0) (S : Finset (PEdge n)) :
    (S.card : ℤ) ≤ ∑ e ∈ S, |w e| := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_le_sum fun e _ ↦ by
    have := abs_pos.2 (hw e)
    push_cast; omega

/-- The deletable edges of `g`. -/
theorem deletable_g (C : Ctx π r T a b U F e₁ e₂ y z) (hse : StrongExitStatement.{0, 0})
    (hce : CyclicExitStatement.{0, 0}) (hmc : ModelCutsStatement)
    (how : OutWeightStatement.{0, 0}) (hs : IsStrong (permGraph π) (orientationOf (gOf F U)))
    {e : PEdge n} (he : |gOf F U e| = 1 ∨ e = e₁ ∨ e = e₂) :
    IsDeletable (permGraph π) (orientationOf (gOf F U)) e := by
  by_contra hd
  obtain ⟨X, hX⟩ := exists_onlyExit hse hs hd
  have hp : PassesLocal (permGraph π) (orientationOf (gOf F U)) e := by
    rcases he with he | rfl | rfl
    · exact C.passes_g he
    · exact C.passes_g₁
    · exact C.passes_g₂
  obtain ⟨-, h4, hcard, hsum⟩ := C.cut_facts hce hmc how C.g_ne hs hp hX
  have hle := card_le_sum C.g_ne ((Finset.univ.filter (Crosses (permGraph π) X)).erase e)
  rw [hsum, C.sum_div_g] at hle
  have hz : ∀ e', e' ∈ QSet π r → e' ∉ T → |gOf F U e'| = 2 := by
    intro e' hQ hT
    have hK : e' ∈ KSet π r := Finset.mem_union_left _ hQ
    rcases C.types e' with h | h | h
    · exact absurd h.1 (C.not_J hK)
    · exact absurd h.1 hT
    · unfold gOf
      rcases h.2.2.1 with h' | h' <;> rw [h', h.2.2.2] <;> norm_num
  rcases he with he | rfl | rfl
  · rw [he] at hle
    split_ifs at hle <;> omega
  · rw [hz e C.h₁ C.not_mem₁] at hle
    have hh : a ∉ X := by
      have : head (permGraph π) (orientationOf (gOf F U)) e = a := by
        rw [head_iff C.nl (C.g_ne e), ov_gOf, C.o₁]
        have hU : U e = 0 := by
          refine C.mark.signs.1 _ ?_
          rw [Finset.mem_union]
          exact fun h ↦ h.elim (C.not_J (Finset.mem_union_left _ C.h₁)) C.not_mem₁
        rw [ov_zero hU]; norm_num
      exact this ▸ hX.1.2
    simp only [hh, ↓reduceIte] at hle
    split_ifs at hle <;> omega
  · rw [hz e C.h₂ C.not_mem₂] at hle
    have hh : b ∈ X := by
      have : tail (permGraph π) (orientationOf (gOf F U)) e = b := by
        rw [tail_iff C.nl (C.g_ne e), ov_gOf, C.o₂]
        have hU : U e = 0 := by
          refine C.mark.signs.1 _ ?_
          rw [Finset.mem_union]
          exact fun h ↦ h.elim (C.not_J (Finset.mem_union_left _ C.h₂)) C.not_mem₂
        rw [ov_zero hU]; norm_num
      exact this ▸ hX.1.1
    simp only [hh, ↓reduceIte] at hle
    split_ifs at hle <;> omega

/-- The deletable edges of `f`. -/
theorem deletable_f (C : Ctx π r T a b U F e₁ e₂ y z) (hse : StrongExitStatement.{0, 0})
    (hce : CyclicExitStatement.{0, 0}) (hmc : ModelCutsStatement)
    (how : OutWeightStatement.{0, 0}) (hs : IsStrong (permGraph π) (orientationOf (fOf F U)))
    {e : PEdge n} (he : |fOf F U e| = 1) (h1 : e ≠ e₁) (h2 : e ≠ e₂) :
    IsDeletable (permGraph π) (orientationOf (fOf F U)) e := by
  by_contra hd
  obtain ⟨X, hX⟩ := exists_onlyExit hse hs hd
  obtain ⟨hcyc, h4, hcard, hsum⟩ := C.cut_facts hce hmc how C.f_ne hs (C.passes_f he h1 h2) hX
  have hle := card_le_sum C.f_ne ((Finset.univ.filter (Crosses (permGraph π) X)).erase e)
  rw [he, C.sum_div_f] at hsum
  rw [hsum] at hle
  have hab : a ∉ X ∧ b ∈ X := by
    constructor
    · intro h; simp only [h, ↓reduceIte] at hle; split_ifs at hle <;> omega
    · by_contra h; simp only [h, ↓reduceIte] at hle; split_ifs at hle <;> omega
  have h3 : ∑ e' ∈ (Finset.univ.filter (Crosses (permGraph π) X)).erase e, |fOf F U e'| = 3 := by
    rw [hsum]; simp [hab]
  have hunit : ∀ e', Crosses (permGraph π) X e' → |fOf F U e'| = 1 := by
    intro e' hc
    by_cases hee : e' = e
    · rw [hee, he]
    · by_contra hne
      have hpos := abs_pos.2 (C.f_ne e')
      have hmem : e' ∈ (Finset.univ.filter (Crosses (permGraph π) X)).erase e := by
        simp [hee, hc]
      have hle' := card_le_sum C.f_ne
        (((Finset.univ.filter (Crosses (permGraph π) X)).erase e).erase e')
      have hs' := Finset.add_sum_erase _ (fun e ↦ |fOf F U e|) hmem
      have hc' := Finset.card_erase_add_one hmem
      rw [h3] at hs'
      omega
  obtain ⟨-, -, hsp, I, -, hI⟩ :=
    ((hmc n π (by have := C.hn; omega)).2.2 C.hn X hcyc).2 (by
      simp only [hab, ↓reduceIte] at hle; omega)
  have hspoke : ∀ e', Crosses (permGraph π) X e' → ∀ i, e' ≠ .inr i := by
    rintro e' hc i rfl
    have := Finset.card_eq_zero.1 hsp
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hc⟩) (by rw [this]; simp)
  have hmem : ∀ v, v ∈ X ↔ lab π v ∈ I := fun v ↦ by rw [hI]; simp [over]
  by_cases hr : r ∈ I
  · have := C.no_shore (Y := Xᶜ) (fun v hv hv' ↦ by
      rw [Finset.mem_compl, hmem, hv'] at hv; exact hv hr) fun e' hc ↦ by
        have hc' : Crosses (permGraph π) X e' := by
          unfold Crosses at hc ⊢
          simp only [Finset.mem_compl, not_not] at hc
          tauto
        exact ⟨hunit e' hc', hspoke e' hc'⟩
    rw [C.sum_div_U] at this
    simp [hab] at this
  · have := C.no_shore (Y := X) (fun v hv hv' ↦ by
      rw [hmem, hv'] at hv; exact hr hv) fun e' hc ↦ ⟨hunit e' hc, hspoke e' hc⟩
    rw [C.sum_div_U] at this
    simp [hab] at this

theorem hasPair (C : Ctx π r T a b U F e₁ e₂ y z) (hse : StrongExitStatement.{0, 0})
    (hce : CyclicExitStatement.{0, 0}) (hmc : ModelCutsStatement)
    (how : OutWeightStatement.{0, 0}) (hfl : FlowStatement.{0, 0}) : HasPair (permGraph π) := by
  have h3 := (hmc n π (by have := C.hn; omega)).2.1
  have hsf : IsStrong (permGraph π) (orientationOf (fOf F U)) := by
    refine (hfl _ _ (permGraph π) _ h3 C.f_ne).1 fun X ↦ ?_
    rw [C.sum_div_f]
    split_ifs <;> norm_num
  have hsg : IsStrong (permGraph π) (orientationOf (gOf F U)) := by
    refine (hfl _ _ (permGraph π) _ h3 C.g_ne).1 fun X ↦ ?_
    rw [C.sum_div_g]
    split_ifs <;> norm_num
  refine ⟨_, _, hsf, hsg, fun e ↦ ?_⟩
  have hg := fun he ↦ C.deletable_g hse hce hmc how hsg (e := e) he
  have hf := fun he ↦ C.deletable_f hse hce hmc how hsf (e := e) he
  by_cases h12 : e = e₁ ∨ e = e₂
  · exact .inr (hg (.inr h12))
  · simp only [not_or] at h12
    by_cases hu : |gOf F U e| = 1
    · exact .inr (hg (.inl hu))
    · refine .inl (hf ?_ h12.1 h12.2)
      unfold gOf at hu
      unfold fOf
      rcases C.types e with ⟨-, h, h' | h'⟩ | ⟨-, h | h, h' | h'⟩ | ⟨-, -, h | h, h'⟩ <;>
        rw [h, h'] at hu ⊢ <;>
          first | rfl | norm_num at hu

end Ctx

/-- The marks lie on different circuits of `K`. -/
theorem marks_apart (hodd : OddStatement) (hn : n % 2 = 1) (hn5 : 5 ≤ n)
    (hr : ¬ FConn (permGraph π) (KSet π r) (false, r) (true, π r))
    (hm : IsMarked π r T a b U) : ¬ FConn (permGraph π) (KSet π r) a b := by
  intro hab
  have ho := (hodd n π r hn (by omega)).2 hr
  have key : ∀ c, comp (permGraph π) (KSet π r) c ∈ oddComponents (permGraph π) (KSet π r) →
      FConn (permGraph π) (KSet π r) c a := by
    intro c hc
    obtain ⟨w, hw, h1⟩ := Iso.exists_degreeIn_ne_one (permGraph π) hm.sub hc
    rw [Iso.mem_comp] at hw
    rw [hm.cover w] at h1
    by_cases h : w = a ∨ w = b
    · rcases h with rfl | rfl
      · exact hw
      · exact hw.trans (Iso.FConn.symm hab)
    · simp [h] at h1
  exact hr ((key _ (by rw [ho]; simp)).trans (Iso.FConn.symm (key _ (by rw [ho]; simp))))

/-- **Lemma 3.2** in the case `ya, bz ∈ Q`. -/
theorem twoMarksQStatement (hse : StrongExitStatement.{0, 0}) (hce : CyclicExitStatement.{0, 0})
    (hmc : ModelCutsStatement) (how : OutWeightStatement.{0, 0}) (hfl : FlowStatement.{0, 0})
    (hd : DirectionStatement.{0, 0}) (hrs : RootSetsStatement) (hodd : OddStatement) :
    TwoMarksQStatement := by
  intro n π r hn hn5 hr T a b U hm hc
  obtain ⟨⟨y, ⟨e₁, h₁, j₁⟩, t, ht, hty⟩, z, ⟨e₂, h₂, j₂⟩, t', ht', htz⟩ := hc
  obtain ⟨hKJ, -, hdK, hdQ, -, -⟩ := hrs n π r hn (by omega)
  have hl := no_loop (by omega : 2 ≤ n) π
  obtain ⟨F, hF, hFd, o₁, o₂⟩ := exists_direction hd hl hdK (marks_apart hodd hn hn5 hr hm)
    (e₁ := e₁) (e₂ := e₂) (Finset.mem_union_left _ h₁) (Finset.mem_union_left _ h₂)
    (by rcases j₁ with h | h; exacts [.inr h.2, .inl h.1])
    (by rcases j₂ with h | h; exacts [.inl h.1, .inr h.2])
  have C : Ctx π r T a b U F e₁ e₂ y z :=
    ⟨hn5, hm, hKJ, hdK, hdQ, hF, hFd, h₁, h₂, o₁, o₂, j₁, j₂, ⟨t, ht, leaves_ov hl hty⟩,
      ⟨t', ht', enters_ov hl htz⟩⟩
  exact C.hasPair hse hce hmc how hfl

end FMarks
end FrankPermutation
end GraphPuzzles
