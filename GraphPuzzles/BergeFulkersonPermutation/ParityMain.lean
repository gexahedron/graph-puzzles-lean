module

public import GraphPuzzles.BergeFulkersonPermutation.ParityGroups
public import GraphPuzzles.BergeFulkersonPermutation.ParityGap

@[expose] public section

/-!
# The parity test

`twoGroupStatement`, `fourGroupStatement` and `parityStatement` (Lemma 3.1 of the paper).
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Parity

variable {W : Type} [Fintype W] [DecidableEq W] {S : MarkSystem W}

theorem twoGroupStatement : TwoGroupStatement := twoGroup

theorem fourGroupStatement (hR : Rain4Statement) (hB : Bin4Statement) : FourGroupStatement :=
  fourGroup hR hB

/-- The words of a set, constant on the pairs of a pairing, are counted in a labelling. -/
theorem card_const {X : Type} {h : ℕ} (E : X ≃ Fin h × Fin 4) (A : Set (GWord h))
    (J : Equiv.Perm X) :
    Nat.card {t : X → Fin 4 // t ∈ {t : X → Fin 4 | (fun y ↦ t (E.symm y)) ∈ A} ∧
        ∀ x, t (J x) = t x} =
      Nat.card {t : GWord h // t ∈ A ∧ ∀ y, t (E.permCongr J y) = t y} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (E.arrowCongr (Equiv.refl _)) fun t ↦
    and_congr Iff.rfl ?_)
  rw [← E.forall_congr_right]
  refine forall_congr' fun x ↦ ?_
  simp [Equiv.permCongr_apply]

/-- If the group statement holds for the sets `R`, `B` of words, and an odd number of words of
`B` satisfies the gap equations, some valid assignment has its terminal word in `R`. -/
theorem exists_valid (hT : TransferStatement) (hBin : BinaryStatement) {h : ℕ}
    {R B : Set (GWord h)} (hB : ∀ t ∈ B, ∀ x, (t x).val < 2)
    (hRB : ∀ J : Equiv.Perm (Fin h × Fin 4), (∀ x, J (J x) = x) → (∀ x, J x ≠ x) →
      Nat.card {t : GWord h // t ∈ R ∧ ∀ x, t (J x) = t x} % 2 =
        Nat.card {t : GWord h // t ∈ B ∧ ∀ x, t (J x) = t x} % 2)
    (hm : S.Marked) {nm : Equiv.Perm (Mk S)} {g : Mk S → ℕ}
    (hg : ∀ w, IsGap S w (nm w) (g w)) (E : S.Term ≃ Fin h × Fin 4)
    (hodd : Nat.card {t : GWord h // t ∈ B ∧ ∀ y, ((t y).val +
      (t (E.permCongr (gapPair nm) y)).val + gapDiff nm g (E.symm y)) % 2 = 0} % 2 = 1) :
    ∃ c, S.Valid c ∧ (fun y ↦ S.term c (E.symm y)) ∈ R := by
  have h1 := hT W S {t | (fun y ↦ t (E.symm y)) ∈ R} {t | (fun y ↦ t (E.symm y)) ∈ B} (by
    intro J hJ hne
    rw [card_const, card_const]
    refine hRB _ (fun y ↦ ?_) fun y e ↦ ?_
    · simp [Equiv.permCongr_apply, hJ]
    · rw [Equiv.permCongr_apply, ← Equiv.eq_symm_apply] at e
      exact hne _ e)
  have h2 := hBin W S {t | (fun y ↦ t (E.symm y)) ∈ B} hm (by
    intro t ht x
    have := hB _ ht (E x)
    simpa using this)
  have h3 : Nat.card {t : S.Term → Fin 4 // t ∈ {t : S.Term → Fin 4 |
        (fun y ↦ t (E.symm y)) ∈ B} ∧ S.GapEq t} =
      Nat.card {t : GWord h // t ∈ B ∧ ∀ y, ((t y).val +
        (t (E.permCongr (gapPair nm) y)).val + gapDiff nm g (E.symm y)) % 2 = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (E.arrowCongr (Equiv.refl _)) fun t ↦
      and_congr Iff.rfl ?_)
    rw [gapEq_iff hg, ← E.forall_congr_right]
    refine forall_congr' fun x ↦ ?_
    simp [Equiv.permCongr_apply]
  rw [h2, h3, hodd] at h1
  have h4 : Nat.card {c : W → Fin 4 // S.Valid c ∧
      S.term c ∈ {t : S.Term → Fin 4 | (fun y ↦ t (E.symm y)) ∈ R}} ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact absurd h1 (by decide)
  obtain ⟨⟨c, hc⟩⟩ := (Nat.card_ne_zero.1 h4).1
  exact ⟨c, hc⟩

/-- A valid assignment whose four terminals at each letter have different colours is a
colouring. -/
theorem isColouring_of {h : ℕ} {E : S.Term ≃ Fin h × Fin 4}
    (hE : ∀ x y, (E x).1 = (E y).1 ↔ (x.1 = y.1 ∨ x.1 = pm y.1)) {c : W → Fin 4}
    (hc : S.Valid c)
    (hR : ∀ g i j, S.term c (E.symm (g, i)) = S.term c (E.symm (g, j)) → i = j) :
    S.IsColouring c := by
  have key : ∀ x y : S.Term, (x.1 = y.1 ∨ x.1 = pm y.1) → S.term c x = S.term c y → x = y := by
    intro x y h e
    have h1 := (hE x y).2 h
    have h2 := hR (E x).1 (E x).2 (E y).2 (by
      rw [Prod.mk.eta, E.symm_apply_apply, h1, Prod.mk.eta, E.symm_apply_apply, e])
    exact E.injective (Prod.ext h1 h2)
  have hne : ∀ w (hw : S.even w = true), c (S.next.symm w) ≠ c w := by
    intro w hw e
    have := congrArg Prod.snd (key (⟨w, hw⟩, false) (⟨w, hw⟩, true) (Or.inl rfl) e)
    exact Bool.noConfusion this
  refine ⟨fun w ↦ ?_, fun w hw ↦ (hc w hw).2, fun w hw ↦ ?_⟩
  · cases hw : S.even w with
    | true => exact hne w hw
    | false => exact (hc w hw).1
  · have h1 : ∀ s s' : Bool, S.term c (⟨w, hw⟩, s) ≠ S.term c (pm ⟨w, hw⟩, s') := by
      intro s s' e
      have := key (pm ⟨w, hw⟩, s') (⟨w, hw⟩, s) (Or.inr rfl) e.symm
      exact S.partner_ne w (congrArg (fun x : S.Term ↦ x.1.1) this)
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb
    · exact h1 false false hb
    · exact h1 false true hb
    · exact h1 true false hb
    · exact h1 true true hb

/-- No gap joins a letter to itself. -/
theorem gapPair_group {h : ℕ} {E : S.Term ≃ Fin h × Fin 4}
    (hE : ∀ x y, (E x).1 = (E y).1 ↔ (x.1 = y.1 ∨ x.1 = pm y.1)) (hl : S.Loopless)
    {nm : Equiv.Perm (Mk S)} {g : Mk S → ℕ} (hg : ∀ w, IsGap S w (nm w) (g w))
    (y : Fin h × Fin 4) : (E.permCongr (gapPair nm) y).1 ≠ y.1 := by
  have h1 : ∀ w : Mk S, ¬ (nm w = w ∨ nm w = pm w) := by
    intro w e
    have h2 := hl w.1 (nm w).1 w.2 ⟨g w, (hg w).1, (hg w).2.1, (nm w).2, (hg w).2.2⟩
    rcases e with e | e
    · exact h2.1 (congrArg Subtype.val e)
    · exact h2.2 (congrArg Subtype.val e)
  obtain ⟨⟨w, s⟩, rfl⟩ := E.surjective y
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  cases s with
  | true => exact fun e ↦ h1 w ((hE _ _).1 e)
  | false =>
    intro e
    have := (hE _ _).1 e.symm
    simp only [gapPair_false] at this
    apply h1 (nm.symm w)
    rwa [Equiv.apply_symm_apply]

/-- Among the three multiplicities at a group, one of them odd, one is equal to one. -/
theorem exists_one {J : Equiv.Perm (Fin 4 × Fin 4)} (hJ : ∀ x, (J x).1 ≠ x.1) {a b : Fin 4}
    (h : gmult J a b % 2 = 1) : ∃ b', b' ≠ a ∧ gmult J a b' = 1 := by
  have h0 : gmult J a a = 0 := by
    have : IsEmpty {i : Fin 4 // (J (a, i)).1 = a} := ⟨fun i ↦ hJ _ i.2⟩
    exact Nat.card_of_isEmpty
  have hs : ∑ b, gmult J a b = 4 := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 4)))
      (t := Finset.univ) (f := fun i ↦ (J (a, i)).1) fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [gmult, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Fin.sum_univ_four] at hs
  by_contra hcon
  push Not at hcon
  have c0 := hcon 0
  have c1 := hcon 1
  have c2 := hcon 2
  have c3 := hcon 3
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, Fin.reduceEq, not_false_eq_true, forall_const, zero_ne_one,
      one_ne_zero] at h0 h hs c0 c1 c2 c3 <;>
    omega

theorem exists_perm : ∀ a b : Fin 4, b ≠ a → ∃ s : Equiv.Perm (Fin 4), s a = 0 ∧ s b = 2 := by
  decide

/-- The colouring when there are no marks. -/
theorem parity_zero (b : W → Bool) (hb : ∀ w, b (S.next w) ≠ b w) (h : S.numMarks = 0) :
    S.IsColouring fun w ↦ if b w = true then 1 else 0 := by
  have h0 : ∀ w, S.even w ≠ true := by
    intro w hw
    rw [MarkSystem.numMarks, Nat.card_eq_zero] at h
    rcases h with h | h
    · exact h.false ⟨w, hw⟩
    · exact h.not_finite inferInstance
  have hp : ∀ w, b (S.next.symm w) = !b w := by
    intro w
    have := hb (S.next.symm w)
    rw [Equiv.apply_symm_apply] at this
    revert this
    cases b w <;> cases b (S.next.symm w) <;> simp
  refine ⟨fun w ↦ ?_, fun w _ ↦ ?_, fun w hw ↦ absurd hw (h0 w)⟩
  · simp only [hp]
    cases b w <;> decide
  · simp only [hp]
    cases b w <;> cases b (S.partner w) <;> decide

theorem parityStatement (hT : TransferStatement) (hBin : BinaryStatement) (hR : Rain4Statement)
    (hB : Bin4Statement) : ParityStatement := by
  rintro W _ _ S ⟨b, hb⟩ (h | ⟨h, hm, hl⟩ | ⟨h, hm, hl, a, b', ha, hb', hne, hne', hodd⟩)
  · exact ⟨_, parity_zero b hb h⟩
  · obtain ⟨nm, g, hg⟩ := exists_gap S hm
    obtain ⟨E, hE⟩ := exists_label (S := S) (h := 2) h
    obtain ⟨c, hc, hcR⟩ := exists_valid hT hBin bin2_lt twoGroup.1 hm hg E
      (twoGroup.2 _ (fun y ↦ gapDiff nm g (E.symm y))
        (fun y ↦ by simp [Equiv.permCongr_apply, gapPair_gapPair]) (gapPair_group hE hl hg)
        fun y ↦ by rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, gapDiff_gapPair])
    refine ⟨c, isColouring_of hE hc fun k i j e ↦ ?_⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · have h1 := hcR.1 i
      have h2 := hcR.1 j
      exact h1.symm.trans (e.trans h2)
    · exact hcR.2 i j e
  · obtain ⟨nm, g, hg⟩ := exists_gap S hm
    obtain ⟨E₀, hE₀⟩ := exists_label (S := S) (h := 4) h
    have hab : (E₀ (⟨a, ha⟩, true)).1 ≠ (E₀ (⟨b', hb'⟩, true)).1 := by
      intro e
      rcases (hE₀ _ _).1 e.symm with e | e
      · exact hne (congrArg Subtype.val e)
      · exact hne' (congrArg Subtype.val e)
    rw [← card_gaps hg E₀ hE₀ ⟨a, ha⟩ ⟨b', hb'⟩ hab] at hodd
    obtain ⟨d, hd, hd1⟩ := exists_one (J := E₀.permCongr (gapPair nm))
      (gapPair_group hE₀ hl hg) hodd
    obtain ⟨s, hs0, hs2⟩ := exists_perm _ d hd
    -- the groups are renamed so that one gap joins the groups `0` and `2`
    let E : S.Term ≃ Fin 4 × Fin 4 := E₀.trans (s.prodCongr (Equiv.refl _))
    have hE : ∀ x y, (E x).1 = (E y).1 ↔ (x.1 = y.1 ∨ x.1 = pm y.1) := fun x y ↦
      s.injective.eq_iff.trans (hE₀ x y)
    have h1 : gmult (E.permCongr (gapPair nm)) 0 2 = 1 := by
      rw [← hd1]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
      have h2 : E.symm (0, i) = E₀.symm ((E₀ (⟨a, ha⟩, true)).1, i) := by
        rw [Equiv.symm_apply_eq]
        change _ = (s (E₀ (E₀.symm _)).1, (E₀ (E₀.symm _)).2)
        rw [Equiv.apply_symm_apply, hs0]
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, h2, ← hs2]
      exact s.injective.eq_iff
    obtain ⟨c, hc, hcR⟩ := exists_valid hT hBin (B := bin4) (fun t ht ↦ ht.1) (fourGroup hR hB).1 hm hg E
      ((fourGroup hR hB).2 _ (fun y ↦ gapDiff nm g (E.symm y))
        (fun y ↦ by simp [Equiv.permCongr_apply, gapPair_gapPair]) (gapPair_group hE hl hg)
        (fun y ↦ by rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, gapDiff_gapPair]) h1)
    exact ⟨c, isColouring_of hE hc hcR.2.1⟩

end Parity
end BergeFulkersonPermutation
end GraphPuzzles
