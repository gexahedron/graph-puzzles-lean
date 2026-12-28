module

public import GraphPuzzles.FrankNonStrong.RepairPos
public import GraphPuzzles.FrankNonStrong.RepairTypes
public import GraphPuzzles.FrankNonStrong.StatementsCuts

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The shore `A` is bipartite

Lemma 5.23: the transfer between the shore `A` and its positions `1, …, 2k + 1` on the rim. The
colour of a position is the type of its vertex.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-- **Lemma 5.23** (`nh:Abip`). -/
theorem aBip (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hPorts : PortsStatement.{u, v}) (hInt : IntervalStatement.{u, v})
    (hInd : IndepStatement.{u, v}) (hCh : ChoiceStatement.{u, v}) : ABipStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hX A B hAB
  have hG := hX.snark
  obtain ⟨w, hwB, C, r, hC, hr, ⟨-, hanch⟩, -, hblock, hiv⟩ := hCh V E G hX A B hAB
  obtain ⟨n, ed, ou, F⟩ := exists_frame hB hR hG hC hr
  have hBA : ∀ x ∈ B, x ∉ A := fun x hx hx' ↦ Finset.disjoint_left.mp hAB.disj hx' hx
  have hwA := hBA w hwB
  have hna : ∀ a, IsAnchor G w a → a ∉ A := fun a ha ↦ hBA a (hanch a ha)
  obtain ⟨⟨k, hk⟩, -⟩ := hPorts V E G hG hX.five A hAB.shoreA
  obtain ⟨l, s, h, hnd, hl, hs, hh, hpe, ⟨μ, hμ, htest, heven, hμl, hμ1, hμ2⟩, -, t, ht, hto, -⟩ :=
    hInt V E G hG hX.five hX.noPair A w C r k hAB.shoreA hk ⟨hC, hr, hwA, hblock, hna⟩
  have hbl : ∀ x, x ∈ A ↔ ∃ i, 1 ≤ i ∧ i ≤ 2 * k + 1 ∧ r i = x := by
    intro x
    have := hblock
    unfold IsBlock at this
    rw [hk] at this
    rw [← this, Finset.mem_image]
    simp only [Finset.mem_Icc, and_assoc]
  have hinj : ∀ i, 1 ≤ i → i ≤ 2 * k + 1 → ∀ j, 1 ≤ j → j ≤ 2 * k + 1 → r i = r j → i = j := by
    have h1 : ((Finset.Icc 1 A.card).image r).card = (Finset.Icc 1 A.card).card := by
      have := hblock
      unfold IsBlock at this
      rw [this, Nat.card_Icc]; omega
    have h2 := Finset.card_image_iff.mp h1
    intro i i1 i2 j j1 j2 hij
    exact h2 (by simp only [Finset.coe_Icc, Set.mem_Icc]; omega)
      (by simp only [Finset.coe_Icc, Set.mem_Icc]; omega) hij
  have hmem : ∀ i, 1 ≤ i → i ≤ 2 * k + 1 → r i ∈ A := fun i h1 h2 ↦ (hbl _).mpr ⟨i, h1, h2, rfl⟩
  have hkn : 2 * k + 1 < n := by
    obtain ⟨a, ha⟩ : ∃ a, IsAnchor G w a := by
      have : 0 < G.degreeIn Finset.univ w := by
        rw [FiveFlowOddness.Frame.degreeIn_univ, hG.cubic]; omega
      obtain ⟨e, -, he⟩ := (Iso.degreeIn_pos G).mp this
      obtain ⟨a, ha⟩ := atVertex_joins he
      exact ⟨a, e, ha⟩
    have h1 : A ⊆ (Finset.univ.erase w).erase a := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h ↦ hna a ha (h ▸ hx), fun h ↦ hwA (h ▸ hx), Finset.mem_univ x⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (by simp [F.anchor_ne ha]), card_erase w F.card, hk] at h2
    have := F.three
    omega
  -- ports are not consecutive
  have hport : ∀ x, (x = 1 ∨ x = l ∨ x = s ∨ x = h ∨ x = 2 * k + 1) → r x ∈ portEnds G A := by
    rintro x (rfl | rfl | rfl | rfl | rfl) <;> rw [hpe] <;> simp
  have hapart : ∀ x y, (x = 1 ∨ x = l ∨ x = s ∨ x = h ∨ x = 2 * k + 1) →
      (y = 1 ∨ y = l ∨ y = s ∨ y = h ∨ y = 2 * k + 1) → y ≠ x + 1 := by
    rintro x y h1 h2 rfl
    exact (hInd V E G hX A B hAB).1 _ (hport x h1) _ (hport _ h2) (F.nbr_succ x)
  rw [Finset.mem_Icc] at hl hs hh
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1⟩ := hnd
  have q1 := hapart 1 l (by simp) (by simp)
  have q2 := hapart 1 s (by simp) (by simp)
  have q3 := hapart 1 h (by simp) (by simp)
  have q4 := hapart l (2 * k + 1) (by simp) (by simp)
  have q5 := hapart s (2 * k + 1) (by simp) (by simp)
  have q6 := hapart h (2 * k + 1) (by simp) (by simp)
  have q7 := hapart l s (by simp) (by simp)
  have q8 := hapart s l (by simp) (by simp)
  have q9 := hapart l h (by simp) (by simp)
  have q10 := hapart h l (by simp) (by simp)
  have q11 := hapart s h (by simp) (by simp)
  have q12 := hapart h s (by simp) (by simp)
  let τ : ℕ → Bool := fun x ↦ decide (OddType G w C r x)
  have hτ : ∀ x y, (OddType G w C r x ↔ ¬ OddType G w C r y) → τ x ≠ τ y := by
    intro x y h1 h2
    have h3 : τ x = true ↔ OddType G w C r x := decide_eq_true_iff
    have h4 : τ y = true ↔ OddType G w C r y := decide_eq_true_iff
    rw [h2, h4] at h3
    tauto
  have hty : ∀ x, 1 ≤ x → x ≤ 2 * k + 1 → OddType G w C r x ∨ EvenType G w C r x := fun x h1 h2 ↦
    F.odd_or_even fun ha ↦ hna _ ha (hmem x h1 h2)
  have hμmem : ∀ x, 1 ≤ x → x ≤ 2 * k + 1 → r (μ x) ∈ A := by
    intro x h1 h2
    have := Finset.mem_Icc.mp (hμ.1 x (Finset.mem_Icc.mpr ⟨h1, h2⟩)).1
    exact hmem _ this.1 this.2
  have hchord : ∀ x, 1 ≤ x → x ≤ 2 * k + 1 → x ≠ l → x ≠ s → x ≠ h → τ x ≠ τ (μ x) := by
    intro x h1 h2 h3 h4 h5
    have hm := hμ2 x (Finset.mem_Icc.mpr ⟨h1, h2⟩) h3 h4 h5
    refine hτ _ _ ⟨fun h h' ↦ F.not_both h' (F.even_mate h hm), fun h' ↦ ?_⟩
    have h6 := Finset.mem_Icc.mp (hμ.1 x (Finset.mem_Icc.mpr ⟨h1, h2⟩)).1
    exact F.odd_mate ((hty _ h6.1 h6.2).resolve_left h') (mate_symm hm)
  have hcons : ∀ x, 1 ≤ x → x + 1 ≤ 2 * k + 1 → x ≠ l → x ≠ s → x ≠ h → x + 1 ≠ l → x + 1 ≠ s →
      x + 1 ≠ h → τ x ≠ τ (x + 1) := by
    intro x h1 h2 h3 h4 h5 h6 h7 h8
    have hm := hμ2 x (Finset.mem_Icc.mpr ⟨h1, by omega⟩) h3 h4 h5
    have hm' := hμ2 (x + 1) (Finset.mem_Icc.mpr ⟨by omega, h2⟩) h6 h7 h8
    have key : ¬ ((OddType G w C r x ∧ OddType G w C r (x + 1)) ∨
        (EvenType G w C r x ∧ EvenType G w C r (x + 1))) := by
      intro h9
      rcases hiv x (hmem x h1 (by omega)) (hmem _ (by omega) h2) h9 _ _ hm hm' with h | h
      · exact h (hμmem x h1 (by omega))
      · exact h (hμmem (x + 1) (by omega) h2)
    refine hτ _ _ ⟨fun h h' ↦ key (.inl ⟨h, h'⟩), fun h' ↦ ?_⟩
    by_contra h
    exact key (.inr ⟨(hty x h1 (by omega)).resolve_left h,
      (hty _ (by omega) h2).resolve_left h'⟩)
  have hμs : μ s = l := by
    rw [← hμl]
    exact (hμ.1 l (Finset.mem_Icc.mpr hl)).2
  have hμh : μ h = h := (hμ.2 h (Finset.mem_Icc.mpr hh)).mpr rfl
  obtain ⟨χ, hχ1, hχ2⟩ : ∃ χ : ℕ → Bool, (∀ x, 1 ≤ x → x + 1 ≤ 2 * k + 1 → χ x ≠ χ (x + 1)) ∧
      ∀ x, x ≠ l → x ≠ s → x ≠ h → χ x = τ x := by
    rcases ht with rfl | rfl
    · exact Pos.extend (μ := μ) (h := h) (l := t) (s := s)
        ⟨hμ, htest, heven, hto, hμl, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, hchord, hcons⟩
    · obtain ⟨χ, h1, h2⟩ := Pos.extend (μ := μ) (h := h) (l := t) (s := l) (τ := τ) (k := k)
        ⟨hμ, htest, heven, hto, hμs, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, fun x h1 h2 h3 h4 h5 ↦ hchord x h1 h2 h4 h3 h5,
          fun x h1 h2 h3 h4 h5 h6 h7 h8 ↦ hcons x h1 h2 h4 h3 h5 h7 h6 h8⟩
      exact ⟨χ, h1, fun x h3 h4 h5 ↦ h2 x h4 h3 h5⟩
  let ψ : V → Bool := fun v ↦ decide (∃ i, 1 ≤ i ∧ i ≤ 2 * k + 1 ∧ r i = v ∧ χ i = true)
  have hψ : ∀ i, 1 ≤ i → i ≤ 2 * k + 1 → ψ (r i) = χ i := by
    intro i h1 h2
    rw [Bool.eq_iff_iff]
    simp only [ψ, decide_eq_true_eq]
    constructor
    · rintro ⟨j, j1, j2, j3, j4⟩
      rwa [hinj j j1 j2 i h1 h2 j3] at j4
    · exact fun h ↦ ⟨i, h1, h2, rfl, h⟩
  refine ⟨ψ, fun e he ↦ ?_⟩
  have hkey : ∃ x y, 1 ≤ x ∧ x ≤ 2 * k + 1 ∧ 1 ≤ y ∧ y ≤ 2 * k + 1 ∧ G.Joins e (r x) (r y) ∧
      χ x ≠ χ y := by
    obtain ⟨x, x1, x2, hx⟩ := (hbl _).mp he.1
    obtain ⟨y, y1, y2, hy⟩ := (hbl _).mp he.2
    have hj : G.Joins e (r x) (r y) := .inl ⟨hx.symm, hy.symm⟩
    by_cases hc : e ∈ C
    · have hstep : ∀ x y, 1 ≤ x → x ≤ 2 * k + 1 → 1 ≤ y → y ≤ 2 * k + 1 → r y = r (x + 1) →
          χ x ≠ χ y := by
        intro x y x1 x2 y1 y2 hxy
        by_cases h1 : x + 1 ≤ 2 * k + 1
        · rw [hinj y y1 y2 (x + 1) (by omega) h1 hxy]
          exact hχ1 x x1 h1
        · exfalso
          have h2 : x = 2 * k + 1 := by omega
          subst h2
          refine F.ne_add y (d := 2 * k + 2 - y) (by omega) (by omega) ?_
          rw [show y + (2 * k + 2 - y) = 2 * k + 1 + 1 by omega]
          exact hxy.symm
      refine ⟨x, y, x1, x2, y1, y2, hj, ?_⟩
      rcases F.rim_nbr hc hj with h1 | h1
      · exact hstep x y x1 x2 y1 y2 h1
      · refine (hstep y x y1 y2 x1 x2 ?_).symm
        have := F.three
        rw [F.add_congr h1 1, show x + (n - 1) + 1 = x + n by omega, F.per]
    · have hm : IsMate G w C (r x) (r y) := ⟨F.ne x, F.ne y, e, hc, hj⟩
      have h1 := hμ1 x (Finset.mem_Icc.mpr ⟨x1, x2⟩) y (Finset.mem_Icc.mpr ⟨y1, y2⟩) hm
      have hind := (hInd V E G hX A B hAB).1
      have x3 : x ≠ l := by
        rintro rfl
        rw [hμl] at h1
        subst h1
        exact hind _ (hport x (by simp)) _ (hport s (by simp)) (mate_nbr hm)
      have x4 : x ≠ s := by
        rintro rfl
        rw [hμs] at h1
        subst h1
        exact hind _ (hport x (by simp)) _ (hport l (by simp)) (mate_nbr hm)
      have x5 : x ≠ h := by
        rintro rfl
        rw [hμh] at h1
        subst h1
        exact nbr_ne F.simple (mate_nbr hm) rfl
      have y3 : y ≠ l := by
        rintro rfl
        apply x4
        rw [← (hμ.1 x (Finset.mem_Icc.mpr ⟨x1, x2⟩)).2, h1, hμl]
      have y4 : y ≠ s := by
        rintro rfl
        apply x3
        rw [← (hμ.1 x (Finset.mem_Icc.mpr ⟨x1, x2⟩)).2, h1, hμs]
      have y5 : y ≠ h := by
        rintro rfl
        apply x5
        rw [← (hμ.1 x (Finset.mem_Icc.mpr ⟨x1, x2⟩)).2, h1, hμh]
      refine ⟨x, y, x1, x2, y1, y2, hj, ?_⟩
      rw [hχ2 x x3 x4 x5, hχ2 y y3 y4 y5, ← h1]
      exact hchord x x1 x2 x3 x4 x5
  obtain ⟨x, y, x1, x2, y1, y2, hj, h1⟩ := hkey
  rw [← hψ x x1 x2, ← hψ y y1 y2] at h1
  rcases hj with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;> rw [h2, h4]
  · exact h1
  · exact h1.symm

end Repair
end FrankNonStrong
end GraphPuzzles
