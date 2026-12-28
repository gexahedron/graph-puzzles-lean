module

public import GraphPuzzles.FrankNonStrong.RepairGirth
public import GraphPuzzles.FrankNonStrong.RepairValues

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The second repair: the signs

The part "Signs" of the proof of Lemma 5.16. The mark `m = r 0` is an interior vertex of a gap. The
gap rule gives alternating signs along `D_J ∪ T_m`; `Signs` collects their properties in terms of
the ranks for the mark `m`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The gap that contains `r 0`, where `r 0` is not an anchor: with the first anchor before `r 0` at
distance `s`, the anchors have the ranks `n - s`, `β - s` and `γ - s`. -/
theorem exists_gap (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (hP : ¬ HasPair G) {w : V} {C : Finset E} {r : ℕ → V} (hC : IsRim G w C)
    (hr : IsReading G C (Finset.univ.erase w) r) {n : ℕ} {ed : ℕ → E} {ou : V → E}
    (F : Frame G w C r n ed ou) (h0 : ¬ IsAnchor G w (r 0)) :
    ∃ s β γ, 0 < s ∧ s < β ∧ β < γ ∧ γ < n ∧ Odd β ∧ Even γ ∧
      IsGap G w C (Finset.univ.erase w) (fun i ↦ r (i + (n - s))) β (r (γ + (n - s))) := by
  have h3 := F.three
  have hcard : (Finset.univ.erase w).card = n := card_erase w F.card
  have hex : ∃ s, 0 < s ∧ s < n ∧ IsAnchor G w (r (n - s)) := by
    obtain ⟨a, ha⟩ : ∃ a, IsAnchor G w a := by
      have h := hG.cubic w
      have : 0 < G.degreeIn Finset.univ w := by
        rw [FiveFlowOddness.Frame.degreeIn_univ, h]; omega
      obtain ⟨e, -, he⟩ := (Iso.degreeIn_pos G).mp this
      obtain ⟨a, ha⟩ := atVertex_joins he
      exact ⟨a, e, ha⟩
    obtain ⟨i, hi, rfl⟩ := F.surj a (F.anchor_ne ha)
    have : i ≠ 0 := by rintro rfl; exact h0 ha
    exact ⟨n - i, by omega, by omega, by rwa [show n - (n - i) = i by omega]⟩
  classical
  let s := Nat.find hex
  obtain ⟨hs0, hsn, hsa⟩ : 0 < s ∧ s < n ∧ IsAnchor G w (r (n - s)) := Nat.find_spec hex
  have hmin : ∀ t, 0 < t → t < s → ¬ IsAnchor G w (r (n - t)) := fun t ht hts h ↦
    Nat.find_min hex hts ⟨ht, by omega, h⟩
  have hr' : IsReading G C (Finset.univ.erase w) fun i ↦ r (i + (n - s)) :=
    ((hR V E G C (Finset.univ.erase w) hG.simple (by rw [hC.conn]; simp)
      (fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv))).2.2 r hr).2.1 (n - s)
  obtain ⟨β, γ, ⟨hβ0, hβγ, hγn, hanch⟩, hβ, hγβ, hnγ, -⟩ :=
    hGaps V E G hG h5 hP w C _ hC hr' (by simpa using hsa)
  have hN : Fintype.card V - 1 = n := by rw [F.card]; rfl
  rw [hN] at hγn hanch hnγ
  have hβs : s < β := by
    have h1 : IsAnchor G w (r (β + (n - s))) := (hanch β (by omega)).mpr (by simp)
    by_contra hcon
    rcases Nat.lt_or_ge β s with h | h
    · refine hmin (s - β) (by omega) (by omega) ?_
      rwa [show n - (s - β) = β + (n - s) by omega]
    · rw [show β + (n - s) = 0 + n by omega, F.per] at h1
      exact h0 h1
  refine ⟨s, β, γ, hs0, hβs, hβγ, hγn, hβ, ?_, hr', hβ0, by rw [hcard]; omega,
    by simpa using hsa, (hanch β (by omega)).mpr (by simp), ?_,
    (hanch γ hγn).mpr (by simp), ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hβ
    obtain ⟨b, hb⟩ := hγβ
    exact ⟨a + b + 1, by omega⟩
  · intro i h1 h2 h
    have := (hanch i (by omega)).mp h
    omega
  · intro h
    have h1 := (F.inj _ _).mp h
    refine F.ne_add (0 + (n - s)) (d := γ) (by omega) hγn ?_
    rw [show 0 + (n - s) + γ = γ + (n - s) by omega]; exact h
  · intro h
    refine F.ne_add (β + (n - s)) (d := γ - β) (by omega) (by omega) ?_
    rw [show β + (n - s) + (γ - β) = γ + (n - s) by omega]; exact h

/-- The signs for the mark `r 0` in terms of ranks. -/
structure Signs (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) (n : ℕ)
    (σ : V → Bool) (i₁ i₂ : ℕ) (a₃ : V) : Prop where
  mark : σ (r 0) = true
  chord : ∀ x y, IsMate G w C x y → σ x ≠ σ y
  pair : ∀ i < n, Odd i → σ (r i) ≠ σ (r (i + 1))
  one : σ (r 1) = true
  lt₁ : i₁ < n
  odd₁ : Odd i₁
  anchor₁ : IsAnchor G w (r i₁)
  pos₁ : σ (r i₁) = true
  lt₂ : i₂ < n
  even₂ : Even i₂
  anchor₂ : IsAnchor G w (r i₂)
  pos₂ : σ (r i₂) = true
  anchor₃ : IsAnchor G w a₃
  neg₃ : σ a₃ = false

/-- Alternating signs along a path with an odd number of vertices whose edges are given by two
involutions. -/
theorem exists_signs {X : Finset V} {D T : V → V} {p : ℕ → V} {n : ℕ} (hn : Odd n)
    (hX : X.card = n) (hp : IsAltPath X D T p) (hDD : ∀ x ∈ X, D (D x) = x)
    (hTT : ∀ x ∈ X, T (T x) = x) :
    ∃ σ : V → Bool, (∀ i, i < n → (σ (p i) = true ↔ Even i)) ∧
      (∀ x ∈ X, x ≠ p (n - 1) → σ x ≠ σ (D x)) ∧ ∀ x ∈ X, x ≠ p 0 → σ x ≠ σ (T x) := by
  classical
  obtain ⟨himg, hD, hT⟩ := hp
  rw [hX] at himg hD hT
  have hinj : ∀ i < n, ∀ j < n, p i = p j → i = j := by
    have h1 : ((Finset.range n).image p).card = (Finset.range n).card := by
      rw [himg, hX, Finset.card_range]
    have h2 := Finset.card_image_iff.mp h1
    intro i hi j hj h
    exact h2 (by simpa using hi) (by simpa using hj) h
  have hsurj : ∀ x ∈ X, ∃ i < n, p i = x := by
    intro x hx
    rw [← himg] at hx
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hx
    exact ⟨i, Finset.mem_range.mp hi, h⟩
  have hmem : ∀ i < n, p i ∈ X := fun i hi ↦ by
    rw [← himg]; exact Finset.mem_image_of_mem p (Finset.mem_range.mpr hi)
  let σ : V → Bool := fun x ↦ decide (∃ i < n, Even i ∧ p i = x)
  have hσ : ∀ i, i < n → (σ (p i) = true ↔ Even i) := by
    intro i hi
    simp only [σ, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, he, h⟩
      rwa [hinj j hj i hi h] at he
    · exact fun h ↦ ⟨i, hi, h, rfl⟩
  have hne : ∀ k, k + 1 < n → σ (p k) ≠ σ (p (k + 1)) := by
    intro k hk heq
    have h1 := hσ k (by omega)
    rw [heq, hσ _ hk, Nat.even_add_one] at h1
    tauto
  obtain ⟨m, hm⟩ := hn
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro x hx hxl
    obtain ⟨i, hi, rfl⟩ := hsurj x hx
    have hi' : i ≠ n - 1 := fun h ↦ hxl (h ▸ rfl)
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [hD k (by omega)]
      exact hne _ (by omega)
    · rw [← hD k (by omega), hDD _ (hmem _ (by omega)), hD k (by omega)]
      exact (hne _ (by omega)).symm
  · intro x hx hxl
    obtain ⟨i, hi, rfl⟩ := hsurj x hx
    have hi' : i ≠ 0 := fun h ↦ hxl (h ▸ rfl)
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      have h1 := hT l (by omega)
      rw [show 2 * (l + 1) = 2 * l + 2 by omega, ← h1, hTT _ (hmem _ (by omega)), h1]
      exact (hne (2 * l + 1) (by omega)).symm
    · rw [hT k (by omega)]
      exact hne (2 * k + 1) (by omega)

theorem rank_partner {n no j : ℕ} (hn : n = 2 * no + 1) (hj : j < n) :
    rankPartner j < n ∧ rankPartner (rankPartner j) = j := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · exact ⟨hj, rfl⟩
  · rcases Nat.even_or_odd' j with ⟨k, hk | hk⟩
    · have h1 : rankPartner j = j - 1 := by unfold rankPartner; split_ifs <;> omega
      have h2 : rankPartner (j - 1) = j := by unfold rankPartner; split_ifs <;> omega
      exact ⟨by omega, by rw [h1, h2]⟩
    · have h1 : rankPartner j = j + 1 := by unfold rankPartner; split_ifs <;> omega
      have h2 : rankPartner (j + 1) = j := by
        have h3 : ¬ (j + 1) % 2 = 1 := by omega
        have h4 : ¬ j + 1 = 0 := by omega
        simp only [rankPartner, h3, h4, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨by omega, by rw [h1, h2]⟩

/-- The sign function of the proof of Lemma 5.16, with the anchors `a₁`, `a₂`, `a₃`. -/
theorem exists_sign_data (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (hP : ¬ HasPair G) {w : V} {C : Finset E} {r : ℕ → V}
    (hC : IsRim G w C) (hr : IsReading G C (Finset.univ.erase w) r) {n : ℕ} {ed : ℕ → E}
    {ou : V → E} (F : Frame G w C r n ed ou) (h0 : ¬ IsAnchor G w (r 0)) :
    ∃ σ i₁ i₂ a₃, Signs G w C r n σ i₁ i₂ a₃ := by
  classical
  have h3 := F.three
  obtain ⟨no, hno⟩ := F.odd
  have hcard : (Finset.univ.erase w).card = n := card_erase w F.card
  have hN : Fintype.card V - 1 = n := by rw [F.card]; rfl
  obtain ⟨s, β, γ, hs0, hsβ, hβγ, hγn, hβ, hγ, hgap⟩ :=
    exists_gap hR hGaps hG h5 hP hC hr F h0
  have hD : ∃ D : V → V, IsMateMap G w C D := by
    have : ∀ x, ∃ y, x ≠ w → (IsAnchor G w x → y = x) ∧
        (¬ IsAnchor G w x → IsMate G w C x y) := by
      intro x
      by_cases hx : x = w
      · exact ⟨x, fun h ↦ absurd hx h⟩
      · by_cases ha : IsAnchor G w x
        · exact ⟨x, fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd ha h⟩⟩
        · obtain ⟨y, hy⟩ := F.exists_mate hx ha
          exact ⟨y, fun _ ↦ ⟨fun h ↦ absurd h ha, fun _ ↦ hy⟩⟩
    choose D hD using this
    exact ⟨D, hD⟩
  obtain ⟨D, hD⟩ := hD
  have hT : ∃ T : V → V, ∀ j < n, T (r j) = r (rankPartner j) := by
    refine ⟨fun x ↦ if h : ∃ j < n, r j = x then r (rankPartner h.choose) else x, ?_⟩
    intro j hj
    have h : ∃ j' < n, r j' = r j := ⟨j, hj, rfl⟩
    simp only [h, ↓reduceDIte]
    rw [F.inj_lt h.choose_spec.1 hj h.choose_spec.2]
  obtain ⟨T, hT⟩ := hT
  have hshift : ∀ j, r (s + j + (n - s)) = r j := by
    intro j
    rw [show s + j + (n - s) = j + n by omega, F.per]
  obtain ⟨p, hp0, hp, hpl, -, hp1⟩ := hRule V E G hG h5 hP w C D _ β _ hC hD hgap s hsβ.le T
    (by intro j hj
        rw [hN] at hj
        simp only [hshift]
        exact hT j hj)
  have hp0' : p 0 = r 0 := by simpa using hp0.trans (hshift 0)
  have hpl' : p (n - 1) = r (γ + (n - s)) := by
    rw [← hpl]; congr 1; omega
  have hαβ : r (0 + (n - s)) ≠ r (β + (n - s)) := by
    intro h
    refine F.ne_add (0 + (n - s)) (d := β) (by omega) (by omega) ?_
    rw [show 0 + (n - s) + β = β + (n - s) by omega]; exact h.symm
  have hfix : ∀ x, x ≠ r (0 + (n - s)) → x ≠ r (β + (n - s)) →
      gapMap D (r (0 + (n - s))) (r (β + (n - s))) x = D x := by
    intro x h1 h2; simp only [gapMap, h1, h2, ↓reduceIte]
  have hDD : ∀ x ∈ Finset.univ.erase w, gapMap D (r (0 + (n - s))) (r (β + (n - s)))
      (gapMap D (r (0 + (n - s))) (r (β + (n - s))) x) = x := by
    intro x hx
    have hx := Finset.ne_of_mem_erase hx
    by_cases h1 : x = r (0 + (n - s))
    · simp [gapMap, h1]
    by_cases h2 : x = r (β + (n - s))
    · simp [gapMap, h2]
    rw [hfix x h1 h2]
    by_cases ha : IsAnchor G w x
    · rw [(hD x hx).1 ha, hfix x h1 h2, (hD x hx).1 ha]
    · have hm := (hD x hx).2 ha
      have hna := F.mate_not_anchor (mate_symm hm)
      rw [hfix _ (fun h ↦ hna (by rw [h]; exact hgap.first))
        (fun h ↦ hna (by rw [h]; exact hgap.last))]
      exact F.mate_unique ((hD _ hm.2.1).2 hna) (mate_symm hm)
  have hTT : ∀ x ∈ Finset.univ.erase w, T (T x) = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := F.surj x (Finset.ne_of_mem_erase hx)
    have h1 : rankPartner j < n ∧ rankPartner (rankPartner j) = j := by
      exact rank_partner hno hj
    rw [hT j hj, hT _ h1.1, h1.2]
  obtain ⟨σ, hσ, hσD, hσT⟩ := exists_signs F.odd hcard hp hDD hTT
  have hmem : ∀ i, r i ∈ Finset.univ.erase w := fun i ↦ by simp [F.ne i]
  have hγs : σ (r (γ + (n - s))) = true := by
    rw [← hpl', hσ _ (by omega)]
    exact ⟨no, by omega⟩
  have hαβs : σ (r (0 + (n - s))) ≠ σ (r (β + (n - s))) := by
    have h := hσD _ (hmem (0 + (n - s))) (by rw [hpl']; exact hgap.neFirst.symm)
    simpa [gapMap] using h
  have hrβ : r (β + (n - s)) = r (β - s) := by
    rw [show β + (n - s) = β - s + n by omega, F.per]
  have hrγ : r (γ + (n - s)) = r (γ - s) := by
    rw [show γ + (n - s) = γ - s + n by omega, F.per]
  have haα : IsAnchor G w (r (n - s)) := by simpa using hgap.first
  have haβ : IsAnchor G w (r (β - s)) := hrβ ▸ hgap.last
  have haγ : IsAnchor G w (r (γ - s)) := hrγ ▸ hgap.third
  rw [hrβ, Nat.zero_add] at hαβs
  rw [hrγ] at hγs
  have hmark : σ (r 0) = true := by
    rw [← hp0', hσ 0 (by omega)]; exact Even.zero
  have hchord : ∀ x y, IsMate G w C x y → σ x ≠ σ y := by
    intro x y hxy
    have hna := F.mate_not_anchor hxy
    have h1 := hσD x (by simp [hxy.1]) (by rintro rfl; exact hna (hpl' ▸ hgap.third))
    rwa [hfix x (fun h ↦ hna (h ▸ hgap.first)) (fun h ↦ hna (h ▸ hgap.last)),
      F.mate_unique ((hD x hxy.1).2 hna) hxy] at h1
  have hpair : ∀ i < n, Odd i → σ (r i) ≠ σ (r (i + 1)) := by
    intro i hi ho
    obtain ⟨k, hk⟩ := ho
    have h1 := hσT (r i) (hmem i) (by rw [hp0']; exact F.ne_lt hi (by omega) (by omega))
    rw [hT i hi] at h1
    have h2 : rankPartner i = i + 1 := by unfold rankPartner; split_ifs <;> omega
    rwa [h2] at h1
  have hone : σ (r 1) = true := by
    obtain ⟨i, hi, hpi⟩ := hp1 hsβ
    rw [hN] at hi
    simp only [hshift] at hpi
    rw [← hpi, hσ _ hi]
    exact even_two_mul i
  obtain ⟨b, hb⟩ := hβ
  obtain ⟨c, hc⟩ := hγ
  cases hα : σ (r (n - s)) with
  | true =>
    have hβs : σ (r (β - s)) = false := by
      rw [hα] at hαβs
      exact Bool.eq_false_iff.mpr hαβs.symm
    rcases Nat.even_or_odd' s with ⟨k, hk | hk⟩
    · exact ⟨σ, n - s, γ - s, _, hmark, hchord, hpair, hone, by omega, ⟨no - k, by omega⟩, haα, hα,
        by omega, ⟨c - k, by omega⟩, haγ, hγs, haβ, hβs⟩
    · exact ⟨σ, γ - s, n - s, _, hmark, hchord, hpair, hone, by omega, ⟨c - k - 1, by omega⟩, haγ,
        hγs, by omega, ⟨no - k, by omega⟩, haα, hα, haβ, hβs⟩
  | false =>
    have hβs : σ (r (β - s)) = true := by
      rw [hα] at hαβs
      simpa using hαβs.symm
    rcases Nat.even_or_odd' s with ⟨k, hk | hk⟩
    · exact ⟨σ, β - s, γ - s, _, hmark, hchord, hpair, hone, by omega, ⟨b - k, by omega⟩, haβ, hβs,
        by omega, ⟨c - k, by omega⟩, haγ, hγs, haα, hα⟩
    · exact ⟨σ, γ - s, β - s, _, hmark, hchord, hpair, hone, by omega, ⟨c - k - 1, by omega⟩, haγ,
        hγs, by omega, ⟨b - k, by omega⟩, haβ, hβs, haα, hα⟩

end Repair
end FrankNonStrong
end GraphPuzzles
