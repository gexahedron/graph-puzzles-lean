module

public import GraphPuzzles.FrankNonStrong.RepairHexOmit

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Cuts isolating a hexagon: the shore with six vertices

Lemma 5.18. A shore of six vertices of a cut of six edges has six inner edges; five of them are
edges of the rim, and the sixth is the chord joining its ends.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- Counting the edge ends in `X`. -/
theorem card_inside (h3 : ∀ v, G.degree v = 3) (X : Finset V) :
    3 * X.card = 2 * (Finset.univ.filter (Inside G X)).card + cutCard G X := by
  have h1 := Second.sum_degreeIn G Finset.univ X
  have h2 : ∑ x ∈ X, G.degreeIn Finset.univ x = 3 * X.card := by
    rw [Finset.sum_congr rfl fun x _ ↦ (FiveFlowOddness.Frame.degreeIn_univ x).trans (h3 x),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← h2, h1]
  unfold cutCard
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold Inside Crosses
  by_cases h6 : G.endAt e 0 ∈ X <;> by_cases h7 : G.endAt e 1 ∈ X <;> simp [h6, h7]

theorem cut_compl (G : LoopMultigraph V E) (X : Finset V) : cutCard G Xᶜ = cutCard G X := by
  unfold cutCard
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Crosses, Finset.mem_compl, not_not]
  tauto

/-- Six consecutive vertices of the rim with six inner edges: the ends are joined by a chord. -/
theorem exists_chord (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) (h6 : GirthAtLeast G 6)
    {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}
    (F : Frame G w C r n ed ou) {h : ℕ} (h0 : 0 < h) (hn : h + 5 < n) {X : Finset V}
    (hX : ∀ x, x ∈ X ↔ ∃ i, h ≤ i ∧ i ≤ h + 5 ∧ r i = x)
    (hin : 6 ≤ (Finset.univ.filter (Inside G X)).card) : IsMate G w C (r h) (r (h + 5)) := by
  classical
  obtain ⟨e, he, hne⟩ : ∃ e ∈ Finset.univ.filter (Inside G X),
      e ∉ (Finset.range 5).image fun k ↦ ed (h + k) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_le_card (fun e he ↦ hcon e he :
      Finset.univ.filter (Inside G X) ⊆ (Finset.range 5).image fun k ↦ ed (h + k))
    have h2 := Finset.card_image_le (s := Finset.range 5) (f := fun k ↦ ed (h + k))
    rw [Finset.card_range] at h2
    omega
  have hends : ∀ x, AtVertex G e x → ∃ i, h ≤ i ∧ i ≤ h + 5 ∧ r i = x := by
    have h1 := (Finset.mem_filter.mp he).2
    intro x hx
    rcases atVertex_iff.mp hx with h2 | h2
    · exact (hX x).mp (h2 ▸ h1.1)
    · exact (hX x).mp (h2 ▸ h1.2)
  by_cases hC : e ∈ C
  · exfalso
    obtain ⟨k, hk, rfl⟩ := F.edAll e hC
    obtain ⟨i, i1, i2, i3⟩ := hends _ (joins_left (F.edJoin k))
    obtain ⟨j, j1, j2, j3⟩ := hends _ (joins_right (F.edJoin k))
    have h1 := F.inj_lt (by omega) hk i3
    subst h1
    by_cases h4 : i + 1 < n
    · have h2 := F.inj_lt (by omega) h4 j3
      exact hne (Finset.mem_image.mpr ⟨i - h, Finset.mem_range.mpr (by omega), by
        congr 1; omega⟩)
    · rw [show i + 1 = 0 + n by omega, F.per] at j3
      have := F.inj_lt (by omega) (by omega) j3
      omega
  · obtain ⟨y, hy⟩ := atVertex_joins (⟨0, rfl⟩ : AtVertex G e (G.endAt e 0))
    obtain ⟨i, i1, i2, i3⟩ := hends _ (joins_left hy)
    obtain ⟨j, j1, j2, j3⟩ := hends _ (joins_right hy)
    rw [← i3, ← j3] at hy
    have hm : IsMate G w C (r i) (r j) := ⟨F.ne i, F.ne j, e, hC, hy⟩
    have key : ∀ i j, h ≤ i → j ≤ h + 5 → i ≤ j → IsMate G w C (r i) (r j) →
        i = h ∧ j = h + 5 := by
      intro i j h1 h2 h3 hm
      by_contra hcon
      refine F.no_mate hB hG h6 (i := i) (d := j - i) (by omega) (by omega) ?_
      rwa [show i + (j - i) = j by omega]
    rcases Nat.le_total i j with h1 | h1
    · obtain ⟨rfl, rfl⟩ := key i j i1 j2 h1 hm
      exact hm
    · obtain ⟨rfl, rfl⟩ := key j i j1 i2 h1 (mate_symm hm)
      exact mate_symm hm

/-- The last part of the proof of Lemma 5.18: if `v₀v₅` is a chord with `v_i = r (h + i)`, then `v₃`
is not an anchor. -/
theorem not_anchor_three (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hTr : TransitionStatement.{u, v})
    (hHex : HexOmitStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (h6 : GirthAtLeast G 6) (hP : ¬ HasPair G) {w : V}
    {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E} (hC : IsRim G w C)
    (hr : IsReading G C (Finset.univ.erase w) r) (F : Frame G w C r n ed ou) {h : ℕ}
    (hn : h + 5 < n) (hm : IsMate G w C (r h) (r (h + 5))) : ¬ IsAnchor G w (r (h + 3)) := by
  intro ha
  have hN : Fintype.card V - 1 = n := by rw [F.card]; rfl
  have hN2 : Fintype.card V - 2 = n - 1 := by rw [F.card]; rfl
  obtain ⟨no, hno⟩ := F.odd
  have hρ := shift_reading hR hG hC hr (h + 3)
  obtain ⟨m, ed₁, ou₁, F₁⟩ := exists_frame hB hR hG hC hρ
  have hmn : m = n := by have := F₁.card; rw [F.card] at this; omega
  subst hmn
  obtain ⟨β, γ, hA, -⟩ := hGaps V E G hG h5 hP w C _ hC hρ (by simpa using ha)
  obtain ⟨hT, ⟨r', hr', r0, -, -, hmark, -, i, j, hi, hj, hri, hrj, hAR⟩, -⟩ :=
    hTr V E G hG h5 hP w C _ β γ hC hρ hA
  obtain ⟨n', ed', ou', F'⟩ := exists_frame hB hR hG hT hr'
  have hnn : n' = m := by have := F'.card; rw [F.card] at this; omega
  subst hnn
  rw [hN] at hAR
  rw [hN2] at hri
  obtain ⟨q1, q2, q3, q4⟩ := hAR
  have hri' : r' i = r (h + 2) := by
    rw [hri, show n' - 1 + (h + 3) = h + 2 + n' by omega, F.per]
  have hrj' : r' j = r (h + 4) := by rw [hrj]; congr 1; omega
  have hgap : IsGap G (r (0 + (h + 3))) (transition G w C fun k ↦ r (k + (h + 3)))
      (Finset.univ.erase (r (0 + (h + 3)))) (fun k ↦ r' (k + i)) (j - i) (r' 0) := by
    refine ⟨shift_reading hR hG hT hr' i, by omega, by rw [card_erase _ F.card]; omega, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · exact (q4 _ (by omega)).mpr (by simp)
    · exact (q4 _ (by omega)).mpr (.inr (.inr (by omega)))
    · intro k k0 k1 hk
      have := (q4 _ (by omega)).mp hk
      omega
    · exact (q4 0 (by omega)).mpr (by simp)
    · exact F'.ne_lt (by omega) (by omega) (by omega)
    · exact F'.ne_lt (by omega) (by omega) (by omega)
  have he₁ : G.Joins (ed₁ (n' - 3)) (r (h + 1)) (r h) := by
    have h1 := F₁.edJoin (n' - 3)
    rw [show n' - 3 + (h + 3) = h + n' by omega, show n' - 3 + 1 + (h + 3) = h + 1 + n' by omega,
      F.per, F.per] at h1
    exact G.joins_comm.mp h1
  have heT : ed₁ (n' - 3) ∉ transition G w C fun k ↦ r (k + (h + 3)) := by
    rw [F₁.mem_transition (by omega)]
    exact Nat.not_odd_iff_even.mpr ⟨no - 1, by omega⟩
  have hji : r' (j - i + i) = r (h + 4) := by rw [show j - i + i = j by omega, hrj']
  have hne : ∀ a b, a ≤ 5 → b ≤ 5 → a ≠ b → r (h + a) ≠ r (h + b) := fun a b h1 h2 h3 ↦
    F.ne_lt (by omega) (by omega) (by omega)
  have hfin := ((hHex V E G hG h5 h6 hP _ _ _ (j - i) (r' 0) (r (h + 1)) (r h) (r (h + 5))
    (ed₁ (n' - 3)) (ou (r h)) hT hgap
    (by
      simp only [hji, Nat.zero_add, hri']
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact hne 3 2 (by omega) (by omega) (by omega)
      · exact hne 3 1 (by omega) (by omega) (by omega)
      · exact hne 3 0 (by omega) (by omega) (by omega)
      · exact hne 3 5 (by omega) (by omega) (by omega)
      · exact hne 3 4 (by omega) (by omega) (by omega)
      · exact hne 2 1 (by omega) (by omega) (by omega)
      · exact hne 2 0 (by omega) (by omega) (by omega)
      · exact hne 2 5 (by omega) (by omega) (by omega)
      · exact hne 2 4 (by omega) (by omega) (by omega)
      · exact hne 1 0 (by omega) (by omega) (by omega)
      · exact hne 1 5 (by omega) (by omega) (by omega)
      · exact hne 1 4 (by omega) (by omega) (by omega)
      · exact hne 0 5 (by omega) (by omega) (by omega)
      · exact hne 0 4 (by omega) (by omega) (by omega)
      · exact hne 5 4 (by omega) (by omega) (by omega))
    (by simp only [Nat.zero_add, hri']; exact nbr_symm (F.nbr_succ (h + 1))) he₁
    (F.mate_joins hm) (by simp only [hji]; exact nbr_symm (F.nbr_succ (h + 4)))).2 heT).2
  simp only [show j - i + 1 + i = j + 1 by omega] at hfin
  have h1 : G.Joins (ed₁ 1) (r' j) (r' (j + 1)) := by
    rw [← hfin, hrj']
    have := F₁.edJoin 1
    rwa [show 1 + (h + 3) = h + 4 by omega, show 1 + 1 + (h + 3) = h + 5 by omega] at this
  have h2 : ed₁ 1 = ed' j := joins_unique F.simple h1 (F'.edJoin j)
  have h3 : ed₁ 1 ∈ markMatching G C (Finset.univ.erase w) fun k ↦ r (k + (h + 3)) :=
    (mem_mark F₁ (by omega)).mpr odd_one
  have h4 : ed₁ 1 ∈ markMatching G (transition G w C fun k ↦ r (k + (h + 3)))
      (Finset.univ.erase (r (0 + (h + 3)))) r' := hmark ▸ h3
  rw [h2, mem_mark F' q3] at h4
  exact Nat.not_odd_iff_even.mpr hj h4

/-- **Lemma 5.18** (`nh:hexshore`). -/
theorem hexShore (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hTr : TransitionStatement.{u, v})
    (hHex : HexOmitStatement.{u, v}) : HexShoreStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 h6 hP w C r p' q' hS i₁ S hRS h6S hcard
  obtain ⟨n, ed, ou, F⟩ := exists_frame hB hR hG hS.rim hS.reading
  have hN : Fintype.card V - 1 = n := by rw [F.card]; rfl
  obtain ⟨no, hno⟩ := F.odd
  have h3 := F.three
  obtain ⟨hw, h, h', h2, he, hhh, ho', hhn, hout, hne1, hne2⟩ := hRS.six h6S
  rw [hN] at hhn hout
  have hX : ∀ x, x ∈ Sᶜ ↔ ∃ i, h ≤ i ∧ i ≤ h' ∧ r i = x := by
    intro x
    rw [Finset.mem_compl]
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := F.surj x (by rintro rfl; exact hx hw)
      exact ⟨i, ((hout i hi).mp hx).1, ((hout i hi).mp hx).2, rfl⟩
    · rintro ⟨i, i1, i2, rfl⟩
      exact (hout i (by omega)).mpr ⟨i1, i2⟩
  have hSc : Sᶜ.card = h' + 1 - h := by
    have h1 : Sᶜ = (Finset.Icc h h').image r := by
      ext x
      rw [hX, Finset.mem_image]
      simp only [Finset.mem_Icc, and_assoc]
    rw [h1, Finset.card_image_of_injOn, Nat.card_Icc]
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    exact F.inj_lt (by omega) (by omega) hij
  have hsum : S.card + Sᶜ.card = n + 1 := by rw [Finset.card_add_card_compl, F.card]
  have hSc6 : Sᶜ.card = 6 := by
    refine hcard.resolve_left fun hS6 ↦ ?_
    obtain ⟨l, hl, hp⟩ := rank_mate F hS.oddP hS.mateP
    have hm := hS.mateP
    have hpS := hRS.memP
    rw [hp] at hm hpS
    have h1 := mt (hout (1 + (2 * l + 1)) (by omega)).mpr (not_not.mpr hpS)
    rcases Nat.lt_or_ge (1 + (2 * l + 1)) h with h4 | h4
    · exact F.no_mate hB hG h6 (by omega) (by omega) hm
    · refine F.no_mate hB hG h6 (i := 1 + (2 * l + 1)) (d := 1 + n - (1 + (2 * l + 1)))
        (by omega) (by omega) ?_
      rw [show 1 + (2 * l + 1) + (1 + n - (1 + (2 * l + 1))) = 1 + n by omega, F.per]
      exact mate_symm hm
  have hh5 : h' = h + 5 := by omega
  subst hh5
  have hchord : IsMate G w C (r h) (r (h + 5)) := by
    refine exists_chord hB hG h6 F (by omega) hhn hX ?_
    have := card_inside hG.cubic Sᶜ
    rw [cut_compl, h6S, hSc6] at this
    omega
  refine ⟨hSc6, h, by rw [hN]; exact hhn, ?_, hchord, ?_⟩
  · ext x
    rw [hX, Finset.mem_image]
    constructor
    · rintro ⟨i, i1, i2, rfl⟩
      exact ⟨i - h, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
    · rintro ⟨k, hk, rfl⟩
      have := Finset.mem_range.mp hk
      exact ⟨h + k, by omega, by omega, rfl⟩
  · obtain ⟨j, hj, hjo, hjq⟩ := hRS.rankQ
    rw [hN] at hj
    have hi := hRS.lt
    rw [hN] at hi
    have ha := (hout i₁ hi).mp hRS.notMemA
    have hb := (hout j hj).mp (hjq ▸ hRS.notMemQ)
    have ha5 : i₁ ≠ h + 5 := fun h1 ↦ hne1 (h1 ▸ rfl)
    have hb5 : j ≠ h + 5 := fun h1 ↦ hne2 (h1 ▸ hjq)
    have hij : i₁ ≠ j := by
      rintro rfl
      exact F.mate_not_anchor (mate_symm hS.mateQ) (hjq ▸ hRS.anchor)
    have hi3 : i₁ ≠ h + 3 := by
      rintro rfl
      exact not_anchor_three hB hR hGaps hTr hHex hG h5 h6 hP hS.rim hS.reading F hhn hchord
        hRS.anchor
    obtain ⟨a, ha'⟩ := hRS.odd
    obtain ⟨b, hb'⟩ := hjo
    obtain ⟨c, hc'⟩ := he
    have e1 : i₁ = h + 1 := by omega
    have e2 : j = h + 3 := by omega
    exact ⟨by rw [e1], by rw [← hjq, e2]⟩

end Repair
end FrankNonStrong
end GraphPuzzles
