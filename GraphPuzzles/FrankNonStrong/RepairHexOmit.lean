module

public import GraphPuzzles.FrankNonStrong.RepairSetup

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Cuts isolating a hexagon: a hexagon through the omitted vertex

Lemma 5.17. The first part of the proof, `nh:firstpart` in the paper, is `hexFirst`; it is applied a
second time to a transition with the reversed reading.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- Another mark. -/
theorem shift_reading (hR : ReadingStatement.{u, v}) (hG : IsSnark G) {w : V} {C : Finset E}
    {r : ℕ → V} (hC : IsRim G w C) (hr : IsReading G C (Finset.univ.erase w) r) (s : ℕ) :
    IsReading G C (Finset.univ.erase w) fun i ↦ r (i + s) :=
  ((hR V E G C (Finset.univ.erase w) hG.simple (by rw [hC.conn]; simp)
    (fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv))).2.2 r hr).2.1 s

/-- The other direction. -/
theorem rev_reading (hR : ReadingStatement.{u, v}) (hG : IsSnark G) {w : V} {C : Finset E}
    {r : ℕ → V} (hC : IsRim G w C) (hr : IsReading G C (Finset.univ.erase w) r) {n : ℕ}
    (hn : Fintype.card V = n + 1) :
    IsReading G C (Finset.univ.erase w) fun i ↦ r (n - i % n) := by
  have h := ((hR V E G C (Finset.univ.erase w) hG.simple (by rw [hC.conn]; simp)
    (fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv))).2.2 r hr).2.2.1
  rwa [card_erase w hn] at h

namespace Frame

variable {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}

theorem add_congr (F : Frame G w C r n ed ou) {i k : ℕ} (h : r i = r k) (d : ℕ) :
    r (i + d) = r (k + d) :=
  (F.inj _ _).mpr (Nat.ModEq.add_right d ((F.inj i k).mp h))

theorem rim_nbr (F : Frame G w C r n ed ou) {e : E} {i : ℕ} {y : V} (he : e ∈ C)
    (hj : G.Joins e (r i) y) : y = r (i + 1) ∨ y = r (i + (n - 1)) := by
  have h3 := F.three
  obtain ⟨k, -, rfl⟩ := F.edAll e he
  rcases joins_ends (F.edJoin k) (joins_left hj) with h | h
  · left
    rw [h] at hj
    rw [joins_other hj (F.edJoin k), F.add_congr h 1]
  · right
    rw [h] at hj
    rw [joins_other hj (G.joins_comm.mp (F.edJoin k)), F.add_congr h (n - 1),
      show k + 1 + (n - 1) = k + n by omega, F.per]

/-- The neighbours of an anchor other than `w` are its neighbours on the rim. -/
theorem anchor_nbr (F : Frame G w C r n ed ou) {i : ℕ} {y : V} (ha : IsAnchor G w (r i))
    (hy : IsNbr G (r i) y) (hyw : y ≠ w) : y = r (i + 1) ∨ y = r (i + (n - 1)) := by
  obtain ⟨e, he⟩ := hy
  by_cases hc : e ∈ C
  · exact F.rim_nbr hc he
  · exfalso
    have h1 := F.spoke ha (F.ne i)
    rw [← F.ouAll e hc _ (F.ne i) (joins_left he)] at h1
    exact hyw (joins_other he (G.joins_comm.mp h1))

theorem mem_transition (F : Frame G w C r n ed ou) {i : ℕ} (hi : i < n) :
    ed i ∈ transition G w C r ↔ Odd i := by
  classical
  unfold transition
  rw [Finset.mem_union, Finset.mem_union, mem_mark F hi]
  constructor
  · rintro ((h | h) | h)
    · exact absurd (F.edMem i) (Finset.mem_filter.mp h).2.1
    · exact h
    · exact absurd (Finset.mem_filter.mp h).2.1 (F.ed_not_w i)
  · exact fun h ↦ .inl (.inr h)

end Frame

/-- The ranks of the anchors for a reading that begins at a gap. -/
theorem gap_ranks (hGaps : RimGapsStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (h6 : GirthAtLeast G 6) (hP : ¬ HasPair G) {w : V} {C : Finset E} {r : ℕ → V} {b : ℕ} {γ : V}
    (hC : IsRim G w C) (hg : IsGap G w C (Finset.univ.erase w) r b γ) {n : ℕ} {ed : ℕ → E}
    {ou : V → E} (F : Frame G w C r n ed ou) :
    ∃ g, AnchorRanks G w n r b g ∧ Odd b ∧ Odd (g - b) ∧ Odd (n - g) ∧ 5 ≤ b ∧ 5 ≤ g - b ∧
      5 ≤ n - g ∧ γ = r g := by
  have hN : Fintype.card V - 1 = n := by rw [F.card]; rfl
  obtain ⟨β, g, hA, o1, o2, o3, -, -, -, h⟩ := hGaps V E G hG h5 hP w C r hC hg.reading hg.first
  rw [hN] at hA o3 h
  obtain ⟨h1, h2, h3⟩ := h h6
  obtain ⟨p1, p2, p3, p4⟩ := hA
  have hbn : b < n := by have := hg.lt; rwa [card_erase w F.card] at this
  have hb : b = β := by
    rcases (p4 b hbn).mp hg.last with h | h | h
    · have := hg.pos; omega
    · exact h
    · exact absurd ((p4 β (by omega)).mpr (by simp)) (hg.inner β p1 (by omega))
  subst hb
  refine ⟨g, ⟨p1, p2, p3, p4⟩, o1, o2, o3, h1, h2, h3, ?_⟩
  obtain ⟨k, hk, rfl⟩ := F.surj γ (F.anchor_ne hg.third)
  rcases (p4 k hk).mp hg.third with h | h | h
  · exact absurd (h ▸ rfl) hg.neFirst
  · exact absurd (h ▸ rfl) hg.neLast
  · rw [h]

/-- **`nh:firstpart`** in the proof of Lemma 5.17, with the two positions left for `v₂, v₃`. -/
theorem hexFirst (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hEnd : EndTypesStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (h6 : GirthAtLeast G 6) (hP : ¬ HasPair G) {w : V}
    {C : Finset E} {r : ℕ → V} {b : ℕ} {γ v₁ v₂ v₃ : V} {e₁₂ e₂₃ : E} (hC : IsRim G w C)
    (hg : IsGap G w C (Finset.univ.erase w) r b γ) (hnd : [w, r 0, v₁, v₂, v₃, r b].Nodup)
    (h01 : IsNbr G (r 0) v₁) (h12 : G.Joins e₁₂ v₁ v₂) (h23 : G.Joins e₂₃ v₂ v₃)
    (h3b : IsNbr G v₃ (r b)) (he : e₁₂ ∉ C) :
    v₁ = r 1 ∧ ((v₃ = r (b + 1) ∧ v₂ = r (b + 2)) ∨ (v₃ = r (b - 1) ∧ v₂ = r (b - 2))) := by
  obtain ⟨n, ed, ou, F⟩ := exists_frame hB hR hG hC hg.reading
  obtain ⟨g, ⟨p1, p2, p3, p4⟩, o1, o2, o3, g1, g2, g3, -⟩ := gap_ranks hGaps hG h5 h6 hP hC hg F
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨-, w1, w2, w3, -⟩, ⟨-, a2, a3, -⟩, ⟨-, v13, v1b⟩, ⟨-, v2b⟩, -⟩ := hnd
  have he23 : e₂₃ ∈ C := by
    by_contra h
    have h1 := F.ouAll _ he v₂ (Ne.symm w2) (joins_right h12)
    have h2 := F.ouAll _ h v₂ (Ne.symm w2) (joins_left h23)
    rw [h1, ← h2] at h12
    exact v13 (joins_other (G.joins_comm.mp h12) h23)
  have hpos : (v₃ = r (b + 1) ∧ v₂ = r (b + 2)) ∨ (v₃ = r (b - 1) ∧ v₂ = r (b - 2)) := by
    rcases F.anchor_nbr hg.last (nbr_symm h3b) (Ne.symm w3) with h | h
    · left
      refine ⟨h, ?_⟩
      rw [h] at h23
      rcases F.rim_nbr he23 (G.joins_comm.mp h23) with h | h
      · exact h
      · rw [show b + 1 + (n - 1) = b + n by omega, F.per] at h
        exact absurd h v2b
    · right
      rw [show b + (n - 1) = b - 1 + n by omega, F.per] at h
      refine ⟨h, ?_⟩
      rw [h] at h23
      rcases F.rim_nbr he23 (G.joins_comm.mp h23) with h | h
      · rw [show b - 1 + 1 = b by omega] at h
        exact absurd h v2b
      · rwa [show b - 1 + (n - 1) = b - 2 + n by omega, F.per] at h
  refine ⟨?_, hpos⟩
  rcases F.anchor_nbr hg.first h01 (Ne.symm w1) with h | h
  · simpa using h
  · exfalso
    obtain ⟨-, l, hl, hm⟩ := hEnd V E G hG h5 hP w C r hC hg.reading hg.first
    rw [F.card] at hl hm
    have h1 : IsMate G w C v₁ v₂ := ⟨Ne.symm w1, Ne.symm w2, e₁₂, he, h12⟩
    rw [h, Nat.zero_add] at h1
    have h2 := F.mate_unique h1 hm
    rw [show n + 1 - 2 + (2 * l + 1) = 2 * l + n by omega, F.per] at h2
    obtain ⟨bo, hbo⟩ := o1
    rcases hpos with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rw [h3] at h2
    · have := F.inj_lt (by omega) (by omega) h2; omega
    · have := F.inj_lt (by omega) (by omega) h2; omega

/-- **Lemma 5.17** (`nh:hexomit`). -/
theorem hexOmit (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hTr : TransitionStatement.{u, v})
    (hEnd : EndTypesStatement.{u, v}) : HexOmitStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 h6 hP w C r b γ v₁ v₂ v₃ e₁₂ e₂₃ hC hg hnd h01 h12 h23 h3b
  obtain ⟨n, ed, ou, F⟩ := exists_frame hB hR hG hC hg.reading
  obtain ⟨g, hA, o1, o2, o3, g1, g2, g3, -⟩ := gap_ranks hGaps hG h5 h6 hP hC hg F
  have hA' := hA
  obtain ⟨p1, p2, p3, p4⟩ := hA'
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨w0, w1, w2, w3, w4⟩, ⟨a1, a2, a3, a4⟩, ⟨v12, v13, v1b⟩, ⟨v23, v2b⟩, v3b⟩ := hnd'
  have hN : Fintype.card V - 1 = n := by rw [F.card]; rfl
  have hN2 : Fintype.card V - 2 = n - 1 := by rw [F.card]; rfl
  have hboth : ¬ (e₁₂ ∉ C ∧ e₂₃ ∉ C) := by
    rintro ⟨he, h⟩
    have h1 := F.ouAll _ he v₂ (Ne.symm w2) (joins_right h12)
    have h2 := F.ouAll _ h v₂ (Ne.symm w2) (joins_left h23)
    have h12' := h12
    rw [h1, ← h2] at h12'
    exact v13 (joins_other (G.joins_comm.mp h12') h23)
  have hnone : ¬ (e₁₂ ∈ C ∧ e₂₃ ∈ C) := by
    rintro ⟨he, h⟩
    have h3 : v₃ = r (b + 1) ∨ v₃ = r (b - 1) := by
      rcases F.anchor_nbr hg.last (nbr_symm h3b) (Ne.symm w3) with h | h
      · exact .inl h
      · right; rwa [show b + (n - 1) = b - 1 + n by omega, F.per] at h
    rcases F.anchor_nbr hg.first h01 (Ne.symm w1) with h1 | h1
    · rw [h1] at h12
      have h2 : v₂ = r 2 := by
        rcases F.rim_nbr he h12 with h2 | h2
        · exact h2
        · rw [show 0 + 1 + (n - 1) = 0 + n by omega, F.per] at h2
          exact absurd h2.symm a2
      rw [h2] at h23
      have h4 : v₃ = r 3 := by
        rcases F.rim_nbr h h23 with h4 | h4
        · exact h4
        · rw [show 2 + (n - 1) = 1 + n by omega, F.per] at h4
          exact absurd (h1.trans h4.symm) v13
      rw [h4] at h3
      rcases h3 with h3 | h3
      · have := F.inj_lt (by omega) (by omega) h3; omega
      · have := F.inj_lt (by omega) (by omega) h3
        obtain ⟨bo, hbo⟩ := o1
        omega
    · rw [Nat.zero_add] at h1
      rw [h1] at h12
      have h2 : v₂ = r (n - 2) := by
        rcases F.rim_nbr he h12 with h2 | h2
        · rw [show n - 1 + 1 = 0 + n by omega, F.per] at h2
          exact absurd h2.symm a2
        · rwa [show n - 1 + (n - 1) = n - 2 + n by omega, F.per] at h2
      rw [h2] at h23
      have h4 : v₃ = r (n - 3) := by
        rcases F.rim_nbr h h23 with h4 | h4
        · rw [show n - 2 + 1 = n - 1 by omega] at h4
          exact absurd (h1.trans h4.symm) v13
        · rwa [show n - 2 + (n - 1) = n - 3 + n by omega, F.per] at h4
      rw [h4] at h3
      rcases h3 with h3 | h3 <;>
      · have := F.inj_lt (by omega) (by omega) h3; omega
  refine ⟨?_, ?_⟩
  · unfold Xor
    tauto
  intro he
  obtain ⟨h1, h | h⟩ :=
    hexFirst hB hR hGaps hEnd hG h5 h6 hP hC hg hnd h01 h12 h23 h3b he
  · exact ⟨h1, h.1⟩
  exfalso
  obtain ⟨h3, h2⟩ := h
  -- the transition omitting `α`, read from `w` in the reversed direction
  have hA' := hA
  rw [← hN] at hA'
  obtain ⟨hT, ⟨r', hr', r0, r1, rl, -, -, i, j, hi, hj, hri, hrj, hAR⟩, -⟩ :=
    hTr V E G hG h5 hP w C r b g hC hg.reading hA'
  obtain ⟨n', ed', ou', F'⟩ := exists_frame hB hR hG hT hr'
  have hnn : n' = n := by have := F'.card; rw [F.card] at this; omega
  subst hnn
  rw [hN] at hAR
  rw [hN2] at rl hri
  obtain ⟨q1, q2, q3, q4⟩ := hAR
  have hρ := rev_reading hR hG hT hr' F.card
  have hmod : ∀ k, 0 < k → k < n' → r' (n' - k % n') = r' (n' - k) := by
    intro k _ h; rw [Nat.mod_eq_of_lt h]
  have hρ0 : r' (n' - 0 % n') = w := by
    rw [Nat.zero_mod, Nat.sub_zero, ← r0]
    have := F'.per 0
    rwa [Nat.zero_add] at this
  have hρj : r' (n' - (n' - j) % n') = r 1 := by
    rw [hmod _ (by omega) (by omega), show n' - (n' - j) = j by omega, hrj]
  have hgap : IsGap G (r 0) (transition G w C r) (Finset.univ.erase (r 0))
      (fun k ↦ r' (n' - k % n')) (n' - j) (r' i) := by
    refine ⟨hρ, by omega, by rw [card_erase _ F.card]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hρ0]
      exact r0 ▸ (q4 0 (by omega)).mpr (by simp)
    · simp only [hρj]
      exact hrj ▸ (q4 j (by omega)).mpr (by simp)
    · intro k k0 k1 hk
      simp only [hmod k k0 (by omega)] at hk
      have := (q4 _ (by omega)).mp hk
      omega
    · exact (q4 i (by omega)).mpr (by simp)
    · simp only [hρ0]
      rw [← r0]
      exact F'.ne_lt (by omega) (by omega) (by omega)
    · simp only [hρj]
      rw [← hrj]
      exact F'.ne_lt (by omega) (by omega) (by omega)
  have hed : G.Joins (ed (b - 1)) (r b) v₃ := by
    have := F.edJoin (b - 1)
    rw [show b - 1 + 1 = b by omega, ← h3] at this
    exact G.joins_comm.mp this
  have hedT : ed (b - 1) ∉ transition G w C r := by
    rw [F.mem_transition (by omega)]
    obtain ⟨bo, hbo⟩ := o1
    exact Nat.not_odd_iff_even.mpr ⟨bo, by omega⟩
  have hfin := (hexFirst hB hR hGaps hEnd hG h5 h6 hP hT hgap (v₁ := r b) (v₂ := v₃) (v₃ := v₂)
    (by
      simp only [hρ0, hρj, ← h1]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨Ne.symm w0, a4, a3, a2, a1⟩, ⟨w4, w3, w2, w1⟩, ⟨Ne.symm v3b, Ne.symm v2b, Ne.symm v1b⟩,
        ⟨Ne.symm v23, Ne.symm v13⟩, Ne.symm v12⟩)
    (by simp only [hρ0]; exact hg.last) hed (G.joins_comm.mp h23)
    (by simp only [hρj]; rw [← h1]; exact ⟨e₁₂, G.joins_comm.mp h12⟩) hedT).1
  simp only [hmod 1 (by omega) (by omega), rl] at hfin
  have := F.inj_lt (by omega) (by omega) hfin
  omega

end Repair
end FrankNonStrong
end GraphPuzzles
