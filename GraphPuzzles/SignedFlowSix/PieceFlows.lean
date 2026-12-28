module

public import GraphPuzzles.SignedFlowSix.PieceSums

@[expose] public section

/-!
# Flows of rings, of the digon and of frames

Lemma 2.2, Lemma 3.2 and Lemma 3.3 of *Graph Puzzles V.7*.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Piece

open LoopMultigraph

theorem ring_sgn_link {k : ℕ} (P : Fin k → TT) (i : Fin k) : (ring k P).sgn (.inr i) = 1 := rfl

theorem ring_sgn_part {k : ℕ} (P : Fin k → TT) (i : Fin k) (e : (P i).S.E) :
    (ring k P).sgn (.inl ⟨i, e⟩) = (P i).S.sgn e := rfl

/-- Lemma 2.2. -/
theorem ringFlow_parts : RingFlowStatement := by
  intro k P
  constructor
  · intro φ hφ i
    refine ⟨fun e ↦ hφ.ends (.inl ⟨i, e⟩), fun v ↦ ?_⟩
    have h := (ring_sumAt P φ i v).symm.trans (hφ.vertex ⟨i, v⟩)
    have e1 := hφ.ends (.inr ((finRotate k).symm i))
    rw [ring_sgn_link] at e1
    rw [e1] at h
    split_ifs at h ⊢ <;> linarith
  · intro x ψ hψ
    constructor
    · rintro (⟨i, e⟩ | i)
      · exact (hψ i).1 e
      · rw [ring_sgn_link]
        simp [SignedFlowSix.ringFlow]
    · rintro ⟨i, v⟩
      refine (ring_sumAt P _ i v).trans ?_
      have h := (hψ i).2 v
      change (P i).S.sumAt (ψ i) v + ((if v = (P i).f then x i else 0) +
        (if v = (P i).s then -(x ((finRotate k).symm i)) else 0)) = 0
      rw [h]
      split_ifs <;> ring

theorem digon_sumAt (φ : Fin 2 → Fin 2 → ℝ) (v : Fin 2) :
    digon.S.sumAt φ v = φ 0 v + φ 1 v := by
  refine (sumAt_eq digon.S φ v).trans ?_
  change (∑ e : Fin 2, ∑ i : Fin 2, if i = v then φ e i else 0) = _
  simp

theorem digon_sgn_zero : digon.S.sgn (0 : Fin 2) = 1 := rfl

theorem digon_sgn_one : digon.S.sgn (1 : Fin 2) = -1 := rfl

/-- Lemma 3.2. -/
theorem digon_iff : DigonStatement := by
  intro x y φ
  have h0 : (∀ v : Fin 2, SignedFlowSix.digon.S.sumAt φ v =
      (if v = 0 then x else 0) + (if v = 1 then -y else 0)) ↔
      φ 0 0 + φ 1 0 = x ∧ φ 0 1 + φ 1 1 = -y := by
    simp [Fin.forall_fin_two, digon_sumAt]
  have h1 : (∀ e : Fin 2, φ e 1 = -(SignedFlowSix.digon.S.sgn e) * φ e 0) ↔
      φ 0 1 = -φ 0 0 ∧ φ 1 1 = φ 1 0 := by
    rw [Fin.forall_fin_two, digon_sgn_zero, digon_sgn_one]
    simp
  refine (and_congr h1 h0).trans ?_
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem frame_sgn_zero (P Q : TT) : (frame P Q).S.sgn (.inl 0) = -1 := rfl

theorem frame_sgn_new (P Q : TT) (j : Fin 7) (h : j ≠ 0) : (frame P Q).S.sgn (.inl j) = 1 := by
  change (if decide (j = 0) = true then (-1 : ℝ) else 1) = 1
  simp [h]

/-- Lemma 3.3. -/
theorem frame_iff : FrameStatement := by
  intro P Q x y φ
  refine and_congr_right fun he ↦ ?_
  have e0 : φ (.inl 0) 1 = φ (.inl 0) 0 := by
    have := he (.inl 0); rw [frame_sgn_zero] at this; linarith
  have en : ∀ j : Fin 7, j ≠ 0 → φ (.inl j) 1 = -φ (.inl j) 0 := by
    intro j hj
    have := he (.inl j); rw [frame_sgn_new P Q j hj] at this; linarith
  have e1 := en 1 (by decide)
  have e2 := en 2 (by decide)
  have e3 := en 3 (by decide)
  have e4 := en 4 (by decide)
  have e5 := en 5 (by decide)
  have e6 := en 6 (by decide)
  have hs := frame_sumAt_s P Q φ
  have hp := frame_sumAt_p P Q φ
  have hf := frame_sumAt_f P Q φ
  have hq := frame_sumAt_q P Q φ
  have hl := frame_sumAt_left P Q φ
  have hr := frame_sumAt_right P Q φ
  rw [e0] at hp
  rw [e2, e3] at hf
  rw [e1, e6] at hq
  rw [e4] at hl
  rw [e5] at hr
  change (∀ v : Fin 4 ⊕ (P.S.V ⊕ Q.S.V), (SignedFlowSix.frame P Q).S.sumAt φ v =
    (if v = .inl 0 then x else 0) + (if v = .inl 2 then -y else 0)) ↔ _
  constructor
  · intro h
    have ws := hs.symm.trans (h (.inl 0))
    have wp := hp.symm.trans (h (.inl 1))
    have wf := hf.symm.trans (h (.inl 2))
    have wq := hq.symm.trans (h (.inl 3))
    simp at ws wp wf wq
    refine ⟨⟨fun e ↦ he (.inr (.inl e)), fun v ↦ ?_⟩, ⟨fun e ↦ he (.inr (.inr e)), fun v ↦ ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · have w := (hl v).symm.trans (h (.inr (.inl v)))
      simp only [reduceCtorEq, ite_false] at w
      split_ifs at w ⊢ <;> linarith
    · have w := (hr v).symm.trans (h (.inr (.inr v)))
      simp only [reduceCtorEq, ite_false] at w
      split_ifs at w ⊢ <;> linarith
    all_goals linarith
  · rintro ⟨hP, hQ, h1, h2, h3, h4⟩ (v | v | v)
    · fin_cases v
      · refine hs.trans ?_
        simp; linarith
      · refine hp.trans ?_
        simp; linarith
      · refine hf.trans ?_
        simp; linarith
      · refine hq.trans ?_
        simp; linarith
    · refine (hl v).trans ?_
      rw [hP.2 v]
      simp only [reduceCtorEq, ite_false]
      split_ifs <;> ring
    · refine (hr v).trans ?_
      rw [hQ.2 v]
      simp only [reduceCtorEq, ite_false]
      split_ifs <;> ring

end Piece
end SignedFlowSix
end GraphPuzzles
