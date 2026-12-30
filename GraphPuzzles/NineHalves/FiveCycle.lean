module

public import GraphPuzzles.NineHalves.Outward
public import GraphPuzzles.NineHalves.TrialSigns

@[expose] public section

/-! # The missing four-stub test in the five-cycle case -/

namespace GraphPuzzles.NineHalves.Chart

variable {n : ℕ} [NeZero n] (D : Chart n)

def bothSigns := D.forwardFour.flip (D.signs true false false (.mate false))

def exceptional : Trial := ⟨false,true,true,true,false,false,true⟩

namespace Outward

variable {D} (q : D.Outward) (ht : D.trial true false = exceptional)

include q ht

theorem at_two : Opposes D.bothSigns true ((D.A.row true).tip false) := by
  have hp := D.signs_tip_opp true false false (.mate false) (by rw [ht]; decide)
  have he : D.forwardFour.after (!true) ((D.A.row true).tip false) = false := by
    rw [D.split_suffix]
    have hf : D.first true false = true := decide_eq_true q.lt
    simp [hf]
  rw [bothSigns,Opposes,Cut.flip,Cut.flip,Cut.after_tip,he,Bool.and_false,Bool.xor_false,
    Bool.xor_false]
  exact hp

theorem at_back : Opposes D.bothSigns D.backTwo.c D.backTwo.u := by
  have hp := D.signs_mate_opp true false false false (by rw [ht]; decide) q.back.1
  have hn : (!D.backTwo.c) ≠ D.forwardFour.c := by rw [q.eq]; simp
  rw [bothSigns,Opposes,Cut.flip,Cut.flip,q.before,D.forwardFour.before hn,
    Bool.xor_false,Bool.xor_false]
  exact hp

theorem at_front : Opposes D.bothSigns D.forwardFour.c D.forwardFour.u := by
  have hn : (!D.forwardFour.c) ≠ D.backTwo.c := by rw [q.eq]; simp
  have he : D.bothSigns D.forwardFour.c D.forwardFour.u = false := by
    have hu : D.forwardFour.after D.forwardFour.c D.forwardFour.u = true := by
      exact decide_eq_true ⟨rfl,D.forwardFour.u_pos.ge⟩
    have hx : D.A.wave (phase false) D.forwardFour.c D.forwardFour.u =
        (D.A.wave (phase false) D.forwardFour.c D.forwardFour.v ^^ true) := by
      have hh := D.forwardFour.flip_equal (phase false)
      rw [Cut.flip,Cut.flip,hu,Cut.after_start] at hh
      change (_ ^^ true) = (_ ^^ false) at hh
      simpa using congrArg (fun b ↦ b ^^ true) hh
    have hy : D.A.wave (phase false) D.forwardFour.c D.forwardFour.v = true := by
      have h : D.A.p = true := congrArg Trial.p ht
      change (phase false D.A.J ^^ D.A.p) = true
      simp [phase,h]
    change D.forwardFour.flip (D.backTwo.flip (D.A.wave (phase false))) _ _ = _
    rw [Cut.flip,Cut.flip,hu,q.after,hx,hy]; rfl
  have ho : D.forwardFour.after (!D.forwardFour.c) D.forwardFour.u = false :=
    D.forwardFour.before (by simp) _
  have hx : D.A.wave (phase false) (!D.forwardFour.c) D.forwardFour.u = true := by
    have hr : D.B.p = true := congrArg Trial.r ht
    have h := D.split_dest true q.front.1
    rw [hr,q.row] at h
    change (phase false (!D.A.J) ^^ bit ((D.A.row (!D.A.J)).idx D.forwardFour.u)) = _
    rw [q.row,h]; rfl
  rw [Opposes,he]
  change false ≠ D.forwardFour.flip (D.backTwo.flip (D.A.wave (phase false))) _ _
  rw [Cut.flip,Cut.flip,ho,D.backTwo.before hn,hx]; decide

theorem face : display D.A true false D.bothSigns = invert (four 2 3) := by
  have hh (c f : Bool) : D.bothSigns c ((D.A.row c).tip f) =
      ((exceptional.terminal false (.mate false) c f) ^^ (decide (c = false) && f)) := by
    rw [bothSigns,Cut.flip,D.signs_tip,Cut.after_tip,ht]
    have he : D.forwardFour.c = false := q.row
    rw [he]
  have hs : D.bothSigns D.A.J D.A.t = exceptional.splitSign false (.mate false) := by
    have he : D.forwardFour.after D.A.J D.A.t = false := D.forwardFour.after_start
    rw [bothSigns,Cut.flip,D.signs_split,ht,he,Bool.xor_false]
  simp only [display,Shore.face,hh,hs]
  funext t; fin_cases t <;> rfl

theorem reaches : D.A.Reaches (four 2 3) := by
  have h : D.A.Reaches (display D.A true false D.bothSigns) :=
    Cut.apart (M := D.backTwo) (N := D.forwardFour) (phase false)
      (Deficit.init D.A true false) q.back.1 q.front.1 q.back.2 q.front.2 q.different q.order.ne
      (q.at_two ht) (q.at_back ht) (q.at_front ht)
  rw [q.face ht] at h
  simpa using h.neg

end Outward
end GraphPuzzles.NineHalves.Chart
