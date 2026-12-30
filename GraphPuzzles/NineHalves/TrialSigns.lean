module

public import GraphPuzzles.NineHalves.Steps
public import GraphPuzzles.NineHalves.Trial

public import GraphPuzzles.NineHalves.Plain

@[expose] public section

/-! # The binary tests are sufficient on the actual rows -/

namespace GraphPuzzles.NineHalves.Chart

variable {n : ℕ} [NeZero n] (D : Chart n)

def trial (g e : Bool) : Trial :=
  ⟨D.A.J,D.A.p,D.B.p,g,e,D.A.mateBit g e,D.first g e⟩

def signs (g e B : Bool) : Move → Bool → Fin n → Bool
  | .plain => D.A.wave (phase B)
  | .mate d => (D.atMate g e d).flip (D.A.wave (phase B))
  | .split d => (D.atSplit d).flip (D.A.wave (phase B))

theorem signs_tip (g e B : Bool) (m : Move) (c f : Bool) :
    D.signs g e B m c ((D.A.row c).tip f) = (D.trial g e).terminal B m c f := by
  cases m <;> simp only [signs,Cut.flip,Cut.after_tip,D.A.wave_tip,Trial.terminal,Trial.tipFlip,
    Bool.xor_false] <;> rfl

theorem signs_mate (g e B : Bool) (m : Move) :
    D.signs g e B m (!g) ((D.A.row g).tip e) = (D.trial g e).mateSign B m := by
  cases m with
  | plain => simp only [signs,Trial.mateSign,Trial.mateFlip,Bool.xor_false]; rfl
  | mate d =>
    have hh : (D.atMate g e d).after (!g) ((D.A.row g).tip e) = !d :=
      (D.atMate g e d).after_start
    rw [signs,Cut.flip,hh]; rfl
  | split d => rw [signs,Cut.flip,D.split_suffix]; rfl

theorem signs_split (g e B : Bool) (m : Move) :
    D.signs g e B m D.A.J D.A.t = (D.trial g e).splitSign B m := by
  cases m with
  | plain => simp only [signs,Trial.splitSign,Trial.splitFlip,Bool.xor_false]; rfl
  | mate d => rw [signs,Cut.flip,D.mate_suffix]; rfl
  | split d =>
    have hh : (D.atSplit d).after D.A.J D.A.t = !d := (D.atSplit d).after_start
    rw [signs,Cut.flip,hh]; rfl

theorem signs_word (g e B : Bool) (m : Move) :
    display D.A g e (D.signs g e B m) = (D.trial g e).word B m := by
  simp only [display,Shore.face,Trial.word,D.signs_tip,D.signs_split]
  rfl

theorem signs_tip_opp (g e B : Bool) (m : Move) (h : (D.trial g e).pass B m = true) :
    Opposes (D.signs g e B m) g ((D.A.row g).tip e) := by
  rw [Opposes,D.signs_tip,D.signs_mate]
  simp only [Trial.pass,Bool.and_eq_true] at h
  exact bne_iff_ne.mp h.1

theorem signs_mate_opp (g e B d : Bool) (h : (D.trial g e).pass B (.mate d) = true)
    (hu : (D.atMate g e d).u ∈ D.A.full) :
    Opposes (D.signs g e B (.mate d)) (!g) (D.atMate g e d).u := by
  let M := D.atMate g e d
  have he : D.signs g e B (.mate d) (!g) M.u = (D.trial g e).mateSign B (.mate d) :=
    (M.flip_equal (phase B)).trans (D.signs_mate g e B (.mate d))
  have hc : M.after g M.u = false := M.before (by change g ≠ !g; simp) _
  change D.signs g e B (.mate d) (!g) M.u ≠ D.signs g e B (.mate d) (!(!g)) M.u
  rw [he,Bool.not_not,signs,Cut.flip,hc,Bool.xor_false,Shore.wave,Row.wave,D.mate_dest _ _ _ hu]
  simp only [Trial.pass,Bool.and_eq_true] at h
  exact bne_iff_ne.mp h.2

theorem signs_split_opp (g e B d : Bool) (h : (D.trial g e).pass B (.split d) = true)
    (hu : (D.atSplit d).u ∈ D.A.full) :
    Opposes (D.signs g e B (.split d)) D.A.J (D.atSplit d).u := by
  let M := D.atSplit d
  have he : D.signs g e B (.split d) D.A.J M.u = (D.trial g e).splitSign B (.split d) :=
    (M.flip_equal (phase B)).trans (D.signs_split g e B (.split d))
  have hc : M.after (!D.A.J) M.u = false := M.before (by change (!D.A.J) ≠ D.A.J; simp) _
  rw [Opposes,he,signs,Cut.flip,hc,Bool.xor_false,Shore.wave,Row.wave,D.split_dest _ hu]
  simp only [Trial.pass,Bool.and_eq_true] at h
  exact bne_iff_ne.mp h.2

theorem run (g e B : Bool) (m : Move) (h : (D.trial g e).pass B m = true) :
    D.A.Reaches ((D.trial g e).word B m) := by
  have hi := D.signs_tip_opp g e B m h
  cases m with
  | plain =>
    have hh : D.A.Opposite (phase B) g e := by
      simpa only [Shore.Opposite,Opposes,signs,D.A.wave_tip,D.A.wave_mate] using hi
    rw [Trial.plain_word]
    exact .inr (D.A.plain_one hh false).has
  | mate d =>
    rw [← D.signs_word]
    exact Cut.relocate (M := D.atMate g e d) (phase B) (Deficit.init D.A g e) (D.mate_case g e d)
      hi (D.signs_mate_opp g e B d h)
  | split d =>
    rw [← D.signs_word]
    exact Cut.relocate (M := D.atSplit d) (phase B) (Deficit.init D.A g e).swap
      (D.split_case g e d) hi (D.signs_split_opp g e B d h)

end GraphPuzzles.NineHalves.Chart
