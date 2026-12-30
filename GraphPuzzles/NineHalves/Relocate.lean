module

public import GraphPuzzles.NineHalves.Wires
public import GraphPuzzles.NineHalves.Deficit

@[expose] public section

/-! # Relocating one or both uncovered vertices -/

namespace GraphPuzzles.NineHalves

variable {α : Type*} [DecidableEq α] [Fintype α] {H : Shore α} {g e : Bool} {a : Pattern}

def Shore.Reaches (H : Shore α) (a : Pattern) := H.Has 0 a ∨ H.Has 2 a

theorem Shore.Reaches.neg (h : H.Reaches a) : H.Reaches (invert a) :=
  h.imp Shore.Has.neg Shore.Has.neg

def display (H : Shore α) (g e : Bool) (z : Bool → α → Bool) :=
  H.face z (oneFlag g e) (fun _ ↦ false)

omit [Fintype α] [DecidableEq α] in
theorem display_eq {z : Bool → α → Bool} {s : α → Bool} (h : s H.t = false) :
    H.face z (oneFlag g e) s = display H g e z := by simp [display,Shore.face,h]

def Opposes (z : Bool → α → Bool) (c : Bool) (v : α) := z c v ≠ z (!c) v

omit [DecidableEq α] [Fintype α] in
theorem Opposes.across {z : Bool → α → Bool} {c : Bool} {v : α} (h : Opposes z c v) :
    z false v ≠ z true v := by
  cases c
  · exact h
  · exact Ne.symm h

namespace Cut

variable {M N : Cut H} {b : Bool × α} {z : Bool → α → Bool}

theorem relocate (k : Bool → Bool)
    (h : Deficit H (H.rimCount (oneFlag g e)) (retained H g e) (M.c,M.v) b)
    (hcase : (M.c,M.u) = b ∨ (M.u ∈ H.full ∧ retained H g e M.u = true))
    (hi : Opposes (M.flip (H.wave k)) g ((H.row g).tip e))
    (hu : M.u ∈ H.full → Opposes (M.flip (H.wave k)) M.c M.u) :
    H.Reaches (display H g e (M.flip (H.wave k))) := by
  have hw := (Wires.start H k (oneFlag g e)).mark M (Wires.clear M _)
  have he (v : α) (hv : v ∈ H.full) (h' : retained H g e v = false) :
      M.flip (H.wave k) false v ≠ M.flip (H.wave k) true v := by
    have hn : v ≠ H.t := fun e ↦ H.split (e ▸ hv)
    have hh : v = (H.row g).tip e := by simpa [retained,hn] using h'
    rw [hh]; exact hi.across
  rcases hcase with hj|⟨hf,hs⟩
  · left
    have hh := ((hw.plan he).full (h.join hj)).has
    rwa [display_eq (by simp [retained])] at hh
  · right
    have hp := hw.plan (s := expose (retained H g e) M.u) (by
      intro v hv h'
      by_cases hn : v = M.u
      · rw [hn]; exact (hu hf).across
      · exact he _ hv (by simpa [expose,hn] using h'))
    have hh := (h.advance hf hs).realize hp
    rwa [display_eq (by simp [expose,retained])] at hh

/-- Two steps into distinct previously matched spokes. -/
theorem apart (k : Bool → Bool)
    (h : Deficit H (H.rimCount (oneFlag g e)) (retained H g e) (M.c,M.v) (N.c,N.v))
    (hm : M.u ∈ H.full) (hn : N.u ∈ H.full) (h1 : retained H g e M.u = true)
    (h2 : retained H g e N.u = true) (hne : M.u ≠ N.u) (hd : M.edge ≠ N.edge)
    (hi : Opposes (N.flip (M.flip (H.wave k))) g ((H.row g).tip e))
    (hu : Opposes (N.flip (M.flip (H.wave k))) M.c M.u)
    (hv : Opposes (N.flip (M.flip (H.wave k))) N.c N.u) :
    H.Reaches (display H g e (N.flip (M.flip (H.wave k)))) := by
  have hw := (Wires.start H k (oneFlag g e)).mark M (Wires.clear M _)
  have hw' := hw.mark N (by simp [add,Wires.clear,hit,hd.symm])
  have hh := ((h.advance hm h1).swap.advance hn (by simp [expose,hne.symm,h2]))
  have hp := hw'.plan (s := expose (expose (retained H g e) M.u) N.u) (by
    intro v hmem h'
    by_cases hN : v = N.u
    · rw [hN]; exact hv.across
    by_cases hM : v = M.u
    · rw [hM]; exact hu.across
    have hnt : v ≠ H.t := fun e ↦ H.split (e ▸ hmem)
    have he : v = (H.row g).tip e := by simpa [expose,hN,hM,retained,hnt] using h'
    rw [he]; exact hi.across)
  have hres := hh.realize hp
  right
  rwa [display_eq (by simp [expose,retained])] at hres

end Cut
end GraphPuzzles.NineHalves
