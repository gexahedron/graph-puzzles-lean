module

public import GraphPuzzles.NineHalves.FiveCycle
public import GraphPuzzles.NineHalves.ReplacementTables

@[expose] public section

/-! # The attainable minority positions

The four columns are indexed by the omitted rim stub. The two
orders are kept separately here. The entry [1,4,3] also includes
the outward two-step move. A smaller list would still be sound.
-/

namespace GraphPuzzles.NineHalves.Trial

def column (g e : Bool) (a b c d : List Stub) :=
  if g then if e then d else c else if e then b else a

def claimed (T : Trial) : List Stub :=
  let row := column T.g T.e
  match T.J,T.p,T.r,T.h,T.first with
  | false,false,true,false,_ => row [2] [2,3] [0] [1]
  | false,false,true,true,false => row [2,3] [3] [1,3] [1,2]
  | false,false,true,true,true => row [2,3] [3] [0,3] [0,2]
  | false,true,false,false,false => row [1] [3,4] [0,4] [4]
  | false,true,false,false,true => row [1] [3,4] [4] [1,4]
  | false,true,false,true,false => row [2,4] [0] [] [0,1]
  | false,true,false,true,true => row [2,4] [0] [0,1] []
  | false,true,true,false,false => row [1,3] [4] [0,4] [0,4]
  | false,true,true,false,true => row [1,3] [4] [1,4,3] [1,4]
  | false,true,true,true,_ => row [4] [0,2] [1] [0]
  | true,false,false,false,false => row [1,4] [4] [4] [1]
  | true,false,false,false,true => row [] [4] [4] [1]
  | true,false,false,true,false => row [3] [0,3] [3,4] [0,4]
  | true,false,false,true,true => row [3,4] [3,4] [3,4] [0,4]
  | true,true,false,false,false => row [2] [2,4] [0,3] [2,4]
  | true,true,false,false,true => row [1,2] [0,2] [0,3] [2,4]
  | true,true,false,true,false => row [1,4] [0] [1] [2]
  | true,true,false,true,true => row [] [0] [1] [2]
  | _,_,_,_,_ => []

/-- For the reverse orientation we only use trials with no change. -/
def fixed (T : Trial) : List Stub :=
  let row := column T.g T.e
  match T.J,T.p,T.h with
  | false,false,false => row [2] [2] [] []
  | false,false,true => row [3] [3] [3] [2]
  | false,true,false => row [] [] [4] [4]
  | false,true,true => []
  | true,false,false => row [] [] [4] []
  | true,false,true => row [3] [3] [3] []
  | true,true,false => row [2] [2] [] [4]
  | true,true,true => row [] [] [] [2]

def produces (T : Trial) (l : Stub) (B : Bool) (m : Move) :=
  let a := four (rim T.g T.e) l
  T.pass B m && (Replacement.same (T.word B m) a || Replacement.same (T.word B m) (invert a))

def reached (T : Trial) (l : Stub) :=
  [false,true].any fun B ↦ [Move.plain,.mate false,.mate true,.split false,.split true].any
    (T.produces l B)

def certified (T : Trial) :=
  T.claimed.all (fun l ↦ l != rim T.g T.e &&
    (T.reached l || decide (T = Chart.exceptional ∧ l = 3))) &&
  T.fixed.all (fun l ↦ l != rim T.g T.e &&
    (T.produces l false .plain || T.produces l true .plain))

set_option maxHeartbeats 3200000 in
theorem check (T : Trial) : T.certified = true := by
  obtain ⟨J,p,r,g,e,h,o⟩ := T
  revert J p r g e h o
  decide +kernel

theorem extracted {T : Trial} {l : Stub} {B : Bool} {m : Move} (h : T.produces l B m = true) :
    T.pass B m = true ∧ (T.word B m = four (rim T.g T.e) l ∨
      T.word B m = invert (four (rim T.g T.e) l)) := by
  simp only [produces,Bool.and_eq_true,Bool.or_eq_true] at h
  exact ⟨h.1,h.2.imp Replacement.same_eq Replacement.same_eq⟩

theorem forward {T : Trial} {l : Stub} (hl : l ∈ T.claimed) :
    l ≠ rim T.g T.e ∧ ((∃ B m, T.produces l B m = true) ∨ (T = Chart.exceptional ∧ l = 3)) := by
  have hh := check T
  simp only [certified,Bool.and_eq_true,List.all_eq_true] at hh
  have h := hh.1 l hl
  simp only [bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq,reached,List.any_eq_true] at h
  exact ⟨h.1,h.2.imp_left (by rintro ⟨B,-,m,-,hp⟩; exact ⟨B,m,hp⟩)⟩

theorem backward {T : Trial} {l : Stub} (hl : l ∈ T.fixed) :
    l ≠ rim T.g T.e ∧ ∃ B, T.produces l B .plain = true := by
  have hh := check T
  simp only [certified,Bool.and_eq_true,List.all_eq_true] at hh
  have h := hh.2 l hl
  simp only [bne_iff_ne,Bool.or_eq_true] at h
  exact ⟨h.1,h.2.elim (fun h ↦ ⟨false,h⟩) (fun h ↦ ⟨true,h⟩)⟩

end GraphPuzzles.NineHalves.Trial
