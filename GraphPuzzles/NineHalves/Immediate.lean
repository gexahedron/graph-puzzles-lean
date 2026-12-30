module

public import GraphPuzzles.NineHalves.Cases
public import GraphPuzzles.NineHalves.Plain

@[expose] public section

/-! # The patterns obtained directly from the rows or by one release -/

namespace GraphPuzzles.NineHalves

variable {α : Type*} [DecidableEq α] [Fintype α] {X Y : Shore α} {i j k : Stub}

theorem Shore.P.four (h : Y.P i j) (hn : i ≠ k) (hno : ¬Y.P i k) :
    Y.Full (toY (four i k)) := by
  obtain ⟨l,-,-,hl,hf⟩ := h.choose
  exact hf k hn.symm (fun e ↦ hno (e.symm ▸ h)) (fun e ↦ hno (e.symm ▸ hl))

theorem Triangle.all (s : Triangle X Y) (a b : Bool) : Y.Lift 1 (allFive a (!a) b b b) := by
  have hh := Y.plain_all (fun c ↦ if c then a else b)
  rw [s.r,s.right] at hh
  have he : straight false false (fun c ↦ if c then a else b) (fun _ _ ↦ false) false =
      toY (allFive a (!a) b b b) := by
    funext t; cases a <;> cases b <;> fin_cases t <;> rfl
  rw [he] at hh
  exact hh

namespace Square

theorem all (s : Square X Y) (b : Bool) : Y.Lift 1 (allFive true false b b true) := by
  have hh := Y.plain_all (fun c ↦ if c then true else b)
  rw [s.r,s.right] at hh
  have he : straight true false (fun c ↦ if c then true else b) (fun _ _ ↦ false) false =
      toY (allFive true false b b true) := by
    funext t; cases b <;> fin_cases t <;> rfl
  rw [he] at hh
  exact hh

theorem nil_two (s : Square X Y) : Y.Lift 1 (uniform 0 2 3) := by
  have hop : Y.Opposite (fun _ ↦ true) true true := by
    rw [Shore.Opposite,s.mate3]; decide
  have hh := Y.plain_one hop true
  rw [s.r,s.right] at hh
  have he : straight true false (fun _ ↦ true) (oneFlag true true) true =
      toY (uniform 0 2 3) := by funext t; fin_cases t <;> rfl
  rw [he] at hh
  exact hh

theorem minority (s : Square X Y) (hi : high i) : Y.Lift 1 (minor 1 0 i) := by
  obtain ⟨f,hf⟩ : ∃ f : Bool, i = if f then (3 : Stub) else 2 := by
    rcases hi with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  have hm : Y.mateBit false f = true := by cases f; exact s.mate0; exact s.mate1
  have hop : Y.Opposite (fun _ ↦ true) false f := by
    rw [Shore.Opposite,hm]; cases f <;> decide
  have hh := Y.plain_one hop true
  rw [s.r,s.right] at hh
  have he : straight true false (fun _ ↦ true) (oneFlag false f) true =
      toY (minor 1 0 i) := by
    rw [hf]
    funext t; cases f <;> fin_cases t <;> rfl
  rw [he] at hh
  exact hh

theorem last_all (s : Square X Y) (h : Clash X Y) :
    Y.Lift 1 (allFive false false true true false) := by
  have h2 : Y.P 2 4 := (s.pal _ _).mpr (by decide)
  have hn : ¬ Y.P 2 3 := by rw [s.pal]; decide
  have hy := (h2.four (by decide : (2:Stub) ≠ 3) hn).neg
  obtain ⟨b,hb⟩ := hy.release (unturn 2) (by rfl)
  cases b
  · have hx := (X.plain_all (fun _ ↦ true)).has.neg
    rw [s.left,s.p] at hx
    have e : Function.update (invert (toY (four 2 3))) (unturn 2) (some false) =
        toY (invert (straight true false (fun _ ↦ true) (fun _ _ ↦ false) false)) := by
      funext t; fin_cases t <;> rfl
    rw [e] at hb
    exact (h.one hx hb).elim
  · have e : Function.update (invert (toY (four 2 3))) (unturn 2) (some true) =
        toY (allFive false false true true false) := by funext t; fin_cases t <;> rfl
    rw [e] at hb
    exact hb

end Square
end GraphPuzzles.NineHalves
