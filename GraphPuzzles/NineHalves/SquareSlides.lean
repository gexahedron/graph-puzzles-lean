module

public import GraphPuzzles.NineHalves.Cases

@[expose] public section

/-! # The two applications of long-row sliding in the four-cycle case -/

namespace GraphPuzzles.NineHalves.Square
variable {α : Type*} [DecidableEq α] [Fintype α] {X Y : Shore α} {i : Stub}

theorem block (s : Square X Y) (f : Bool) : ¬Y.Full (four (rim false f) 2) := by
  intro hh
  have hn : (2 : Stub) ≠ rim false f := by cases f <;> decide
  obtain ⟨j,k,hjk,hj,hk,pj,pk⟩ := hh.four_pair hn
  have aux (t : Stub) (h : t ≠ 2) (p : Y.Pair (rim false f) t) : t = 4 := by
    have hp : Y.P (turn (rim false f)) (turn t) := by simpa [Shore.P] using p
    have hs := (s.pal _ _).mp hp
    exact (by decide : ∀ (e : Bool) (u : Stub), u ≠ 2 →
      square (turn (rim false e)) (turn u) → u = 4) f t h hs
  exact hjk ((aux j hj pj).trans (aux k hk pk).symm)

private theorem local_i (hi : high i) : ∃ f, unturn i = rim false f := by
  rcases hi with rfl|rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

private theorem index_i (hi : high i) : ∃ f, i = rim true f := by
  rcases hi with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem on_right_one (s : Square X Y) (hy : Spare Y) (hi : high i) :
    Y.Lift 1 (minor 1 i 4) ∨ (Y.Lift 1 (minor i 1 4) ∧ Y.Lift 1 (uniform i 1 4)) := by
  obtain ⟨f,hf⟩ := local_i hi
  obtain ⟨star,hs⟩ := hy
  let D : Sweep Y := ⟨s.right,f,true,star,hs⟩
  have hh : ¬ Y.Full (four D.h D.c) := s.block (!f)
  simp only [Shore.Lift,toY_minor,toY_uniform,hf]
  exact D.from_t (D.first_t hh)

theorem on_right_zero (s : Square X Y) (hy : Spare Y) (hi : high i) :
    Y.Lift 1 (uniform i 0 4) ∨ (Y.Lift 1 (minor i 0 4) ∧ Y.Lift 1 (minor 0 i 4)) := by
  obtain ⟨f,hf⟩ := local_i hi
  obtain ⟨star,hs⟩ := hy
  let D : Sweep Y := ⟨s.right,f,false,star,hs⟩
  have hh : ¬ Y.Full (four D.h D.j) := s.block (!f)
  simp only [Shore.Lift,toY_minor,toY_uniform,hf]
  exact D.from_i (D.first_i hh)

theorem on_left (s : Square X Y) (h : Clash X Y) (hx : Spare X) (hi : high i) :
    X.Has 1 (minor i 0 4) ∨ X.Has 1 (minor 0 i 4) := by
  obtain ⟨e,he⟩ := index_i hi
  obtain ⟨star,hs⟩ := hx
  let D : Sweep X := ⟨s.left,false,e,star,hs⟩
  have hj : D.j = i := he.symm
  have hn : ¬ X.Pair D.i D.j := by
    rw [hj]
    exact fun hp ↦ h.separate hp (s.cross hi (by decide : outerStub 0)).symm
  rcases D.from_t (D.hit hn) with h1|⟨h0,-⟩
  · rw [hj] at h1; exact .inl h1.has
  · rw [hj] at h0; exact .inr h0.has

theorem lift_one (s : Square X Y) (h : Clash X Y) (hy : Spare Y) (hi : high i) :
    Y.Lift 1 (minor 1 i 4) := by
  rcases s.on_right_one hy hi with h1|⟨hm,hu⟩
  · exact h1
  · have hn : i ≠ 1 := by rcases hi with rfl|rfl <;> decide
    have hn' : i ≠ 4 := by rcases hi with rfl|rfl <;> decide
    rcases s.base.release hn hn' with ha|ha
    · exact (h.one ha.has hu).elim
    · exact (h.one ha.has hm).elim

theorem lift_zero (s : Square X Y) (h : Clash X Y) (hx : Spare X) (hy : Spare Y) (hi : high i) :
    Y.Lift 1 (uniform i 0 4) := by
  rcases s.on_right_zero hy hi with hu|⟨hm,hn⟩
  · exact hu
  · rcases s.on_left h hx hi with ha|ha
    · exact (h.one ha hm).elim
    · exact (h.one ha hn).elim

end GraphPuzzles.NineHalves.Square
