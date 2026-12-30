module

public import GraphPuzzles.NineHalves.OddPair
public import GraphPuzzles.NineHalves.Words

@[expose] public section

/-! # The 234 patterns on the chosen shore

In the triangle case, missing the special end would force 23 in the
palette. In the square case, missing it at the last root would allow
a lone minority at 1 when 0 is omitted. -/

namespace GraphPuzzles.NineHalves.OddPair

variable {α : Type*} [DecidableEq α] [Fintype α] {H : Shore α} {i : ℕ}

def three (x y z : Bool) : Pattern := ![none,none,some x,some y,some z]

theorem display_change {z : α → Bool} (hi : i+2 < (O H).n) (he : i % 2 = 0)
    (hf : (fixed H).Changes z)
    (ht : ∀ j, Row.both (O H).n i j → z ((O H).get (j+1)) = !z ((O H).get j)) :
    H.Exact (three (!z (a H)) (!z (b H)) (z (q H)))
      {(false,(O H).get (i+1))} (fun _ ↦ false) := by
  let v := (O H).get (i+1)
  let m (c : Bool) (u : α) := if c = false ∧ u = v then 0 else 1
  let flags (c _ : Bool) := !c
  have h : H.Plan (signs H z) m flags (fun _ ↦ false) := by
    refine ⟨?_,fun u hu _ ↦ balance H z u hu⟩
    intro c
    cases c
    · have h' := Row.thread_change (R:=O H) (z:=z) (H.parity false) hi he ht
      simp only [m,true_and]; exact h'
    · simp only [m,Bool.true_eq_false,false_and,↓reduceIte]; exact even_row H hf
  have hv := h.single false v ((O H).mem _ (by omega)) (by intro c u _; simp [m])
  have hout : H.face (signs H z) flags (fun _ ↦ false) =
      three (!z (a H)) (!z (b H)) (z (q H)) := by
    change ![none,none,some (signs H z true (a H)),some (signs H z true (b H)),
      some (signs H z H.J H.t)] = _
    rw [t_sign,show signs H z true (a H) = _ from end_sign H z false,
      show signs H z true (b H) = _ from end_sign H z true]
    rfl
  rwa [hout] at hv

theorem visit_triangle (hj : H.J = false) (hn : ¬ H.Pair 2 3) : (walk H).Visit (q H) := by
  by_contra hno
  obtain ⟨i,h,he⟩ := Walk.skipped (ends H) hno
  obtain ⟨z,hf,ht,-,ha,hb,hq⟩ := h.signs (ends H)
  have hc := display_change h.1 h.2.1 hf ht
  rw [ha,hb,hq,he,q_false H hj] at hc
  have hs : (false,H.t) = H.site 4 := by rw [H.site_t,hj]
  rw [hs] at hc
  have hh := hc.close
  have e : Function.update (three (!false) (!false) true) (4:Stub) none = two 2 3 := by
    funext j; fin_cases j <;> rfl
  rw [e] at hh
  exact hn (hh.two_pair (by decide))

theorem visit_square (hn : ¬H.Full (four 0 1)) : (walk H).Visit (q H) := by
  have ho : (O H).n % 2 = 1 := H.parity false
  let i := (O H).n-1
  have hi : i < (O H).n := by dsimp [i]; omega
  have he : i % 2 = 0 := by dsimp [i]; omega
  by_contra hno
  have hd : (walk H).target i ≠ q H := fun h ↦ hno ⟨i,hi,he,h⟩
  obtain ⟨z,hf,hr,h1,hq,h2⟩ := Walk.avoid hi he (ends H) hd false true
  have ha : z (a H) = false := by rcases h2 with h|h <;> exact h.1
  have hb : z (b H) = false := by rcases h2 with h|h <;> exact h.2
  let flags (c e : Bool) := !c && !e
  have h : H.Plan (signs H z) (fun _ _ ↦ 1) flags (fun _ ↦ false) := by
    refine ⟨?_,fun v hv _ ↦ balance H z v hv⟩
    intro c
    cases c
    · have hh := Row.odd_end (z:=z) ho true (fun j hj ↦ ((O H).picked i).signs hr hj)
      exact hh.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by intro e; cases e <;> rfl)
    · exact even_row H hf
  have hout : H.face (signs H z) flags (fun _ ↦ false) = four 0 1 := by
    change ![none,some (z ((O H).get i)),some (signs H z true (a H)),
      some (signs H z true (b H)),some (signs H z H.J H.t)] = _
    rw [h1,t_sign,hq,show signs H z true (a H) = _ from end_sign H z false,
      show signs H z true (b H) = _ from end_sign H z true,ha,hb]
    funext t; fin_cases t <;> rfl
  exact hn (hout ▸ h.full (by intros; rfl))

theorem either_minor (h : (walk H).Visit (q H)) :
    H.Has 1 (minor 2 3 4) ∨ H.Has 1 (minor 3 2 4) := by
  obtain ⟨d,hd,hne,hc⟩ := h.change
  rw [ends,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hd
  obtain ⟨i,hi⟩ := hc
  rcases hd with rfl|rfl|rfl
  · have he : (fixed H).ends (O H).set = {q H,a H,b H} := by
      rw [ends]; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    obtain ⟨z,hf,ht,-,hq,ha,hb⟩ := hi.signs he
    have hh := (display_change hi.1 hi.2.1 hf ht).has (k:=1) (by simp)
    rw [hq,ha,hb] at hh
    have e : invert (three (!false) (!true) false) = minor 2 3 4 := by
      funext t; fin_cases t <;> rfl
    exact .inl (e ▸ hh.neg)
  · have he : (fixed H).ends (O H).set = {q H,b H,a H} := by
      rw [ends]; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    obtain ⟨z,hf,ht,-,hq,hb,ha⟩ := hi.signs he
    have hh := (display_change hi.1 hi.2.1 hf ht).has (k:=1) (by simp)
    rw [hq,ha,hb] at hh
    have e : invert (three (!true) (!false) false) = minor 3 2 4 := by
      funext t; fin_cases t <;> rfl
    exact .inr (e ▸ hh.neg)
  · contradiction

end GraphPuzzles.NineHalves.OddPair
