module

public import GraphPuzzles.NineHalves.Sweep

@[expose] public section

/-! # The real stubs at a change and at the first root -/

namespace GraphPuzzles.NineHalves.Sweep

variable {α : Type*} {H : Shore α} (D : Sweep H)

/-- Values at i, j and the split position, and the optional fourth sign at c. -/
def word (x y z : Bool) (p : Pin) : Pattern :=
  ends5 (fun r e ↦ if r then if e = D.e then some y else p else
    if e = D.f then some x else none) (some z)

def flags (d c e : Bool) : Bool :=
  if c then if e = D.e then false else d else decide (e ≠ D.f)

theorem face_eq (z : α → Bool) (d : Bool) :
    H.face (signs z) (D.flags d) (fun _ ↦ false) =
    D.word (!z D.I) (z ((H.row true).tip D.e)) (z H.t) (pin (z ((H.row true).tip (!D.e))) d) := by
  funext t
  induction t using by_stub with
  | h c e =>
    cases c
    · by_cases he : e = D.f <;> simp [Shore.face,word,signs,flags,pin,I,he]
    · by_cases he : e = D.e
      · simp [Shore.face,word,signs,flags,pin,he]
      · have ho : e = !D.e := by cases e <;> cases ht : D.e <;> simp_all
        simp [Shore.face,word,signs,flags,ho]
  | hs => simp [Shore.face,word,pin,signs,D.long]

theorem plan {z : α → Bool} {m : α → ℕ} (d : Bool)
    (hs : (H.row false).Thread (signs z false) (fun _ ↦ 1) (fun g ↦ decide (g ≠ D.f)))
    (hl : D.L.Thread z m (fun e ↦ if e then false else d)) :
    H.Plan (signs z) (fun c v ↦ if c then m v else 1) (D.flags d) (fun _ ↦ false) := by
  constructor
  · intro c
    cases c
    · exact hs
    · exact D.reroute hl
  · intro v _ _; simp [signs]

variable [DecidableEq α] [Fintype α]

theorem change {i : ℕ} (hi : i+2 < D.W.n) (he : i % 2 = 0)
    {z : α → Bool} (hf : D.fixed.Changes z)
    (ha : ∀ j, Row.both D.W.n i j → z (D.W.get (j+1)) = !z (D.W.get j)) :
    H.Exact (D.word (!z D.I) (!z D.star) (z H.t) none)
      {(true,D.W.get (i+1))} (fun _ ↦ false) := by
  have hc := Row.thread_change (R:=D.W) D.W_odd hi he ha
  have hi' : i+1 < D.L.n := by rw [D.W_n] at hi; omega
  have hu : D.W.get (i+1) ∈ D.L.set := by
    change (D.L.snoc D.star D.L_fresh).get (i+1) ∈ _
    rw [D.L.snoc_get hi']; exact D.L.mem _ hi'
  have hn : D.star ≠ D.W.get (i+1) := fun h ↦ D.L_fresh (h.symm ▸ hu)
  obtain ⟨hl,hs⟩ := Row.Thread.drop (R:=D.L) (hx:=D.L_fresh) hc D.L_pos
    (by simp [hn]) rfl
  have hw := D.plan true (D.short_thread hf) hl
  rw [D.L_last] at hs
  rw [D.L_set] at hu
  have hx := hw.single true _ hu (by
    intro c v _
    cases c <;> simp)
  rw [D.face_eq,hs] at hx
  exact hx

omit [Fintype α] in
theorem first {z : α → Bool} (hf : D.fixed.Changes z) (hr : (D.W.along 0).Changes z) :
    H.Full (D.word (!z D.I) (!z D.star) (z H.t) (some (z (D.W.get 0)))) := by
  have hc := Row.odd_end (z:=z) D.W_odd false (fun _ h ↦ (D.W.picked 0).signs hr h)
  obtain ⟨hl,hs⟩ := Row.Thread.drop (R:=D.L) (hx:=D.L_fresh) hc D.L_pos rfl rfl
  have hw := D.plan false (D.short_thread hf) hl
  have hh := hw.full (by intro c v _; simp)
  rw [D.L_last] at hs
  rw [D.face_eq,hs] at hh
  rw [D.W_first]
  exact hh

end GraphPuzzles.NineHalves.Sweep
