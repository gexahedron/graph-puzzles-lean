module

public import GraphPuzzles.NineHalves.Join

@[expose] public section

/-! # The obstruction cannot contain a protected hole -/

namespace GraphPuzzles.NineHalves

namespace Frame.Trap

variable {n : ℕ} [NeZero n] {F : Frame n} {U X : Finset (Vertex n)} {w : Vertex n → Cell}

theorem split (h : F.Trap w X U) (hv : F.Valid w) (c : Bool) (v : Fin n)
    (hh : (w (c,v)).wt = 0 ∨ (w (c,v)).spoke = none) :
    (c,v) ∈ U ↔ (!c,v) ∈ U := by
  have he := (pin_opp.mp (hv.spoke v)).1
  cases c
  · apply h.spoke
    simp [Cell.spoke,pin] at hh
    tauto
  · symm; apply h.spoke
    simp [Cell.spoke,pin] at hh
    rw [he]; tauto

theorem no_left (h : F.Trap w X U) (hv : F.Valid w) {c : Bool} {v u : Fin n}
    (hu : (c,u) ∈ X) (he : F.succ c u = v)
    (hh : (w (c,v)).wt = 0 ∨ (w (c,v)).left = none) : (c,v) ∉ U := by
  subst v
  have ha := (pin_opp.mp (hv.rim c u)).1
  have hr := h.rim c u (by simp [Cell.left,pin] at hh; rw [ha]; tauto)
  exact fun h' ↦ Finset.disjoint_left.mp h.disj hu (hr.mpr h')

theorem no_right (h : F.Trap w X U) {c : Bool} {v u : Fin n}
    (hu : (c,u) ∈ X) (he : F.succ c v = u)
    (hh : (w (c,v)).wt = 0 ∨ (w (c,v)).right = none) : (c,v) ∉ U := by
  subst u
  have hr := h.rim c v (by simp [Cell.right,pin] at hh; tauto)
  exact fun h' ↦ Finset.disjoint_left.mp h.disj hu (hr.mp h')

end Frame.Trap

namespace Chart

open Frame

variable {n : ℕ} [NeZero n] {D : Chart n} {x y : Board (Fin n)} {U : Finset (Vertex n)}

theorem outer_protected (h : D.F.Trap (D.join x y) D.X U) (hv : D.F.Valid (D.join x y))
    (i : Stub) (hh : (y (D.B.site i).1 (D.B.site i).2).wt = 0 ∨ D.B.out y i = none) :
    swapV n (D.B.site i) ∉ U := by
  induction i using by_stub with
  | h c e =>
    cases c <;> cases e
    · rw [Shore.out_l,Shore.site_rim,D.B_left] at hh
      rw [Shore.site_rim,D.B_left]
      apply h.no_left hv (D.at_end true) (D.succ_end true)
      rw [D.join_out _ _ (D.after true)]
      exact hh
    · rw [Shore.out_r,Shore.site_rim,D.B_right] at hh
      rw [Shore.site_rim,D.B_right]
      apply h.no_right (D.at_start true) (D.wrap true)
      rw [D.join_out _ _ (D.before true)]
      exact hh
    · rw [Shore.out_l,Shore.site_rim,D.B_rev_left] at hh
      rw [Shore.site_rim,D.B_rev_left]
      apply h.no_right (D.at_start false) (D.wrap false)
      rw [D.join_out _ _ (D.before false),outer_wt]
      exact hh
    · rw [Shore.out_r,Shore.site_rim,D.B_rev_right] at hh
      rw [Shore.site_rim,D.B_rev_right]
      apply h.no_left hv (D.at_end false) (D.succ_end false)
      rw [D.join_out _ _ (D.after false),outer_wt]
      exact hh
  | hs =>
    have he := h.split hv (!D.J) D.t (by
      rw [D.join_out _ _ D.path'.2,outer_wt,outer_spoke,Bool.not_not]; exact hh)
    rw [Bool.not_not] at he
    exact fun h' ↦ Finset.disjoint_left.mp h.disj D.path.2 (he.mp h')

theorem no_trap (h : D.F.Trap (D.join x y) D.X U) (hv : D.F.Valid (D.join x y))
    (hs : D.B.Safe y) : False := by
  have away {v : Vertex n} (hu : v ∈ U) : v ∈ D.Xᶜ :=
    Finset.mem_compl.mpr (fun hx ↦ Finset.disjoint_left.mp h.disj hx hu)
  rcases hs with hs|hs
  · obtain ⟨u,h0,h1,hm⟩ := h.matchSpoke
    have h' := (pin_opp.mp (hv.spoke u)).1
    rw [h',D.join_out _ _ (away h1)] at hm
    have hU : u ∈ D.B.full := S2Cut.mem_fullLabels.mpr ⟨away h0,away h1⟩
    exact Bool.false_ne_true ((hs u hU).symm.trans hm)
  · obtain ⟨⟨c,u⟩,hu,hz⟩ := h.hole
    have hn := away hu
    have hr : u ∈ (D.B.row (!c)).set := D.mem_B.mpr (by rwa [Bool.not_not])
    have he := h.split hv c u (.inl hz)
    rw [D.join_out _ _ hn,outer_wt] at hz
    obtain ⟨i,hi|⟨hi,hm⟩⟩ := hs _ _ hr hz
    · have h' := outer_protected h hv i (.inl (by rw [hi]; exact hz))
      rw [hi] at h'
      exact h' (by simpa [swapV] using hu)
    · have h' := outer_protected h hv i (.inr hm)
      rw [Bool.not_not] at hi
      rw [hi] at h'
      exact h' (he.mp hu)

end Chart
end GraphPuzzles.NineHalves
