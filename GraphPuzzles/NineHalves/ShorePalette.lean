module

public import GraphPuzzles.NineHalves.Darts
public import GraphPuzzles.NineHalves.Switch

@[expose] public section

/-! # The palette rules on the two physical rows -/

namespace GraphPuzzles.NineHalves.Shore

variable {α : Type*} [DecidableEq α] {H : Shore α} {w : Board α} {a : Pattern}
  {i j l : Stub}

def restrict (H : Shore α) (w : Board α) (v : H.Node) : Cell := w v.val.1 v.val.2

theorem Valid.restrict (h : H.Valid w) : H.patch.Valid (H.restrict w) := by
  change ∀ d : H.Dart, H.follow d ≠ d → (H.restrict w d.1).emit d.2 =
    opp ((H.restrict w (H.follow d).1).emit (H.follow d).2)
  intro d
  induction d using H.cases_dart with
  | free i => exact fun hn ↦ (hn (H.follow_free _)).elim
  | right c i hi =>
    intro _
    have hi' : i < (H.row c).n := by omega
    rw [H.follow_r hi]
    simp only [Shore.restrict,H.spot_val hi,H.spot_val hi']
    exact h.row c i hi
  | left c i hi =>
    intro _
    have hi' : i < (H.row c).n := by omega
    rw [H.follow_l hi]
    simp only [Shore.restrict,H.spot_val hi,H.spot_val hi']
    exact opp_swap (h.row c i hi)
  | spoke c u hu =>
    intro _
    rw [H.follow_s _ hu]
    simp only [Shore.restrict,H.node_val (H.mem c hu),H.node_val (H.mem (!c) hu)]
    cases c
    · exact h.spoke _ hu
    · exact opp_swap (h.spoke _ hu)

theorem restrict_out : H.patch.out (H.restrict w) = H.out w := by
  funext t
  change (H.restrict w (H.free t).1).emit (H.free t).2 = _
  simp [restrict,out]

theorem Full.patch (h : H.Full a) : H.patch.Full a := by
  obtain ⟨w,hw,hc,rfl⟩ := h
  exact ⟨_,hw.restrict,fun v ↦ hc v.val.1 v.val.2 v.property,restrict_out⟩

theorem valid_of_patch (hx : H.patch.Valid (H.restrict w))
    (hw : ∀ c v, v ∈ (H.row c).set → (w c v).wt ≤ 1) : H.Valid w := by
  let x := H.restrict w
  refine ⟨hw,?_,?_⟩
  · intro c i hi
    have hh := hx (H.spot c i,.r) (by change H.follow (H.spot c i,.r) ≠ _; simp [H.follow_r hi])
    change (x (H.spot c i)).right = opp
      ((x (H.follow (H.spot c i,.r)).1).emit (H.follow (H.spot c i,.r)).2) at hh
    rw [H.follow_r hi] at hh
    have hi' : i < (H.row c).n := by omega
    simp only [x,Shore.restrict,H.spot_val hi,H.spot_val hi'] at hh
    exact hh
  · intro u hu
    have hh := hx (H.node false u,.s)
      (by change H.follow (H.node false u,.s) ≠ _; rw [H.follow_s _ hu]; exact H.spoke_different _ hu)
    change (x (H.node false u)).spoke = opp
      ((x (H.follow (H.node false u,.s)).1).emit (H.follow (H.node false u,.s)).2) at hh
    rw [H.follow_s _ hu] at hh
    simp only [x,Shore.restrict,H.node_val (H.mem false hu),Bool.not_false,
      H.node_val (H.mem true hu)] at hh
    exact hh

theorem of_patch (h : H.patch.Full a) : H.Full a := by
  obtain ⟨x,hx,hc,rfl⟩ := h
  let w : Board α := fun c u ↦ x (H.node c u)
  have he : H.restrict w = x := by
    funext v
    exact congrArg x (H.node_id v)
  have hw : H.Complete w := fun c v _ ↦ hc (H.node c v)
  exact ⟨w,valid_of_patch (by rw [he]; exact hx) (fun c v hv ↦ (hw c v hv).le),
    hw,by rw [← restrict_out,he]⟩

def Pair (H : Shore α) (i j : Stub) := H.patch.Palette i j

theorem Pair.ne (h : H.Pair i j) : i ≠ j := Patch.Palette.ne h
theorem Pair.symm (h : H.Pair i j) : H.Pair j i := Patch.Palette.symm h

variable [Fintype α]

theorem Pair.two (h : H.Pair i j) : H.Full (two i j) :=
  of_patch (Patch.Palette.two_full h)

theorem Pair.choose (h : H.Pair i j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ H.Pair i k ∧ ∀ l, l ≠ i → l ≠ j → l ≠ k → H.Full (four i l) := by
  obtain ⟨k,hi,hj,hk,hl⟩ := Patch.Palette.four_full h
  exact ⟨k,hi,hj,hk,fun l a b c ↦ of_patch (hl l a b c)⟩

theorem Full.two_pair (h : H.Full (two i j)) (he : i ≠ j) : H.Pair i j :=
  h.patch.two_pair he

theorem Full.four_pair (h : H.Full (four i l)) (he : l ≠ i) :
    ∃ j k, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ H.Pair i j ∧ H.Pair i k :=
  h.patch.four_pair he

end GraphPuzzles.NineHalves.Shore
