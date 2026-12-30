module

public import GraphPuzzles.NineHalves.PairRows
public import GraphPuzzles.NineHalves.Weave
public import GraphPuzzles.NineHalves.Clash

@[expose] public section

/-! # The two guaranteed singleton pairs

Retain every spoke, one end of the odd row and the split stub. All
other retained edges pair consecutive labels. The signs at the two
retained stubs agree by cancellation in these pairings. -/

namespace GraphPuzzles.NineHalves

namespace Pairing

variable {α : Type*} [DecidableEq α] {p : Pairing α} {S : Finset α} {u : α}

theorem Stable.add (h : p.Stable S) (hu : p u = u) : p.Stable (insert u S) := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rw [hu]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (h v hv)

theorem ends_add (hu : p u = u) (S : Finset α) :
    p.ends (insert u S) = insert u (p.ends S) := by
  ext v
  by_cases h : v = u <;> simp [h,hu]

end Pairing

namespace Shore
variable {α : Type*} [DecidableEq α] [Fintype α] (H : Shore α)

theorem base (e : Bool) : H.Pair (rim false e) 4 := by
  let R := H.row false
  let S := H.row true
  let A := R.along (R.side e)
  let B := S.along S.n
  have hn : R.n % 2 = 1 := H.parity false
  have hm : S.n % 2 = 0 := H.parity true
  have ha : A.Stable R.set := (R.picked _).stable
  have hb : B.Stable S.set := (S.picked _).stable
  have he : A.ends R.set = {R.tip e} := Row.odd_ends hn e
  have hf : B.ends S.set = ∅ := by
    ext v
    rw [Pairing.mem_ends]
    exact iff_of_false (fun h ↦ Row.even_no_fixed hm v h.1 h.2) (Finset.notMem_empty _)
  obtain ⟨z,hA,hB,hz⟩ := Pairing.signs_at A B (R.tip e) true
  let g (c : Bool) (v : α) := if c then !z v else z v
  have ht : g H.J H.t = true := by
    have hl := H.long
    have hs := H.short
    cases hj : H.J <;> rw [hj] at hl hs
    · have hset : R.set = insert H.t S.set := by
        change (H.row false).set = insert _ (H.row true).set
        rw [hl,show (H.row true).set = H.full from hs]
      have hbt : B H.t = H.t := (S.picked _).outside (by
        change H.t ∉ (H.row true).set
        rw [show (H.row true).set = H.full from hs]; exact H.split)
      have hh := hA.ends_sum ha
      rw [he,Finset.sum_singleton,hz,hset,← hB.ends_sum (hb.add hbt),Pairing.ends_add hbt,
        hf] at hh
      simp at hh
      exact (Pairing.valSign_inj hh).symm
    · have hset : S.set = insert H.t R.set := by
        change (H.row true).set = insert _ (H.row false).set
        rw [hl,show (H.row false).set = H.full from hs]
      have hat : A H.t = H.t := (R.picked _).outside (by
        change H.t ∉ (H.row false).set
        rw [show (H.row false).set = H.full from hs]; exact H.split)
      have hh := hB.ends_sum hb
      rw [hf,Finset.sum_empty,hset,← hA.ends_sum (ha.add hat),Pairing.ends_add hat,
        he,Finset.sum_pair (Ne.symm (H.tip_ne false e)),hz] at hh
      cases h : z H.t <;> simp [g,h,valSign] at hh ⊢
  let b (c f : Bool) := if c then true else decide (f ≠ e)
  have h : H.Plan g (fun _ _ ↦ 1) b (fun _ ↦ false) := by
    constructor
    · intro c; cases c
      · exact Row.odd_end (z:=z) hn e (fun _ h ↦ (R.picked _).signs hA h)
      · exact (Row.even_all (z:=z) hm (H.pos true) (fun _ h ↦ (S.picked _).signs hB h)).neg
    · intro u _ _; simp [g]
  have hw := h.full (by intros; rfl)
  have hout : H.face g b (fun _ ↦ false) = two (rim false e) 4 := by
    funext t
    induction t using by_stub with
    | hs => simp [face,ht,two,pin]
    | h c f =>
      cases c
      · change z ((H.row false).tip e) = true at hz
        by_cases h : f = e <;> simp [face,b,g,two,rim_eq,pin,h,hz,rim_ne]
      · simp [face,b,two,rim_eq,pin,rim_ne]
  rw [hout] at hw
  exact hw.two_pair (rim_ne _ _)

theorem base04 : H.Pair 0 4 := H.base false
theorem base14 : H.Pair 1 4 := H.base true
theorem base24 : H.P 2 4 := H.base true
theorem base34 : H.P 3 4 := H.base false

end Shore
end GraphPuzzles.NineHalves
