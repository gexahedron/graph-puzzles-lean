module

public import GraphPuzzles.NineHalves.ShorePalette

@[expose] public section

/-! # Releasing a marked stub, and marking the stub at a hole -/

namespace GraphPuzzles.NineHalves

namespace Cell

def amend (x : Cell) (i : Slot) (b : Bool) : Cell :=
  match i with
  | .l => { x with l := b }
  | .r => { x with r := b }
  | .s => { x with s := b }

theorem emit_amend (x : Cell) (i : Slot) (b : Bool) : (x.amend i b).emit i = pin x.z b := by
  cases i <;> rfl

theorem emit_other {i j : Slot} (h : i ≠ j) (x : Cell) (b : Bool) :
    (x.amend i b).emit j = x.emit j := by cases i <;> cases j <;> first | rfl | contradiction

theorem wt_amend (x : Cell) (i : Slot) (b : Bool) :
    (x.amend i b).wt + (x.bit i).toNat = x.wt + b.toNat := by
  cases i <;> simp only [amend,wt,bit] <;> omega

theorem zero_bit {x : Cell} (h : x.wt = 0) (i : Slot) : x.bit i = false := by
  cases i <;> simp [wt,bit] at h ⊢ <;> tauto

end Cell

namespace Shore
variable {α : Type*} [DecidableEq α] {H : Shore α} {w : Board α} {a : Pattern}

def edit (H : Shore α) (w : Board α) (i : Stub) (b : Bool) : Board α :=
  fun c u ↦ if H.site i = (c,u) then (w c u).amend (slot i) b else w c u

theorem edit_out (H : Shore α) (w : Board α) (i : Stub) (b : Bool) :
    H.out (H.edit w i b) = Function.update (H.out w) i
      (pin (w (H.site i).1 (H.site i).2).z b) := by
  funext t
  by_cases ht : t = i
  · subst t; simp [out,edit,Cell.emit_amend]
  · have hn : H.site i ≠ H.site t := fun e ↦ ht (H.site_inj e.symm)
    simp [out,edit,ht,hn]

theorem Valid.edit (h : H.Valid w) (i : Stub) (b : Bool)
    (hw : ∀ c v, v ∈ (H.row c).set → (H.edit w i b c v).wt ≤ 1) :
    H.Valid (H.edit w i b) := by
  have he (d : H.Dart) (hd : H.patch.edge d ≠ d) :
      (H.restrict (H.edit w i b) d.1).emit d.2 = (H.restrict w d.1).emit d.2 := by
    have hn : H.free i ≠ d := by
      rintro rfl; exact hd (H.follow_free _)
    simp only [Shore.restrict,Shore.edit,Prod.mk.eta]
    split
    · rename_i hsite
      apply Cell.emit_other
      exact fun he ↦ hn (Prod.ext (Subtype.ext ((H.free_val i).trans hsite)) he)
    · rfl
  refine valid_of_patch (fun d hd ↦ ?_) hw
  have hd' : H.patch.edge (H.patch.edge d) ≠ H.patch.edge d := by
    rw [Pairing.back]; exact Ne.symm hd
  rw [he d hd,he _ hd']
  exact h.restrict d hd

variable [Fintype α]

theorem Full.release (h : H.Full a) (i : Stub) (hi : a i = none) :
    ∃ b, H.Offers 1 (Function.update a i (some b)) := by
  obtain ⟨w,hw,hc,rfl⟩ := h
  let v := H.site i
  have hem : (w v.1 v.2).bit (slot i) = true := by
    simpa [v,out,Cell.emit,pin] using hi
  have wt (c : Bool) (u : α) (hu : u ∈ (H.row c).set) :
      (H.edit w i false c u).wt = if v = (c,u) then 0 else 1 := by
    by_cases h : v = (c,u)
    · have h' := Cell.wt_amend (w v.1 v.2) (slot i) false
      rw [hem,hc _ _ (H.site_mem i)] at h'
      rw [h] at h'
      simp only [edit,show H.site i = (c,u) from h,h,↓reduceIte]
      simp at h'
      exact h'
    · simp [edit,show H.site i ≠ (c,u) from h,h,hc c u hu]
  have atSite (c : Bool) (u : α) (hu : u ∈ (H.row c).set)
      (hz : (H.edit w i false c u).wt = 0) : v = (c,u) := by
    rw [wt c u hu] at hz
    split at hz <;> first | assumption | contradiction
  refine ⟨(w v.1 v.2).z, _,hw.edit i false (fun c u hu ↦ by rw [wt c u hu]; split <;> decide),
    ?_,H.edit_out _ _ _,.inr fun c u hu hz ↦ ⟨i,.inl (atSite c u hu hz)⟩⟩
  have hs : H.holes (H.edit w i false) = {v} := by
    ext ⟨c,u⟩
    rw [mem_holes,Finset.mem_singleton]
    refine ⟨fun h ↦ (atSite c u h.1 h.2).symm,fun he ↦ ?_⟩
    have hm : u ∈ (H.row c).set := by
      have hh : v.2 ∈ (H.row v.1).set := H.site_mem i
      rw [← he] at hh
      exact hh
    exact ⟨hm,by rw [wt c u hm,ite_eq_left he.symm]⟩
  simp [hs]

theorem Valid.cover (h : H.Valid w) (i : Stub) (he : H.holes w = {H.site i}) :
    H.Full (Function.update (H.out w) i none) := by
  have hc : H.Complete (H.edit w i true) := by
    intro c u hu
    have h0 : (w c u).wt = 0 ↔ (c,u) = H.site i := by
      simpa [hu] using (show (c,u) ∈ H.holes w ↔ (c,u) = H.site i by rw [he,Finset.mem_singleton])
    by_cases hs : H.site i = (c,u)
    · have hz := h0.mpr hs.symm
      have h' := Cell.wt_amend (w c u) (slot i) true
      simp [Cell.zero_bit hz,hz] at h'
      simpa [Shore.edit,hs] using h'
    · have hn := mt h0.mp (Ne.symm hs)
      have h1 := h.wt _ _ hu
      simp [Shore.edit,hs]; omega
  exact ⟨_,h.edit i true (fun c u hu ↦ (hc c u hu).le),hc,H.edit_out _ _ _⟩

end Shore
end GraphPuzzles.NineHalves
