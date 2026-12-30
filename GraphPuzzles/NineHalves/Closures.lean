module

public import GraphPuzzles.NineHalves.Rings
public import GraphPuzzles.NineHalves.Clash

@[expose] public section

/-! # Restriction from a replacement to the original shore -/

namespace GraphPuzzles.NineHalves

def cost (x : Cell) : ℕ := if x.wt = 0 then 1 else 0

variable {α : Type*} {m : ℕ}

structure Closure (H : Shore α) (R : Rings α m) (added : Finset (Bool × α)) : Prop where
  bound : ∀ c, (H.row c).n ≤ m
  agree : ∀ c i, i < (H.row c).n → (R.row c).get i = (H.row c).get i
  part : ∀ c v, v ∈ R.set ↔ v ∈ (H.row c).set ∨ (c,v) ∈ added
  disj : ∀ c v, v ∈ (H.row c).set → (c,v) ∉ added

namespace Closure

variable {H : Shore α} {R : Rings α m} {added : Finset (Bool × α)} {w : Board α}

theorem valid (d : Closure H R added) (h : R.Valid w) : H.Valid w := by
  refine ⟨fun c v hv ↦ h.wt _ _ ((d.part c v).mpr (.inl hv)),?_,
    fun v hv ↦ h.spoke _ ((d.part false v).mpr (.inl (H.mem false hv)))⟩
  intro c i hi
  have he := h.adj c i (hi.trans_le (d.bound c))
  rw [d.agree c i (by omega),d.agree c _ hi] at he
  exact he

theorem last (d : Closure H R added) (c : Bool) :
    (R.row c).get ((H.row c).n-1) = (H.row c).tip true :=
  d.agree c _ (by have := H.pos c; omega)

theorem first (d : Closure H R added) (c : Bool) :
    (R.row c).get 0 = (H.row c).tip false := d.agree c _ (H.pos c)

variable [DecidableEq α] [Fintype α]

theorem count (d : Closure H R added) (w : Board α) :
    (R.holes w).card = (H.holes w).card + ∑ v ∈ added, cost (w v.1 v.2) := by
  let T := added.filter fun v ↦ (w v.1 v.2).wt = 0
  have he : R.holes w = H.holes w ∪ T := by
    ext ⟨c,u⟩
    rw [R.mem_holes,Finset.mem_union,Shore.mem_holes,Finset.mem_filter,d.part]
    tauto
  have hd : Disjoint (H.holes w) T := by
    apply Finset.disjoint_left.mpr
    rintro ⟨c,u⟩ h1 h2
    exact d.disj _ _ (Shore.mem_holes.mp h1).1 (Finset.mem_filter.mp h2).1
  rw [he,Finset.card_union_of_disjoint hd]
  unfold T cost
  rw [Finset.card_filter]

theorem blocks (d : Closure H R added) (hw : R.Valid w) (hc : (R.holes w).card = 2)
    {k : ℕ} (hk : ∑ v ∈ added, cost (w v.1 v.2) = k) {Y : Shore α} (h : Clash H Y) :
    ¬Y.Lift (k%2) (invert (H.out w)) := by
  intro hl
  have hx : H.Has (H.holes w).card (H.out w) := ⟨w,d.valid hw,rfl,rfl⟩
  rw [d.count,hk] at hc
  exact h _ _ _ hx.neg hl (by omega)

end Closure
end GraphPuzzles.NineHalves
