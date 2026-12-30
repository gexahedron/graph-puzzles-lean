module

public import GraphPuzzles.NineHalves.Sliding

@[expose] public section

/-! # Choosing the signs at the two ends of the second path -/

namespace GraphPuzzles.NineHalves

namespace Pairing

variable {α : Type*} [DecidableEq α]

/-- Separate t and its partner, leaving both as fixed points. -/
def skip (p : Pairing α) (t : α) : Pairing α where
  run v := if v = t ∨ p v = t then v else p v
  inv := by
    intro v
    dsimp
    by_cases h : v = t ∨ p v = t
    · rw [ite_eq_left h,ite_eq_left h]
    · simp [show p v ≠ t from fun e ↦ h (.inr e),show v ≠ t from fun e ↦ h (.inl e)]

theorem skip_eq (p : Pairing α) (t : α) {v : α} (h : v ≠ t) (h' : p v ≠ t) :
    p.skip t v = p v := by simp [skip,h,h']

theorem skip_free (p : Pairing α) (t v : α) :
    p.skip t v = v ↔ p v = v ∨ v = t ∨ v = p t := by
  have he : p v = t ↔ v = p t :=
    ⟨fun h ↦ by rw [← h,back],fun h ↦ by rw [h,back]⟩
  simp only [skip,he]
  split <;> tauto

variable {p q : Pairing α} {S : Finset α} {x a b d : α} [Fintype α]

theorem Root.two_signs (h : p.Root q S x) (he : p.ends S = {a,b,d})
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ht : h.target = a) (u v : Bool) :
    ∃ z, p.Changes z ∧ q.Changes z ∧ z x = u ∧ z a = u ∧ z b = v ∧ z d = !v := by
  have hb : b ∈ p.ends S := by simp [he]
  have hn : b ∉ p.comp q x := fun hm ↦ hab
    (ht.symm.trans (h.eq_target hm (mem_ends.mp hb).2).symm)
  obtain ⟨z,hp,hq,hx,hb⟩ := signs_two p q _ _ hn u v
  have ha := (h.sign hp hq).trans hx
  rw [ht] at ha
  have hs := (hp.ends_sum h.left).trans (hq.ends_sum h.right).symm
  rw [he,h.single,Finset.sum_insert (by simp [hab,had]),Finset.sum_pair hbd,
    Finset.sum_singleton,ha,hx,hb] at hs
  refine ⟨z,hp,hq,hx,ha,hb,?_⟩
  cases v <;> cases hd : z d <;> first | rfl | simp [hd,valSign] at hs

end Pairing

namespace Walk

variable {α : Type*} [DecidableEq α] [Fintype α] {R : Row α} {p : Pairing α}
  {i : ℕ} {a b d : α} {w : Walk R p}

/-- When d is not reached, the sign there can be chosen independently.
The other two labels then have the two displayed signs in some order. -/
theorem avoid (hi : i < R.n) (hv : i % 2 = 0) (he : p.ends R.set = {a,b,d})
    (hn : w.target i ≠ d) (u v : Bool) :
    ∃ z, p.Changes z ∧ (R.along i).Changes z ∧ z (R.get i) = u ∧ z d = v ∧
      ((z a = u ∧ z b = !v) ∨ (z a = !v ∧ z b = u)) := by
  obtain ⟨hab,had,hbd⟩ := w.distinct he
  have h := w.mem hi hv
  simp only [he,Finset.mem_insert,Finset.mem_singleton] at h
  rw [w.reached hi hv] at hn h
  rcases h with ha|hb|hd
  · have he' : p.ends R.set = {a,d,b} := by rw [he]; ext; simp [or_comm]
    obtain ⟨z,hp,hq,hx,ha',hd,hb'⟩ :=
      (w.root hi hv).two_signs he' had hab hbd.symm ha u v
    exact ⟨z,hp,hq,hx,hd,.inl ⟨ha',hb'⟩⟩
  · have he' : p.ends R.set = {b,d,a} := by rw [he]; ext; simp [or_comm,or_left_comm]
    obtain ⟨z,hp,hq,hx,hb',hd,ha'⟩ :=
      (w.root hi hv).two_signs he' hbd hab.symm had.symm hb u v
    exact ⟨z,hp,hq,hx,hd,.inr ⟨ha',hb'⟩⟩
  · contradiction

end Walk
end GraphPuzzles.NineHalves
