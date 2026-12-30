module

public import GraphPuzzles.NineHalves.Ends

@[expose] public section

/-! # The elementary slide

Move the omitted entry from x to y, replacing cy by cx. When the reached
end changes, c was outside the old root component, so the newly inserted
edge can be made alternating. When the reached end stays put, every
component containing another omitted entry stays put as well. -/

namespace GraphPuzzles.NineHalves.Pairing

variable {α : Type*} {p q r : Pairing α} {x c y d : α}

structure Slide (q r : Pairing α) (x c y : α) : Prop where
  old : q c = y
  new : r c = x
  different : c ≠ x
  other : c ≠ y
  same : ∀ v, v ≠ x → v ≠ c → v ≠ y → q v = r v

namespace Slide

variable (s : Slide q r x c y)

include s

theorem rev : Slide r q y c x :=
  ⟨s.new,s.old,s.other,s.different,fun _ a b e ↦ (s.same _ e b a).symm⟩

theorem old' : q y = c := by rw [← s.old,back]

theorem new' : r x = c := by rw [← s.new,back]

theorem shift {A : Finset α} (ha : q.Stable A) (hx : x ∈ A ↔ c ∈ A) (hy : r y = y) :
    r.Stable A := by
  intro v hv
  by_cases a : v = x
  · subst v; exact s.new'.symm ▸ (hx.mp hv)
  by_cases b : v = c
  · subst v; rw [s.new]; exact hx.mpr hv
  by_cases e : v = y
  · subst v; rwa [hy]
  rw [← s.same _ a b e]
  exact ha _ hv

theorem change_sign {z : α → Bool} (h : q.Changes z) (hy : r y = y)
    (hz : z x = !z c) : r.Changes z := by
  intro v hn
  by_cases a : v = x
  · subst v; simp [s.new',hz]
  by_cases b : v = c
  · subst v; rwa [s.new]
  have e : v ≠ y := by rintro rfl; contradiction
  rw [← s.same _ a b e] at hn ⊢
  exact h v hn

variable [Fintype α] [DecidableEq α] {S : Finset α}

/-- If the centre lies in the old root component, the reached end cannot change. -/
theorem inside (h : Root p q S x) (k : Root p r S y) (hc : c ∈ p.comp q x) :
    h.target = k.target := by
  have hr := s.shift (p.right q x) (iff_of_true (p.self q x) hc) k.fixed
  have hy : y ∈ p.comp q x := by rw [← s.old]; exact p.right q x _ hc
  have hsub := least (p.left q x) hr hy
  exact (h.eq_target (hsub k.hit) k.target_fixed).symm

/-- If the reached end is the same and the centre lies outside the old
root component, the new root component contains the entire old one. -/
private theorem absorbs (h : Root p q S x) (k : Root p r S y) (he : h.target = k.target)
    (hc : c ∉ p.comp q x) : x ∈ p.comp r y := by
  have hy : y ∉ p.comp q x := fun hy ↦ hc (s.old' ▸ p.right q x _ hy)
  have ht : h.target ∈ p.comp r y := he.symm ▸ k.hit
  have hx : p.Reach q h.target x := (mem_comp.mp h.hit).symm
  refine hx (fun v ↦ v ∈ p.comp q x ∧ v ∈ p.comp r y)
    (fun _ hv ↦ ⟨p.left q x _ hv.1,p.left r y _ hv.2⟩) ?_ ⟨h.hit,ht⟩ |>.2
  intro v hv
  refine ⟨p.right q x _ hv.1,?_⟩
  by_cases a : v = x
  · rw [a,h.fixed,← a]; exact hv.2
  have b : v ≠ c := fun b ↦ hc (b ▸ hv.1)
  have e : v ≠ y := fun e ↦ hy (e ▸ hv.1)
  rw [s.same v a b e]
  exact p.right r y _ hv.2

theorem centre_out (h : Root p q S x) (k : Root p r S y) (he : h.target = k.target)
    (hd : p d = d) (hne : d ≠ h.target) : c ∉ p.comp q d := by
  intro hc
  have hdc : d ∈ p.comp q c := mem_comp.mpr (mem_comp.mp hc).symm
  have hcx : c ∉ p.comp q x := by
    intro ht
    exact hne (h.eq_target (mem_comp.mpr ((mem_comp.mp ht).trans (mem_comp.mp hdc))) hd)
  have hx := s.absorbs h k he hcx
  have hcy : c ∈ p.comp r y := by rw [← s.new']; exact p.right r y _ hx
  have hq := s.rev.shift (p.right r y) (iff_of_true (p.self r y) hcy) h.fixed
  have hsub := least (p.left r y) hq hcy
  exact hne ((k.eq_target (hsub hdc) hd).trans he.symm)

theorem persists (h : Root p q S x) (k : Root p r S y) (he : h.target = k.target)
    (hd : p d = d) (hne : d ≠ h.target) : p.comp q d = p.comp r d := by
  have aux {a b : Pairing α} {u v : α} (t : Slide a b u c v) (i : Root p a S u)
      (j : Root p b S v) (e : i.target = j.target) (hn : d ≠ i.target) :
      p.comp b d ⊆ p.comp a d := by
    have hu : u ∉ p.comp a d := fun hu ↦ hn
      (i.eq_target (mem_comp.mpr (mem_comp.mp hu).symm) hd)
    have hc := t.centre_out i j e hd hn
    have hb := t.shift (p.right a d) (iff_of_false hu hc) j.fixed
    exact least (p.left a d) hb (p.self a d)
  exact Finset.Subset.antisymm (aux s.rev k h he.symm (he ▸ hne)) (aux s h k he hne)

/-- A fixed centre that is not the first target forces a change. -/
theorem at_fixed (h : Root p q S x) (k : Root p r S y) (hc : p c = c)
    (hn : c ≠ h.target) : h.target ≠ k.target :=
  fun he ↦ s.centre_out h k he hc hn (p.self q c)

/-- At a change choose a positive centre, making both reached ends negative. -/
theorem signs (h : Root p q S x) (k : Root p r S y) (hn : h.target ≠ k.target) :
    ∃ z, p.Changes z ∧ q.Changes z ∧ r.Changes z ∧ z c = true ∧
      z h.target = false ∧ z k.target = false := by
  obtain ⟨z,hp,hq,hx,hc⟩ := signs_two p q x c (fun e ↦ hn (s.inside h k e)) false true
  have hr := s.change_sign hq k.fixed (by simp [hc,hx])
  have hy : z y = false := by
    have hy := hq c (by rw [s.old]; exact Ne.symm s.other)
    rwa [s.old,hc] at hy
  exact ⟨z,hp,hq,hr,hc,(h.sign hp hq).trans hx,(k.sign hp hr).trans hy⟩

end Slide

/-- The remaining arm has positive sign. -/
theorem third_sign [DecidableEq α] {S : Finset α} (hp : p.Stable S) (hq : q.Stable S)
    (he : p.ends S = {x,y,d}) (hxy : x ≠ y) (hxd : x ≠ d) (hyd : y ≠ d)
    (hr : q.ends S = {c}) {z : α → Bool} (a : p.Changes z) (b : q.Changes z)
    (hx : z x = false) (hy : z y = false) : z d = true := by
  have hs := (a.ends_sum hp).trans (b.ends_sum hq).symm
  rw [he,hr,Finset.sum_insert (by simp [hxy,hxd]), Finset.sum_pair hyd, Finset.sum_singleton,
    hx,hy] at hs
  cases h : z d
  · rw [h] at hs
    cases h' : z c <;> simp [h',valSign] at hs
  · rfl

end GraphPuzzles.NineHalves.Pairing
