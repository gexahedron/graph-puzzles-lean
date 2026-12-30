module

public import GraphPuzzles.NineHalves.Orbits

@[expose] public section

/-! # The mate of an unmatched point

Inside an invariant set where the second pairing has a unique unpaired
point, the component of that point meets exactly one unpaired point of
the first pairing. Their signs agree for every alternating assignment. -/

namespace GraphPuzzles.NineHalves.Pairing

variable {α : Type*} {p q : Pairing α} {x y : α} {z : α → Bool}

theorem Changes.neg (h : p.Changes z) : p.Changes (fun x ↦ !z x) :=
  fun x hx ↦ by simp [h _ hx]

theorem signs_at [Finite α] (p q : Pairing α) (x : α) (b : Bool) :
    ∃ z, p.Changes z ∧ q.Changes z ∧ z x = b := by
  obtain ⟨z,h,k⟩ := p.signs q
  by_cases e : z x = b
  · exact ⟨z,h,k,e⟩
  · exact ⟨_,h.neg,k.neg,by cases he : z x <;> cases b <;> simp_all⟩

variable [DecidableEq α] {S : Finset α}

theorem Changes.flip (h : p.Changes z) (hs : p.Stable S) :
    p.Changes (fun x ↦ if x ∈ S then !z x else z x) := by
  intro x hx
  simp only [hs.mem,h x hx]
  split <;> rfl

theorem signs_two [Fintype α] (p q : Pairing α) (x y : α) (hn : y ∉ p.comp q x)
    (b c : Bool) : ∃ z, p.Changes z ∧ q.Changes z ∧ z x = b ∧ z y = c := by
  obtain ⟨z,h,k,hy⟩ := signs_at p q y c
  by_cases he : z x = b
  · exact ⟨z,h,k,he,hy⟩
  · refine ⟨_, h.flip (p.left q x), k.flip (p.right q x),?_,?_⟩
    · rw [ite_eq_left (p.self q x)]
      cases hx : z x <;> cases b <;> simp_all
    · rwa [ite_eq_right hn]

theorem ends_eq_of_subset {T : Finset α} (p : Pairing α) (h : T ⊆ S) :
    p.ends T = T ∩ p.ends S := by
  ext x
  simp only [mem_ends,Finset.mem_inter]
  exact ⟨fun ⟨hx,hp⟩ ↦ ⟨hx,h hx,hp⟩,fun ⟨hx,_,hp⟩ ↦ ⟨hx,hp⟩⟩

theorem ends_singleton_iff : p.ends S = {x} ↔ x ∈ S ∧ p x = x ∧ ∀ y ∈ S, p y = y → y = x := by
  constructor
  · intro h
    obtain ⟨h0,h1⟩ := mem_ends.mp (show x ∈ p.ends S by simp [h])
    exact ⟨h0,h1,fun v hv he ↦ Finset.mem_singleton.mp
      (h ▸ (mem_ends.mpr ⟨hv,he⟩) : v ∈ ({x} : Finset α))⟩
  · rintro ⟨hx,hf,hu⟩
    ext v
    exact mem_ends.trans ((show (v ∈ S ∧ p v = v) ↔ v = x from
      ⟨fun h ↦ hu _ h.1 h.2,by rintro rfl; exact ⟨hx,hf⟩⟩).trans Finset.mem_singleton.symm)

theorem valSign_inj {a b : Bool} (h : valSign a = valSign b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem sign_eq (hp : p.Stable S) (hq : q.Stable S) (hx : p.ends S = {x})
    (hy : q.ends S = {y}) (a : p.Changes z) (b : q.Changes z) : z x = z y := by
  have he := (a.ends_sum hp).trans (b.ends_sum hq).symm
  rw [hx,hy,Finset.sum_singleton,Finset.sum_singleton] at he
  exact valSign_inj he

variable [Fintype α]

/-- Every component with a single free end of the second kind has
a single free end of the first kind, even when both are the same vertex. -/
theorem mate_exists (p q : Pairing α) (x : α) {v : α}
    (hv : q.ends (p.comp q x) = {v}) : ∃ y, p.ends (p.comp q x) = {y} := by
  have h := at_most_two p q x
  rw [hv, Finset.card_singleton] at h
  apply Finset.card_eq_one.mp
  by_contra hn
  have he := Finset.card_eq_zero.mp (show (p.ends (p.comp q x)).card = 0 by omega)
  obtain ⟨z,hp,hq⟩ := signs p q
  have hs := (hp.ends_sum (p.left q x)).trans (hq.ends_sum (p.right q x)).symm
  rw [he,hv,Finset.sum_empty,Finset.sum_singleton] at hs
  rcases valSign_sign (z v) with h'|h' <;> omega

/-- The data needed to read the other end of the root path. -/
structure Root (p q : Pairing α) (S : Finset α) (x : α) : Prop where
  left : p.Stable S
  right : q.Stable S
  single : q.ends S = {x}

namespace Root

variable (h : Root p q S x)

include h

omit [Fintype α] in
theorem mem : x ∈ S := (ends_singleton_iff.mp h.single).1

omit [Fintype α] in
theorem fixed : q x = x := (ends_singleton_iff.mp h.single).2.1

theorem sub : p.comp q x ⊆ S := least h.left h.right h.mem

theorem only : q.ends (p.comp q x) = {x} := by
  rw [ends_eq_of_subset q h.sub,h.single,Finset.inter_eq_right.mpr
    (Finset.singleton_subset_iff.mpr (p.self q x))]

noncomputable def target : α := (mate_exists p q x h.only).choose

theorem target_eq : p.ends (p.comp q x) = {h.target} :=
  (mate_exists p q x h.only).choose_spec

theorem hit : h.target ∈ p.comp q x := (ends_singleton_iff.mp h.target_eq).1

theorem target_fixed : p h.target = h.target := (ends_singleton_iff.mp h.target_eq).2.1

theorem target_mem : h.target ∈ p.ends S := mem_ends.mpr ⟨h.sub h.hit,h.target_fixed⟩

theorem eq_target (hy : y ∈ p.comp q x) (hf : p y = y) : y = h.target :=
  (ends_singleton_iff.mp h.target_eq).2.2 _ hy hf

theorem zero (hf : p x = x) : x = h.target := h.eq_target (p.self q x) hf

theorem sign (a : p.Changes z) (b : q.Changes z) : z h.target = z x :=
  sign_eq (p.left q x) (p.right q x) h.target_eq h.only a b

end Root
end GraphPuzzles.NineHalves.Pairing
