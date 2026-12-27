module

public import GraphPuzzles.RemovableCircuits.RootedDefs
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Admissible trees

Ordered rooted trees with a bit at every internal node encode two orders of their leaves.  We use
binary trees and read them up to flattening: internal nodes of equal bit that are joined by an
edge form one node of the flattened tree.  `HasLeaf sg k t` says that `t`, flattened into a node of
bit `k`, supplies a leaf child of sign `k`; `Sub sg k t` says that every flattened node inside `t`
has a matching leaf child, except the one that is flattened into the parent, of bit `k`.
Admissibility is `Sub sg false`: the only possible exception is the tree root of bit zero.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Tree

/-- Binary trees with labelled leaves and a bit at every internal node. -/
inductive T (α : Type) where
  | leaf : α → T α
  | node : Bool → T α → T α → T α

namespace T

variable {α β : Type}

/-- The first reading. -/
def rP : T α → List α
  | leaf a => [a]
  | node _ l r => l.rP ++ r.rP

/-- The second reading: the children are visited in reverse order at nodes of bit one. -/
def rQ : T α → List α
  | leaf a => [a]
  | node false l r => l.rQ ++ r.rQ
  | node true l r => r.rQ ++ l.rQ

/-- Complement all internal bits. -/
def comp : T α → T α
  | leaf a => leaf a
  | node k l r => node (!k) l.comp r.comp

/-- Replace the leaves by trees. -/
def bind (t : T α) (σ : α → T β) : T β :=
  match t with
  | leaf a => σ a
  | node k l r => node k (l.bind σ) (r.bind σ)

/-- After flattening into a node of bit `k`, the tree supplies a leaf child of sign `k`. -/
def HasLeaf (sg : α → Bool) (k : Bool) : T α → Prop
  | leaf a => sg a = k
  | node k' l r => k' = k ∧ (l.HasLeaf sg k ∨ r.HasLeaf sg k)

/-- Every flattened node of the tree has a matching leaf child, except possibly the one that is
flattened into the parent of bit `k`. -/
def Sub (sg : α → Bool) (k : Bool) : T α → Prop
  | leaf _ => True
  | node k' l r => (k' = k ∨ (node k' l r).HasLeaf sg k') ∧ l.Sub sg k' ∧ r.Sub sg k'

/-- Every flattened node has a leaf child of its sign, except possibly a root of bit zero. -/
def Admissible (sg : α → Bool) (t : T α) : Prop := t.Sub sg false

/-- All internal bits are `k`. -/
def Mono (k : Bool) : T α → Prop
  | leaf _ => True
  | node k' l r => k' = k ∧ l.Mono k ∧ r.Mono k

theorem mem_rQ (t : T α) (x : α) : x ∈ t.rQ ↔ x ∈ t.rP := by
  induction t with
  | leaf a => rfl
  | node k l r hl hr => cases k <;> simp [rP, rQ, hl, hr, or_comm]

theorem rP_ne_nil (t : T α) : ∃ x, x ∈ t.rP := by
  induction t with
  | leaf a => exact ⟨a, by simp [rP]⟩
  | node k l r hl hr => obtain ⟨x, hx⟩ := hl; exact ⟨x, by simp [rP, hx]⟩

theorem comp_rP (t : T α) : t.comp.rP = t.rP := by
  induction t with
  | leaf a => rfl
  | node k l r hl hr => simp [comp, rP, hl, hr]

theorem comp_rQ (t : T α) : t.comp.rQ = t.rQ.reverse := by
  induction t with
  | leaf a => rfl
  | node k l r hl hr => cases k <;> simp [comp, rQ, hl, hr]

theorem comp_hasLeaf (sg : α → Bool) (k : Bool) (t : T α) (h : t.HasLeaf (fun a ↦ !sg a) k) :
    t.comp.HasLeaf sg (!k) := by
  induction t with
  | leaf a => simp only [HasLeaf, comp] at h ⊢; simp [← h]
  | node k' l r hl hr =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1], h2.imp hl hr⟩

theorem comp_sub (sg : α → Bool) (k : Bool) (t : T α) (h : t.Sub (fun a ↦ !sg a) k) :
    t.comp.Sub sg (!k) := by
  induction t generalizing k with
  | leaf a => trivial
  | node k' l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1.imp (fun h ↦ by rw [h]) (comp_hasLeaf sg k' (node k' l r)), hl _ h2, hr _ h3⟩

theorem bind_rP (t : T α) (σ : α → T β) : (t.bind σ).rP = t.rP.flatMap fun a ↦ (σ a).rP := by
  induction t with
  | leaf a => simp [bind, rP]
  | node k l r hl hr => simp [bind, rP, hl, hr]

/-- The second reading of a tree with substituted leaves. -/
theorem bind_rQ (t : T α) (σ : α → T β) : (t.bind σ).rQ = t.rQ.flatMap fun a ↦ (σ a).rQ := by
  induction t with
  | leaf a => simp [bind, rQ]
  | node k l r hl hr => cases k <;> simp [bind, rQ, hl, hr]

theorem bind_hasLeaf {sg : α → Bool} {sg' : β → Bool} (σ : α → T β)
    (h1 : ∀ a, (σ a).HasLeaf sg' (sg a)) (k : Bool) (t : T α) (h : t.HasLeaf sg k) :
    (t.bind σ).HasLeaf sg' k := by
  induction t with
  | leaf a => have := h1 a; rw [show sg a = k from h] at this; exact this
  | node k' l r hl hr => exact ⟨h.1, h.2.imp hl hr⟩

theorem bind_sub {sg : α → Bool} {sg' : β → Bool} (σ : α → T β)
    (h1 : ∀ a, (σ a).HasLeaf sg' (sg a)) (h2 : ∀ a k, (σ a).Sub sg' k) (k : Bool) (t : T α)
    (h : t.Sub sg k) : (t.bind σ).Sub sg' k := by
  induction t generalizing k with
  | leaf a => exact h2 a k
  | node k' l r hl hr =>
    exact ⟨h.1.imp id (bind_hasLeaf σ h1 k' (node k' l r)), hl _ h.2.1, hr _ h.2.2⟩

/-- Two consecutive leaves in both readings, one of which has the sign equal to their inversion
bit. -/
def Digon (sg : α → Bool) (t : T α) : Prop :=
  ∃ A x y B C D, t.rP = A ++ x :: y :: B ∧
    ((t.rQ = C ++ x :: y :: D ∧ (sg x = false ∨ sg y = false)) ∨
      (t.rQ = C ++ y :: x :: D ∧ (sg x = true ∨ sg y = true)))

theorem Digon.left {sg : α → Bool} {l : T α} (h : l.Digon sg) (k : Bool) (r : T α) :
    (node k l r).Digon sg := by
  obtain ⟨A, x, y, B, C, D, h1, h2⟩ := h
  cases k
  · exact ⟨A, x, y, B ++ r.rP, C, D ++ r.rQ, by simp [rP, h1],
      h2.imp (fun h ↦ ⟨by simp [rQ, h.1], h.2⟩) (fun h ↦ ⟨by simp [rQ, h.1], h.2⟩)⟩
  · exact ⟨A, x, y, B ++ r.rP, r.rQ ++ C, D, by simp [rP, h1],
      h2.imp (fun h ↦ ⟨by simp [rQ, h.1], h.2⟩) (fun h ↦ ⟨by simp [rQ, h.1], h.2⟩)⟩

theorem Digon.right {sg : α → Bool} {r : T α} (h : r.Digon sg) (k : Bool) (l : T α) :
    (node k l r).Digon sg := by
  obtain ⟨A, x, y, B, C, D, h1, h2⟩ := h
  cases k
  · exact ⟨l.rP ++ A, x, y, B, l.rQ ++ C, D, by simp [rP, h1],
      h2.imp (fun h ↦ ⟨by simp [rQ, h.1], h.2⟩) (fun h ↦ ⟨by simp [rQ, h.1], h.2⟩)⟩
  · exact ⟨l.rP ++ A, x, y, B, C, D ++ l.rQ, by simp [rP, h1],
      h2.imp (fun h ↦ ⟨by simp [rQ, h.1], h.2⟩) (fun h ↦ ⟨by simp [rQ, h.1], h.2⟩)⟩

theorem Mono.rQ_false {t : T α} (h : t.Mono false) : t.rQ = t.rP := by
  induction t with
  | leaf a => rfl
  | node k l r hl hr => obtain ⟨rfl, h1, h2⟩ := h; simp [rP, rQ, hl h1, hr h2]

theorem Mono.rQ_true {t : T α} (h : t.Mono true) : t.rQ = t.rP.reverse := by
  induction t with
  | leaf a => rfl
  | node k l r hl hr => obtain ⟨rfl, h1, h2⟩ := h; simp [rP, rQ, hl h1, hr h2]

theorem HasLeaf.exists_mem {sg : α → Bool} {k : Bool} {t : T α} (h : t.HasLeaf sg k) :
    ∃ x ∈ t.rP, sg x = k := by
  induction t with
  | leaf a => exact ⟨a, by simp [rP], h⟩
  | node k' l r hl hr =>
    rcases h.2 with h | h
    · obtain ⟨x, h1, h2⟩ := hl h; exact ⟨x, by simp [rP, h1], h2⟩
    · obtain ⟨x, h1, h2⟩ := hr h; exact ⟨x, by simp [rP, h1], h2⟩

/-- A flattened node all of whose children are leaves, one of them matching, has a digon. -/
theorem Mono.digon {sg : α → Bool} {k : Bool} {t : T α} (h : t.Mono k)
    (hx : ∃ x ∈ t.rP, sg x = k) (h2 : 2 ≤ t.rP.length) : t.Digon sg := by
  obtain ⟨x, hx, hs⟩ := hx
  have key : ∃ A u v B, t.rP = A ++ u :: v :: B ∧ (sg u = k ∨ sg v = k) := by
    obtain ⟨A, B, e⟩ := List.append_of_mem hx
    rcases B with _ | ⟨y, B⟩
    · rcases List.eq_nil_or_concat A with rfl | ⟨A, z, rfl⟩
      · rw [e] at h2; simp at h2
      · exact ⟨A, z, x, [], by simp [e], Or.inr hs⟩
    · exact ⟨A, x, y, B, e, Or.inl hs⟩
  obtain ⟨A, u, v, B, e, h3⟩ := key
  cases k
  · exact ⟨A, u, v, B, A, B, e, Or.inl ⟨by rw [h.rQ_false, e], h3⟩⟩
  · exact ⟨A, u, v, B, B.reverse, A.reverse, e, Or.inr ⟨by rw [h.rQ_true, e]; simp, h3⟩⟩

/-- A deepest internal node with a matching leaf gives a digon, so without digons only the
exceptional root remains. -/
theorem Sub.mono_or_digon {sg : α → Bool} {k : Bool} {t : T α} (h : t.Sub sg k) :
    t.Mono k ∨ t.Digon sg := by
  induction t generalizing k with
  | leaf a => exact Or.inl trivial
  | node k' l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := h
    rcases hl h2 with h2 | h2
    · rcases hr h3 with h3 | h3
      · rcases h1 with rfl | h1
        · exact Or.inl ⟨rfl, h2, h3⟩
        · refine Or.inr (Mono.digon (k := k') ⟨rfl, h2, h3⟩ h1.exists_mem ?_)
          obtain ⟨x, hx⟩ := rP_ne_nil l
          obtain ⟨y, hy⟩ := rP_ne_nil r
          have := List.length_pos_of_mem hx
          have := List.length_pos_of_mem hy
          simp only [rP, List.length_append]; omega
      · exact Or.inr (h3.right _ _)
    · exact Or.inr (h2.left _ _)

end T

end Tree
end RemovableCircuits
end GraphPuzzles
