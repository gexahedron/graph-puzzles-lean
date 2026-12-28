module

public import GraphPuzzles.PfaffianPermutation.RecStatements
public import GraphPuzzles.PfaffianPermutation.WinSuppSign

@[expose] public section

/-!
# The naming of copies: lists of slots in the cyclic order of a row

A list of slots is `Cut r` if it stands in the order of the row read from the slot `r`. Rotating
such a list gives a list in the order of the row read from its first member, and reversing the row
and the list gives such a list again. The last part has the facts on `readsAs` and `pointsIn`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecCopy

open BergeFulkersonPermutation WinSpec
open Win (Describes bits rowList)

variable {n : ℕ}

/-- The list stands in the order of the row read from the slot `r`. -/
def Cut (r : Fin n) (l : List (Fin n)) : Prop := l.Pairwise fun a b ↦ off r a < off r b

theorem off_shift (r x y : Fin n) : off x y =
    if off r x ≤ off r y then off r y - off r x else off r y + n - off r x := by
  have := r.isLt
  have := x.isLt
  have := y.isLt
  simp only [Fifteen.off_eq]
  split_ifs <;> omega

theorem off_rev (x y : Fin n) : off x.rev y.rev = off y x := by
  have := x.isLt
  have := y.isLt
  simp only [Fifteen.off_eq, Fin.val_rev]
  split_ifs <;> omega

theorem cut_append {r x : Fin n} {u t : List (Fin n)} (h : Cut r (u ++ x :: t)) :
    Cut x (x :: t ++ u) := by
  obtain ⟨hu, hv, huv⟩ := List.pairwise_append.1 h
  have hx : ∀ a ∈ x :: t, off r x ≤ off r a := by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_rfl
    · exact ((List.pairwise_cons.1 hv).1 a ha).le
  have hxn := Fifteen.off_lt r x
  refine List.pairwise_append.2 ⟨hv.imp_of_mem fun {a b} ha hb hab ↦ ?_,
    hu.imp_of_mem fun {a b} ha hb hab ↦ ?_, fun a ha b hb ↦ ?_⟩
  · have := hx a ha
    have := hx b hb
    rw [off_shift r x a, off_shift r x b]
    split_ifs
    omega
  · have := huv a ha x List.mem_cons_self
    have := huv b hb x List.mem_cons_self
    rw [off_shift r x a, off_shift r x b]
    split_ifs <;> omega
  · have := hx a ha
    have := huv b hb x List.mem_cons_self
    have := Fifteen.off_lt r a
    rw [off_shift r x a, off_shift r x b]
    split_ifs <;> omega

/-- A rotated list, given by its values, is in the order of the row read from its first member. -/
theorem strictMono_rotate {m : ℕ} {r : Fin n} {u v : List (Fin n)} (h : Cut r (u ++ v))
    (F : Fin (m + 1) → Fin n) (e : v ++ u = List.ofFn F) :
    StrictMono fun j ↦ off (F 0) (F j) := by
  have key : Cut (F 0) (List.ofFn F) := by
    rw [List.ofFn_succ] at e ⊢
    cases v with
    | nil =>
      rw [List.nil_append] at e
      rw [List.append_nil, e] at h
      simpa using cut_append (u := []) h
    | cons x t =>
      have hx : x = F 0 := (List.cons.inj e).1
      rw [← e, ← hx]
      exact cut_append h
  exact fun i j hij ↦ List.pairwise_ofFn.1 key hij

/-- Reversing the row and the list. -/
theorem cut_reverse {r : Fin n} {l : List (Fin n)} (h : Cut r l) :
    ∃ r', Cut r' (l.reverse.map Fin.rev) := by
  have h' : l.reverse.Pairwise fun a b ↦ off r b < off r a := List.pairwise_reverse.2 h
  generalize l.reverse = L at h' ⊢
  cases L with
  | nil => exact ⟨r, List.Pairwise.nil⟩
  | cons x t =>
    refine ⟨x.rev, List.pairwise_map.2 (h'.imp_of_mem fun {a b} ha hb hab ↦ ?_)⟩
    have hx : ∀ a ∈ x :: t, off r a ≤ off r x := by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_rfl
      · exact ((List.pairwise_cons.1 h').1 a ha).le
    have := hx a ha
    have := hx b hb
    rw [off_rev, off_rev, off_shift r a x, off_shift r b x]
    split_ifs
    omega

/-! ### Lists of the specification -/

theorem readsAs_eq (names : List ℕ) (Q M : List ℕ) (h : readsAs names Q M = true) :
    M = Q.map fun j ↦ names.getD j 0 := by
  induction Q generalizing M with
  | nil => cases M with
    | nil => rfl
    | cons y M => simp [readsAs] at h
  | cons j Q ih => cases M with
    | nil => simp [readsAs] at h
    | cons y M =>
      simp only [readsAs, Bool.and_eq_true, beq_iff_eq] at h
      rw [List.map_cons, h.1, ← ih M h.2]

theorem eq_ofFn {m : ℕ} (l : List ℕ) (h : l.length = m + 1) :
    l = List.ofFn fun j : Fin (m + 1) ↦ l.getD j.val 0 := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 ↦ ?_
  rw [List.getElem_ofFn]
  simp [h1]

theorem mem_rotate {k p : ℕ} {l : List ℕ} : p ∈ rotate k l ↔ p ∈ l := by
  rw [rotate, List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]

theorem nodup_rotate {k : ℕ} {l : List ℕ} (h : l.Nodup) : (rotate k l).Nodup := by
  rw [rotate, List.nodup_append_comm, List.take_append_drop]
  exact h

/-- The values of a rotated list. -/
theorem strictMono_of_rotate {m k : ℕ} {r : Fin n} {l : List ℕ} {g : ℕ → Fin n}
    (h : Cut r (l.map g)) (F : Fin (m + 1) → ℕ) (e : rotate k l = List.ofFn F) :
    StrictMono fun j ↦ off (g (F 0)) (g (F j)) := by
  refine strictMono_rotate (u := (l.take k).map g) (v := (l.drop k).map g) (r := r) ?_
    (fun j ↦ g (F j)) ?_
  · rwa [← List.map_append, List.take_append_drop]
  · rw [← List.map_append, ← rotate, e, List.map_ofFn]
    rfl

variable {r : Fin n} {s : ℕ → Fin n} {K : ℕ} {L : List Slot}

theorem mem_pointsIn (h : Describes r s K L) (S p : ℕ) : p ∈ pointsIn S L ↔ p ∈ bits K S := by
  rw [WinSupp.pointsIn_eq, ← WinSupp.toFinset_points h, List.mem_toFinset]

theorem nodup_pointsIn (h : Describes r s K L) (S : ℕ) : (pointsIn S L).Nodup := by
  rw [WinSupp.pointsIn_eq]
  exact (WinSupp.desc_nodup h).sublist (List.filter_sublist.map _)

theorem cut_pointsIn (h : Describes r s K L) (S : ℕ) : Cut r ((pointsIn S L).map s) := by
  rw [WinSupp.pointsIn_eq, Cut, List.pairwise_map, List.pairwise_map]
  exact h.sorted.sublist List.filter_sublist

theorem cut_orient {l : List ℕ} {s : ℕ → Fin n} (rev : Bool) (h : Cut r (l.map s)) :
    ∃ r', Cut r' ((orient rev l).map fun p ↦ if rev then (s p).rev else s p) := by
  cases rev with
  | false => exact ⟨r, h⟩
  | true =>
    obtain ⟨r', h'⟩ := cut_reverse h
    refine ⟨r', ?_⟩
    rw [← List.map_reverse, List.map_map] at h'
    exact h'

theorem mem_orient {rev : Bool} {p : ℕ} {l : List ℕ} : p ∈ orient rev l ↔ p ∈ l := by
  cases rev <;> simp [orient]

theorem nodup_orient {rev : Bool} {l : List ℕ} (h : l.Nodup) : (orient rev l).Nodup := by
  cases rev
  · exact h
  · exact List.nodup_reverse.2 h

end RecCopy
end PfaffianPermutation
end GraphPuzzles
