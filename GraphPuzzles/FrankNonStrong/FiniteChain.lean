module

public import GraphPuzzles.FrankNonStrong.StatementsFinite
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.List.Range

@[expose] public section

/-!
# Lemma 5.11: the blocks of a path `μ ∪ T_j` and the move from `j` to `j + 2`

A slot `(i, d)` is a block `i` with a direction. For the mark `2 j - 1` the block `i` is
`{2 i, 2 i + 1}` if `j ≤ i` and `{2 i - 1, 2 i}` if `i < j`; `d = true` means that it is traversed
from the smaller to the larger element. `Links μ j x L` says that `μ` joins `x` to the first element
of the first slot, the last element of every slot to the first element of the next one, and that
the last element of the last slot is fixed by `μ`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

/-- The smaller element of the block `i` for the mark `2 j - 1`. -/
def lo (j i : ℕ) : ℕ := if j ≤ i then 2 * i else 2 * i - 1

/-- The first element of a slot. -/
def fstS (j : ℕ) (s : ℕ × Bool) : ℕ := if s.2 then lo j s.1 else lo j s.1 + 1

/-- The last element of a slot. -/
def lstS (j : ℕ) (s : ℕ × Bool) : ℕ := if s.2 then lo j s.1 + 1 else lo j s.1

/-- `μ` joins `x`, the slots of `L` in this order, and the hole. -/
def Links (μ : ℕ → ℕ) (j : ℕ) : ℕ → List (ℕ × Bool) → Prop
  | x, [] => μ x = x
  | x, s :: t => μ x = fstS j s ∧ μ (fstS j s) = x ∧ Links μ j (lstS j s) t

/-- The vertices of the path. -/
def verts (j : ℕ) : ℕ → List (ℕ × Bool) → List ℕ
  | x, [] => [x]
  | x, s :: t => x :: fstS j s :: verts j (lstS j s) t

/-- The move past block `j` on slots. -/
def mv (j : ℕ) : List (ℕ × Bool) → List (ℕ × Bool) → List (ℕ × Bool)
  | acc, [] => acc
  | acc, (b, d) :: t => if b = j then acc ++ (b, !d) :: t else mv j ((b, !d) :: acc) t

theorem lo_succ {j i : ℕ} (h : i ≠ j) : lo (j + 1) i = lo j i := by
  unfold lo; split_ifs <;> omega

theorem fstS_succ {j : ℕ} {s : ℕ × Bool} (h : s.1 ≠ j) : fstS (j + 1) s = fstS j s := by
  simp only [fstS, lo_succ h]

theorem lstS_succ {j : ℕ} {s : ℕ × Bool} (h : s.1 ≠ j) : lstS (j + 1) s = lstS j s := by
  simp only [lstS, lo_succ h]

theorem fstS_flip (j b : ℕ) (d : Bool) : fstS j (b, !d) = lstS j (b, d) := by
  cases d <;> simp [fstS, lstS]

theorem lstS_flip (j b : ℕ) (d : Bool) : lstS j (b, !d) = fstS j (b, d) := by
  cases d <;> simp [fstS, lstS]

theorem links_congr_mark {μ : ℕ → ℕ} {j : ℕ} : ∀ (L : List (ℕ × Bool)) (x : ℕ),
    (∀ s ∈ L, s.1 ≠ j) → Links μ j x L → Links μ (j + 1) x L
  | [], _, _, h => h
  | s :: t, x, hj, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have hs := hj s (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [fstS_succ hs]; exact h1
    · rw [fstS_succ hs]; exact h2
    · rw [lstS_succ hs]
      exact links_congr_mark t _ (fun s' hs' ↦ hj s' (by simp [hs'])) h3

/-- **The move.** If block `j` is traversed from `2 j + 1` to `2 j`, the path for the mark `2 j + 1`
is obtained from the path for the mark `2 j - 1` by `mv`. -/
theorem links_mv {μ : ℕ → ℕ} {j : ℕ} (hj : 1 ≤ j) : ∀ (L acc : List (ℕ × Bool)) (x : ℕ),
    (L.map Prod.fst).Nodup → (j, false) ∈ L → Links μ j x L →
    (∀ w T, μ x = w → μ w = x → Links μ (j + 1) (2 * j) T →
      Links μ (j + 1) w (acc ++ (j, true) :: T)) →
    Links μ (j + 1) (2 * j + 1) (mv j acc L)
  | [], _, _, _, h, _, _ => by simp at h
  | (b, d) :: t, acc, x, hn, hm, hl, hacc => by
    obtain ⟨h1, h2, h3⟩ := hl
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hb : b = j
    · subst hb
      have hd : d = false := by
        simp only [List.mem_cons, Prod.mk.injEq, true_and] at hm
        rcases hm with h | h
        · exact h.symm
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hn.1
      subst hd
      have e1 : fstS b (b, false) = 2 * b + 1 := by simp [fstS, lo]
      have e2 : lstS b (b, false) = 2 * b := by simp [lstS, lo]
      rw [e1] at h1 h2
      rw [e2] at h3
      simp only [mv, ↓reduceIte, Bool.not_false]
      refine hacc _ t h1 h2 (links_congr_mark t _ ?_ h3)
      intro s hs h
      exact hn.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hs)
    · simp only [mv, hb, ↓reduceIte]
      have hm' : (j, false) ∈ t := by
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with h | h
        · exact absurd h.1.symm hb
        · exact h
      refine links_mv hj t _ _ hn.2 hm' h3 ?_
      intro w T hw1 hw2 hT
      refine ⟨?_, ?_, ?_⟩
      · rw [fstS_succ (by exact hb), fstS_flip]; exact hw2
      · rw [fstS_succ (by exact hb), fstS_flip]; exact hw1
      · rw [lstS_succ (by exact hb), lstS_flip]
        exact hacc _ T h1 h2 hT

theorem links_move {μ : ℕ → ℕ} {j : ℕ} (hj : 1 ≤ j) {L : List (ℕ × Bool)}
    (hn : (L.map Prod.fst).Nodup) (hm : (j, false) ∈ L) (hl : Links μ j (2 * j - 1) L) :
    Links μ (j + 1) (2 * j + 1) (mv j [] L) := by
  refine links_mv hj L [] _ hn hm hl ?_
  intro w T h1 h2 hT
  have e1 : fstS (j + 1) (j, true) = 2 * j - 1 := by simp [fstS, lo]
  have e2 : lstS (j + 1) (j, true) = 2 * j := by simp [lstS, lo]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact h2
  · rw [e1]; exact h1
  · rw [e2]; exact hT

theorem mv_perm (j : ℕ) : ∀ L acc : List (ℕ × Bool),
    ((mv j acc L).map Prod.fst).Perm (acc.map Prod.fst ++ L.map Prod.fst)
  | [], acc => by simp [mv]
  | (b, d) :: t, acc => by
    by_cases hb : b = j
    · simp [mv, hb]
    · simp only [mv, hb, ↓reduceIte, List.map_cons]
      refine (mv_perm j t _).trans ?_
      simp only [List.map_cons, List.cons_append]
      exact List.perm_middle.symm

theorem mem_mv {j : ℕ} : ∀ {L : List (ℕ × Bool)} (acc : List (ℕ × Bool)),
    (L.map Prod.fst).Nodup → (j, false) ∈ L → (j, true) ∈ mv j acc L
  | [], _, _, h => by simp at h
  | (b, d) :: t, acc, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hb : b = j
    · subst hb
      have hd : d = false := by
        simp only [List.mem_cons, Prod.mk.injEq, true_and] at hm
        rcases hm with h | h
        · exact h.symm
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hn.1
      simp [mv, hd]
    · simp only [mv, hb, ↓reduceIte]
      refine mem_mv _ hn.2 ?_
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with h | h
      · exact absurd h.1.symm hb
      · exact h

/-! ### Uniqueness -/

theorem fstS_inj {j : ℕ} {s t : ℕ × Bool} (hs : 1 ≤ s.1) (ht : 1 ≤ t.1)
    (h : fstS j s = fstS j t) : s = t := by
  obtain ⟨b, d⟩ := s
  obtain ⟨b', d'⟩ := t
  simp only at hs ht
  simp only [fstS, lo] at h
  rw [Prod.mk.injEq]
  cases d <;> cases d' <;> simp at h ⊢ <;> split_ifs at h <;> omega

theorem links_unique {μ : ℕ → ℕ} {j : ℕ} : ∀ (L L' : List (ℕ × Bool)) (x : ℕ),
    L.length = L'.length → (∀ s ∈ L, 1 ≤ s.1) → (∀ s ∈ L', 1 ≤ s.1) →
    Links μ j x L → Links μ j x L' → L = L'
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _ => by simp at h
  | s :: t, s' :: t', x, h, hs, hs', hl, hl' => by
    have e : s = s' := fstS_inj (hs s (by simp)) (hs' s' (by simp)) (hl.1.symm.trans hl'.1)
    subst e
    rw [links_unique t t' _ (by simpa using h) (fun a ha ↦ hs a (by simp [ha]))
      (fun a ha ↦ hs' a (by simp [ha])) hl.2.2 hl'.2.2]

/-- Two maps with the same slots agree on the vertices of the path. -/
theorem links_values {μ μ' : ℕ → ℕ} {j : ℕ} : ∀ (L : List (ℕ × Bool)) (x : ℕ),
    Links μ j x L → Links μ' j x L → ∀ y ∈ verts j x L, μ' y = μ y
  | [], x, h, h', y, hy => by
    simp only [verts, List.mem_singleton] at hy
    subst hy; exact Eq.trans h' (Eq.symm h)
  | s :: t, x, h, h', y, hy => by
    simp only [verts, List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · rw [h.1, h'.1]
    · rw [h.2.1, h'.2.1]
    · exact links_values t _ h.2.2 h'.2.2 y hy

/-! ### The vertices of the path -/

theorem verts_length (j : ℕ) : ∀ (L : List (ℕ × Bool)) (x : ℕ),
    (verts j x L).length = 2 * L.length + 1
  | [], _ => rfl
  | _ :: t, _ => by simp [verts, verts_length j t]; omega

theorem mem_verts {j : ℕ} : ∀ (L : List (ℕ × Bool)) (x y : ℕ),
    y ∈ verts j x L ↔ y = x ∨ ∃ s ∈ L, y = lo j s.1 ∨ y = lo j s.1 + 1
  | [], x, y => by simp [verts]
  | (b, d) :: t, x, y => by
    simp only [verts, List.mem_cons, mem_verts t, exists_eq_or_imp]
    have : (y = fstS j (b, d) ∨ y = lstS j (b, d)) ↔ (y = lo j b ∨ y = lo j b + 1) := by
      cases d <;> simp [fstS, lstS, or_comm]
    rw [← this, or_assoc]

/-- The blocks are `1, …, k`. -/
def Full (k : ℕ) (L : List (ℕ × Bool)) : Prop := (L.map Prod.fst).Perm (List.range' 1 k)

theorem Full.nodup {k : ℕ} {L : List (ℕ × Bool)} (h : Full k L) : (L.map Prod.fst).Nodup :=
  h.nodup_iff.mpr List.nodup_range'

theorem Full.length {k : ℕ} {L : List (ℕ × Bool)} (h : Full k L) : L.length = k := by
  simpa using h.length_eq

theorem Full.mem {k : ℕ} {L : List (ℕ × Bool)} (h : Full k L) {i : ℕ} :
    (∃ s ∈ L, s.1 = i) ↔ 1 ≤ i ∧ i ≤ k := by
  have := h.mem_iff (a := i)
  simp only [List.mem_map, List.mem_range'_1] at this
  rw [this]; omega

theorem Full.pos {k : ℕ} {L : List (ℕ × Bool)} (h : Full k L) : ∀ s ∈ L, 1 ≤ s.1 :=
  fun s hs ↦ (h.mem.mp ⟨s, hs, rfl⟩).1

theorem Full.mv {k : ℕ} {L : List (ℕ × Bool)} (h : Full k L) (j : ℕ) : Full k (mv j [] L) :=
  (mv_perm j L []).trans (by simpa [Full] using h)

theorem Full.mem_verts {k j : ℕ} {L : List (ℕ × Bool)} (h : Full k L) (hj : 1 ≤ j)
    (hjk : j ≤ k + 1) (y : ℕ) :
    y ∈ verts j (2 * j - 1) L ↔ y ∈ Finset.Icc 1 (2 * k + 1) := by
  rw [Finite.mem_verts, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨s, hs, h'⟩)
    · omega
    · have := h.mem.mp ⟨s, hs, rfl⟩
      unfold lo at h'
      split_ifs at h' <;> omega
  · intro hy
    by_cases h0 : y = 2 * j - 1
    · exact Or.inl h0
    · right
      by_cases h1 : 2 * j ≤ y
      · obtain ⟨s, hs, e⟩ := h.mem.mpr (show 1 ≤ y / 2 ∧ y / 2 ≤ k by omega)
        refine ⟨s, hs, ?_⟩
        unfold lo; split_ifs <;> omega
      · obtain ⟨s, hs, e⟩ := h.mem.mpr (show 1 ≤ (y + 1) / 2 ∧ (y + 1) / 2 ≤ k by omega)
        refine ⟨s, hs, ?_⟩
        unfold lo; split_ifs <;> omega

end Finite
end FrankNonStrong
end GraphPuzzles
