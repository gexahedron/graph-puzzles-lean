module

public import GraphPuzzles.PfaffianPermutation.WinStatements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Closed walks in a window graph and the gaps of a class

A component map that passes the test `compOK` does not increase along an arc, so it is constant on
a closed walk; the walk therefore lies in one member of `classes`. Nothing about the search that
computes the map is used.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinGraph

open WinSpec

/-! ### Sorting into buckets -/

theorem fold_size (comp : ℕ → ℕ) (l : List ℕ) (b : Array (List ℕ)) :
    (l.foldl (fun b i ↦ b.modify (comp i) (i :: ·)) b).size = b.size := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, Array.size_modify]

/-- The bucket `c` contains its old members and the members of `l` with the number `c`. -/
theorem mem_fold (comp : ℕ → ℕ) (l : List ℕ) (b : Array (List ℕ)) {c i : ℕ} (hc : c < b.size)
    (h : i ∈ b[c] ∨ (i ∈ l ∧ comp i = c)) :
    i ∈ (l.foldl (fun b i ↦ b.modify (comp i) (i :: ·)) b)[c]'(by rwa [fold_size]) := by
  induction l generalizing b with
  | nil => simpa using h
  | cons a l ih =>
    simp only [List.foldl_cons]
    refine ih (b.modify (comp a) (a :: ·)) (by rwa [Array.size_modify]) ?_
    rw [Array.getElem_modify]
    rcases h with h | ⟨h, h'⟩
    · left
      split_ifs
      · exact List.mem_cons_of_mem _ h
      · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        simp only [h', ↓reduceIte, List.mem_cons, true_or]
      · exact .inr ⟨h, h'⟩

/-! ### Classes -/

theorem mem_members {N : ℕ} {alive : Array Bool} {i : ℕ} (h : i < N)
    (h' : alive.getD i false = true) : i ∈ members N alive :=
  List.mem_filter.mpr ⟨List.mem_range.mpr h, h'⟩

/-- The states of a closed walk lie in one class of a component map that passes the test. -/
theorem walk_grouped {G : Graph} {alive : Array Bool} {comp : Array ℕ}
    (hok : compOK G alive comp = true) {p : ℕ} {s : ℕ → ℕ} (hp : 1 ≤ p)
    (hper : ∀ i, s (i + p) = s i) (hlt : ∀ i, s i < G.states.size)
    (hal : ∀ i, alive.getD (s i) false = true)
    (hs : ∀ i, s (i + 1) ∈ G.succ.getD (s i) []) :
    ∃ cls ∈ grouped G alive comp, ∀ i, s i ∈ cls := by
  have hnext : ∀ i, s (i + 1) ∈ G.next alive (s i) := fun i ↦
    List.mem_filter.mpr ⟨hs i, hal _⟩
  have hstep : ∀ i, comp.getD (s i) 0 < G.states.size ∧
      comp.getD (s (i + 1)) 0 ≤ comp.getD (s i) 0 := by
    intro i
    have h := List.all_eq_true.mp hok (s i) (mem_members (hlt i) (hal i))
    rw [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true (h.2 _ (hnext i))⟩
  have hanti : Antitone fun i ↦ comp.getD (s i) 0 := antitone_nat_of_succ_le fun i ↦ (hstep i).2
  have heq : ∀ i, comp.getD (s (i + 1)) 0 = comp.getD (s i) 0 := by
    intro i
    refine le_antisymm (hstep i).2 ?_
    have h := hanti (show i + 1 ≤ i + p by omega)
    simpa only [hper] using h
  have hconst : ∀ i, comp.getD (s i) 0 = comp.getD (s 0) 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [heq, ih]
  have hsz : comp.getD (s 0) 0 < (Array.replicate G.states.size ([] : List ℕ)).size := by
    rw [Array.size_replicate]
    exact (hstep 0).1
  have key : ∀ i, s i ∈ (((members G.states.size alive).filter fun i ↦
      (G.next alive i).any fun j ↦ comp.getD j 0 == comp.getD i 0).foldl
    (fun b i ↦ b.modify (comp.getD i 0) (i :: ·))
    (Array.replicate G.states.size []))[comp.getD (s 0) 0]'(by
      rw [fold_size fun i ↦ comp.getD i 0]; exact hsz) := by
    intro i
    refine mem_fold (fun i ↦ comp.getD i 0) _ _ hsz (.inr ⟨?_, hconst i⟩)
    refine List.mem_filter.mpr ⟨mem_members (hlt i) (hal i), ?_⟩
    exact List.any_eq_true.mpr ⟨_, hnext i, beq_iff_eq.mpr (heq i)⟩
  refine ⟨_, List.mem_filter.mpr ⟨Array.getElem_mem_toList _, ?_⟩, key⟩
  have h0 := List.ne_nil_of_mem (key 0)
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact h0

theorem classesStatement : Win.ClassesStatement := by
  intro G alive p s hp hper hlt hal hs
  unfold classes
  generalize components G.succ alive = comp
  by_cases hok : compOK G alive comp = true
  · simp only [hok, ↓reduceIte]
    exact walk_grouped hok hp hper hlt hal hs
  · simp only [hok]
    exact ⟨_, List.mem_singleton.mpr rfl, fun i ↦ mem_members (hlt i) (hal i)⟩

/-! ### The gaps of a class -/

/-- A fold of unions keeps the bits of the start value and has the bits of every term. -/
theorem testBit_fold {α : Type} (g : α → ℕ) (F : ℕ → α → ℕ) (hF : ∀ a x, F a x = a ||| g x)
    (l : List α) (a b : ℕ) (h : a.testBit b = true ∨ ∃ x ∈ l, (g x).testBit b = true) :
    (l.foldl F a).testBit b = true := by
  induction l generalizing a with
  | nil => simpa using h
  | cons x l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    rw [hF, Nat.testBit_or, Bool.or_eq_true]
    rcases h with h | ⟨y, hy, h⟩
    · exact .inl (.inl h)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl (.inr h)
      · exact .inr ⟨y, hy, h⟩

theorem testBit_one_shift (b : ℕ) : (1 <<< b).testBit b = true := by
  simp [Nat.testBit_shiftLeft]

theorem testBit_gaps (M : ℕ) (c : Conf) (t : ℕ × ℕ) (ht : t ∈ c.types) :
    (c.gaps M).testBit (t.1 / 2) = true ∧ (c.gaps M).testBit (M + t.2 / 2) = true := by
  constructor <;>
  refine testBit_fold (fun t ↦ 1 <<< (t.1 / 2) ||| 1 <<< (M + t.2 / 2)) _
    (fun a x ↦ Nat.or_assoc _ _ _) _ _ _ (.inr ⟨t, ht, ?_⟩) <;>
  rw [Nat.testBit_or, testBit_one_shift]
  · exact Bool.true_or _
  · exact Bool.or_true _

theorem classGapsStatement : Win.ClassGapsStatement := by
  intro M G cls i w t hi hw ht
  have hg : G.states.getD i default = w := by
    rw [Array.getD_eq_getD_getElem?, hw, Option.getD_some]
  have h := testBit_gaps M w.conf t ht
  constructor <;>
  refine testBit_fold (fun i ↦ (G.states.getD i default).conf.gaps M) _
    (fun a x ↦ rfl) _ _ _ (.inr ⟨i, hi, ?_⟩)
  · simp only [hg, h.1]
  · simp only [hg, h.2]

end WinGraph
end PfaffianPermutation
end GraphPuzzles
