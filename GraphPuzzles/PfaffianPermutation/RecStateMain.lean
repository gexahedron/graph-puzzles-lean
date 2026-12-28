module

public import GraphPuzzles.PfaffianPermutation.RecStatements
public import GraphPuzzles.PfaffianPermutation.WinReadMain
public import GraphPuzzles.PfaffianPermutation.WinExtMain
public import GraphPuzzles.PfaffianPermutation.WinGraphClasses

@[expose] public section

/-!
# The states along an outside circuit

Section 9 of *Graph Puzzles IV.8*. The windows along an outside circuit join cyclic states
(`cyclicStatement`), and the data of its states are ranked by the position of the middle label on a
row in a direction (`rankedStatement`), as the proof of Lemma 9.1 needs.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecState

open RemovableCircuits BergeFulkersonPermutation WinSpec Rec
open Win (Anchored rowB Occurs WinOccurs RowOccurs CodeAt)

/-! ### Cyclic states -/

theorem fold_getD (l : List ℕ) (s : Array Bool) {i : ℕ} (hi : i < s.size)
    (h : s.getD i false = true ∨ i ∈ l) :
    (l.foldl (fun s i ↦ s.setIfInBounds i true) s).getD i false = true := by
  induction l generalizing s with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.foldl_cons]
    refine ih _ (by rwa [Array.size_setIfInBounds]) ?_
    by_cases ha : a = i
    · subst ha
      left
      simp [Array.getD_eq_getD_getElem?, hi]
    · rcases h with h | h
      · left
        rw [Array.getD_eq_getD_getElem?] at h ⊢
        rwa [Array.getElem?_setIfInBounds_ne ha]
      · exact .inr ((List.mem_cons.mp h).resolve_left (Ne.symm ha))

/-- The members of the list belong to the set. -/
theorem setOf_getD {N : ℕ} {l : List ℕ} {i : ℕ} (hi : i < N) (h : i ∈ l) :
    (setOf N l).getD i false = true :=
  fold_getD l _ (by rwa [Array.size_replicate]) (.inr h)

/-- **Cyclic states.** -/
theorem cyclicStatement : CyclicStatement := by
  intro G W p w hok hp hW hper hnext
  have key : ∀ i, G.states[G.idx (w i).front]? = some (w i).front ∧
      G.idx (w (i + 1)).front ∈ G.succ.getD (G.idx (w i).front) [] := by
    intro i
    have h := List.all_eq_true.mp hok (w i) (hW i)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.1.1, hnext i ▸ h.2⟩
  have hlt : ∀ i, G.idx (w i).front < G.states.size := fun i ↦
    (Array.getElem?_eq_some_iff.mp (key i).1).1
  obtain ⟨cls, hc, hcls⟩ := WinGraph.classesStatement G G.all p (fun i ↦ G.idx (w i).front) hp
    (fun i ↦ by simp only [hper]) hlt (fun i ↦ by simp [Graph.all, Array.getD, hlt i])
    fun i ↦ (key i).2
  have hset : ∀ i, (cyclicSet G).getD (G.idx (w i).front) false = true := fun i ↦
    setOf_getD (hlt i) (List.mem_flatten.mpr ⟨cls, hc, hcls i⟩)
  refine fun i ↦ ⟨List.mem_filter.mpr ⟨hW i, ?_⟩, List.mem_map.mpr ⟨G.idx (w i).front, ?_, ?_⟩⟩
  · rw [hset i, hnext i, hset (i + 1)]
    rfl
  · exact WinGraph.mem_members (hlt i) (hset i)
  · rw [Array.getD_eq_getD_getElem?, (key i).1, Option.getD_some]

/-! ### Ranks -/

/-- What stands before a member `c` of a sorted list is smaller than `c`. -/
theorem rel_of_takeWhile {R : ℕ → ℕ → Prop} {l : List ℕ} {c x : ℕ} (hl : l.Pairwise R)
    (hc : c ∈ l) (hx : x ∈ l.takeWhile (· != c)) : x ∈ l ∧ R x c := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : a = c
    · simp [ha] at hx
    · have hc' := (List.mem_cons.mp hc).resolve_left (Ne.symm ha)
      rw [List.takeWhile_cons_of_pos (by simpa using ha)] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨List.mem_cons_self, hl.1 c hc'⟩
      · exact ⟨List.mem_cons_of_mem _ (ih hl.2 hc' hx).1, (ih hl.2 hc' hx).2⟩

/-- A type before the middle label on one row belongs to a label of the state whose slot is
smaller, or larger in the backward direction. -/
theorem mem_beforeMid {n m : ℕ} {h : Fin (m + 1) → Fin n} {s : ℕ → Fin n} {c : Conf} {r : ℕ}
    (R : RowOccurs h s (c.codes r) (c.ord r)) (hl : 2 < c.types.length) {rev : Bool} {t : ℕ}
    (ht : t ∈ beforeMid c r rev) :
    ∃ a < c.types.length, t = typeCode (c.types.getD a (0, 0)) ∧
      if rev then off (h 0) (s 2) < off (h 0) (s a) else off (h 0) (s a) < off (h 0) (s 2) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  replace ha := (List.mem_filter.mp ha).1
  have hlen := WinRead.codes_length c r
  have h2 : 2 ∈ c.ord r := (WinRead.mem_ord R).mpr (by omega)
  cases rev
  · obtain ⟨h3, h4⟩ := rel_of_takeWhile R.sorted h2 ha
    exact ⟨a, hlen ▸ (WinRead.mem_ord R).mp h3, rfl, h4⟩
  · obtain ⟨h3, h4⟩ := rel_of_takeWhile (List.pairwise_reverse.mpr R.sorted)
      (List.mem_reverse.mpr h2) ha
    exact ⟨a, hlen ▸ (WinRead.mem_ord R).mp (List.mem_reverse.mp h3), rfl, h4⟩

/-- **The ranks of Lemma 9.1.** -/
theorem rankedStatement : RankedStatement := by
  intro n π f hA z p v idx hp hper hv
  have hlen : ∀ i, (v i).conf.types.length = 5 := fun i ↦ (hv i).2
  have hper2 : ∀ x, z (x + 2 * p) = z x := fun x ↦ by
    rw [show x + 2 * p = x + p + p by omega, hper, hper]
  -- the codes of the label `a` of the state `i`
  have hcA : ∀ i, ∀ a < 5, CodeAt f (z (i + a)) ((v i).conf.types.getD a (0, 0)).1 := by
    intro i a ha
    have h := (hv i).1.conf.onA.code a (by rw [WinRead.codes_length, hlen]; exact ha)
    rwa [Conf.codes, WinRead.getD_map_lt _ (0, 0) _ (by rw [hlen]; exact ha)] at h
  have hcB : ∀ i, ∀ a < 5,
      CodeAt (rowB π f rowB9b) (π (z (i + a))) ((v i).conf.types.getD a (0, 0)).2 := by
    intro i a ha
    have h := (hv i).1.conf.onB.code a (by rw [WinRead.codes_length, hlen]; exact ha)
    rwa [Conf.codes, WinRead.getD_map_lt _ (0, 0) _ (by rw [hlen]; exact ha)] at h
  -- the state whose middle label is the label `a` of the state `i`
  have hmid : ∀ i, ∀ a < 5, z (i + a + 2 * p - 2 + 2) = z (i + a) ∧
      (infoOf idx (v (i + a + 2 * p - 2))).mid =
        typeCode ((v i).conf.types.getD a (0, 0)) := by
    intro i a ha
    have hz : z (i + a + 2 * p - 2 + 2) = z (i + a) := by
      rw [show i + a + 2 * p - 2 + 2 = i + a + 2 * p by omega, hper2]
    refine ⟨hz, congrArg typeCode (Prod.ext ?_ ?_)⟩
    · exact WinRead.codeAt_unique hA.two_le hA.reads.1 (hz ▸ hcA (i + a + 2 * p - 2) 2 (by omega))
        (hcA i a ha)
    · exact WinRead.codeAt_unique (h := rowB π f rowB9b) hA.two_le hA.reads.2
        (hz ▸ hcB (i + a + 2 * p - 2) 2 (by omega)) (hcB i a ha)
  -- one row and one direction
  have hrow : ∀ (r : ℕ) (rev : Bool) (h : Fin 9 → Fin n) (g : Fin n → Fin n),
      (∀ i, RowOccurs h (fun j ↦ g (z (i + j))) ((v i).conf.codes r) ((v i).conf.ord r)) →
      ∃ rank : ℕ → ℕ, ∀ i, ∀ t ∈ beforeMid (v i).conf r rev,
        ∃ j, rank j < rank i ∧ (infoOf idx (v j)).mid = t := by
    intro r rev h g hR
    refine ⟨fun i ↦ if rev then n - off (h 0) (g (z (i + 2))) else off (h 0) (g (z (i + 2))),
      fun i t ht ↦ ?_⟩
    obtain ⟨a, ha, rfl, hlt⟩ := mem_beforeMid (hR i) (by rw [hlen]; decide) ht
    rw [hlen] at ha
    obtain ⟨h1, h2⟩ := hmid i a ha
    refine ⟨_, ?_, h2⟩
    have h3 := Cuts.off_lt (h 0) (g (z (i + a)))
    simp only [h1]
    cases rev
    · simpa using hlt
    · simp only [↓reduceIte] at hlt ⊢
      omega
  have hRA : ∀ i, RowOccurs f (fun j ↦ id (z (i + j))) ((v i).conf.codes 0) ((v i).conf.ord 0) :=
    fun i ↦ (hv i).1.conf.onA
  have hRB : ∀ i, RowOccurs (rowB π f rowB9b) (fun j ↦ π (z (i + j))) ((v i).conf.codes 1)
      ((v i).conf.ord 1) := fun i ↦ (hv i).1.conf.onB
  refine ⟨fun i t ht ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hu
    have ha' : a < 5 := hlen i ▸ ha
    rw [← WinRead.getD_lt (0, 0) ha]
    refine ⟨?_, _, (hmid i a ha').2⟩
    have h1 := WinExt.code_lt (hcA i a ha')
    have h2 := WinExt.code_lt (hcB i a ha')
    unfold typeCode
    omega
  · obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact hrow 0 false f id hRA
    · exact hrow 0 true f id hRA
    · exact hrow 1 false _ π hRB
    · exact hrow 1 true _ π hRB

end RecState
end PfaffianPermutation
end GraphPuzzles
