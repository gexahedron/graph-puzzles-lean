module

public import GraphPuzzles.EvenCycles.AlgoCycle2

@[expose] public section

/-!
# Lemma 7.1, part 3: arcs of a cycle list

For positions `i < j` of a cycle list `c`, the two `c[i]`–`c[j]` arcs of the cycle are
`arcIn c i j = c[i..j]` and `arcOut c i j = c[j..] ++ c[..i]` (from `c[j]` around to `c[i]`).
Closing an arc by an edge or a path between its ends gives the cycles `C₀'` and `C'` of the
proof of Lemma 5.1.
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

theorem getD_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) (d : ℕ) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- The arc `c[i], c[i+1], …, c[j]`. -/
def arcIn (c : List ℕ) (i j : ℕ) : List ℕ := (c.drop i).take (j - i + 1)

/-- The arc `c[j], …, c[len-1], c[0], …, c[i]`. -/
def arcOut (c : List ℕ) (i j : ℕ) : List ℕ := c.drop j ++ c.take (i + 1)

section Arcs

variable {c : List ℕ} {i j : ℕ}

theorem mem_arcIn (hij : i ≤ j) {x : ℕ} (hx : x ∈ arcIn c i j) :
    ∃ k, ∃ hk : k < c.length, i ≤ k ∧ k ≤ j ∧ c[k] = x := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  simp only [arcIn, List.length_take, List.length_drop] at hm
  refine ⟨i + m, by omega, by omega, by omega, ?_⟩
  simp [arcIn]

theorem mem_arcOut {x : ℕ} (hx : x ∈ arcOut c i j) :
    ∃ k, ∃ hk : k < c.length, (j ≤ k ∨ k ≤ i) ∧ c[k] = x := by
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem h
    simp only [List.length_drop] at hm
    exact ⟨j + m, by omega, Or.inl (by omega), by simp⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem h
    simp only [List.length_take] at hm
    exact ⟨m, by omega, Or.inr (by omega), by simp⟩

theorem arcIn_sub {x : ℕ} (hx : x ∈ arcIn c i j) : x ∈ c :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem arcOut_sub {x : ℕ} (hx : x ∈ arcOut c i j) : x ∈ c := by
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_of_mem_drop h
  · exact List.mem_of_mem_take h

theorem not_mem_arcIn (hnd : c.Nodup) (hij : i ≤ j) {t : ℕ} (ht : t < c.length)
    (h : t < i ∨ j < t) : c[t] ∉ arcIn c i j := by
  intro hm
  obtain ⟨k, hk, h1, h2, h3⟩ := mem_arcIn hij hm
  have := (List.Nodup.getElem_inj_iff hnd).mp h3
  omega

theorem not_mem_arcOut (hnd : c.Nodup) {t : ℕ} (ht : t < c.length)
    (h : i < t ∧ t < j) : c[t] ∉ arcOut c i j := by
  intro hm
  obtain ⟨k, hk, h1, h3⟩ := mem_arcOut hm
  have := (List.Nodup.getElem_inj_iff hnd).mp h3
  omega

theorem length_arcIn (hij : i ≤ j) (hj : j < c.length) : (arcIn c i j).length = j - i + 1 := by
  simp only [arcIn, List.length_take, List.length_drop]; omega

theorem length_arcOut (hij : i < j) (hj : j < c.length) :
    (arcOut c i j).length = c.length - j + (i + 1) := by
  simp only [arcOut, List.length_append, List.length_drop, List.length_take]; omega

theorem head?_arcIn (hi : i < c.length) : (arcIn c i j).head? = some c[i] := by
  simp [arcIn, List.head?_take, List.head?_drop, List.getElem?_eq_getElem hi]

theorem getLast?_arcIn (hij : i ≤ j) (hj : j < c.length) : (arcIn c i j).getLast? = some c[j] := by
  rw [arcIn, List.getLast?_take]
  simp only [show j - i + 1 ≠ 0 by omega, ite_false, show j - i + 1 - 1 = j - i by omega,
    List.getElem?_drop, show i + (j - i) = j by omega, List.getElem?_eq_getElem hj,
    Option.some_or]

theorem head?_arcOut (hj : j < c.length) : (arcOut c i j).head? = some c[j] := by
  simp [arcOut, List.head?_drop, List.getElem?_eq_getElem hj]

theorem getLast?_arcOut (hi : i < c.length) : (arcOut c i j).getLast? = some c[i] := by
  rw [arcOut, List.getLast?_append, List.getLast?_take]
  simp only [show i + 1 ≠ 0 by omega, ite_false, show i + 1 - 1 = i by omega,
    List.getElem?_eq_getElem hi, Option.some_or]

theorem nodup_arcIn (hnd : c.Nodup) : (arcIn c i j).Nodup :=
  (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)

theorem nodup_arcOut (hnd : c.Nodup) (hij : i < j) : (arcOut c i j).Nodup := by
  rw [arcOut, List.nodup_append]
  refine ⟨hnd.sublist (List.drop_sublist _ _), hnd.sublist (List.take_sublist _ _), ?_⟩
  intro a ha b hb hab
  subst hab
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨m', hm', he⟩ := List.getElem_of_mem hb
  simp only [List.getElem_drop, List.getElem_take] at he
  simp only [List.length_drop] at hm
  simp only [List.length_take] at hm'
  have := (List.Nodup.getElem_inj_iff hnd).mp he
  omega

theorem chain_arcIn (h : CycL F c) : (arcIn c i j).IsChain (fadj F) :=
  (h.chain.drop i).take _

theorem chain_arcOut (h : CycL F c) (hj : j < c.length) : (arcOut c i j).IsChain (fadj F) := by
  refine (h.chain.drop j).append (h.chain.take _) ?_
  intro x hx y hy
  have hL : 0 < c.length := by omega
  rw [List.getLast?_drop] at hx
  simp only [show ¬ c.length ≤ j by omega, ite_false] at hx
  rw [List.head?_take] at hy
  simp only [show i + 1 ≠ 0 by omega, ite_false] at hy
  exact h.close hx hy

end Arcs

/-! ### Closing arcs to cycles -/

/-- An arc closed by an edge between its ends. -/
theorem cycL_of_path {l : List ℕ} (hnd : l.Nodup) (h3 : 3 ≤ l.length) (hch : l.IsChain (fadj F))
    {x y : ℕ} (hx : l.getLast? = some x) (hy : l.head? = some y) (hxy : fadj F x y) : CycL F l :=
  CycL.mk hnd h3 hch fun a ha b hb => by
    rw [hx] at ha; rw [hy] at hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    subst ha; subst hb; exact hxy

/-- Two paths glued at both ends form a cycle. -/
theorem cycL_append {l l' : List ℕ} (hnd : (l ++ l').Nodup) (h3 : 3 ≤ l.length + l'.length)
    (h1 : l.IsChain (fadj F)) (h2 : l'.IsChain (fadj F)) {a b a' b' : ℕ}
    (ha : l.head? = some a) (hb : l.getLast? = some b) (ha' : l'.head? = some a')
    (hb' : l'.getLast? = some b') (hbb : fadj F b a') (hba : fadj F b' a) : CycL F (l ++ l') := by
  refine cycL_of_path hnd (by rw [List.length_append]; exact h3) (h1.append h2 ?_) (x := b') (y := a)
    ?_ ?_ hba
  · intro x hx y hy
    rw [hb] at hx; rw [ha'] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy; exact hbb
  · rw [List.getLast?_append, hb']; rfl
  · rw [List.head?_append, ha]; rfl

end GraphPuzzles.EvenCycles.Algo
