module

public import GraphPuzzles.RemovableCircuits.InsertRun
public import GraphPuzzles.RemovableCircuits.InsertEven

@[expose] public section

/-!
# The circuits before and after the two neighbouring circuits

A colouring with at most one broken retained edge is constant on every circuit `C_m` of the chain
with `m < i` or `i + 1 < m`, hence on the vertices of level below `i` together with the root of
the first rim, and on the vertices of level above `i` together with the root of the second.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Insert

open LoopMultigraph

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {lev : Fin n → ℕ} {i t : ℕ}

theorem circ_false (l : ℕ) : circ false l = if l % 2 = 1 then l else l + 1 := by
  unfold circ; split <;> split <;> simp_all

theorem circ_true (l : ℕ) : circ true l = if l % 2 = 1 then l + 1 else l := by
  unfold circ; split <;> split <;> simp_all

theorem nr_nonroot (hn : 5 ≤ n) (x : Bool × Fin n) : ¬ IsRoot π s (nr π s x) := by
  unfold nr
  split
  · exact nxt_root π s hn ‹_›
  · assumption

/-- The two ends of a rim edge of colour `c` lie on the same circuit. -/
theorem circ_nr_nxt (hn : 5 ≤ n) (hc : IsChain π s t lev) (x : Bool × Fin n) :
    circ (phase π s x) (lev (lab π (nr π s (nxt x)))) =
      circ (phase π s x) (lev (lab π (nr π s x))) := by
  by_cases h : IsRoot π s (nxt x)
  · have h1 : ¬ IsRoot π s x := fun h1 ↦ nxt_root π s hn h1 h
    rw [nr, nr, ite_eq_left h, ite_eq_right h1, root_level_eq hc h, prv_nxt]
  · by_cases h1 : IsRoot π s x
    · rw [nr, nr, ite_eq_right h, ite_eq_left h1]
    · have h2 := rimNext_pos π s (c := phase π s x) (x := x) rfl
      rw [nr, nr, ite_eq_right h, ite_eq_right h1, ← h2]
      exact hc.rim _ x h1 (by rwa [h2])

theorem spoke_eq {f : Bool × Fin n → Bool} {z : Bool × Fin n}
    (h : f (false, lab π z) = f (true, π (lab π z))) : f (across π z) = f z := by
  rcases z with ⟨b, j⟩
  cases b
  · exact h.symm
  · simpa [lab, across] using h

/-- The colouring breaks at most one retained edge. -/
structure Few (π : Equiv.Perm (Fin n)) (F : Finset (PermEdge n)) (f : Bool × Fin n → Bool)
    (e₀ : PermEdge n) : Prop where
  rim : ∀ x, Sum.inl x ≠ e₀ → Sum.inl x ∉ F → f x = f (nxt x)
  spoke : ∀ j, Sum.inr j ≠ e₀ → f (false, j) = f (true, π j)

variable {D : Bool → Bool × Fin n → Prop} {f : Bool × Fin n → Bool} {e₀ : PermEdge n}

/-- The edges of the circuits `C_m` are all respected. -/
theorem circ_resp (hodd : n % 2 = 1) (hn : 5 ≤ n) (hc : IsChain π s t lev)
    (hf : Few π (eset π s (On π s lev i D)) f e₀) {m : ℕ} (hm : m < i ∨ i + 1 < m) :
    ∀ e ∈ eset π s (fun c z ↦ circ c (lev (lab π z)) = m),
      f ((permGraph π).endAt e 0) = f ((permGraph π).endAt e 1) := by
  set S := eset π s (fun c z ↦ circ c (lev (lab π z)) = m) with hS
  have hev : (permGraph π).IsEvenEdgeSet S := by
    refine even_eset hodd hn (fun c z hz ↦ ?_) fun z _ ↦ ?_
    · rw [rimS_circ hc c hz]
    · rw [lab_across]
  have h1 : ∀ e ∈ S, e ≠ e₀ → f ((permGraph π).endAt e 0) = f ((permGraph π).endAt e 1) := by
    rintro (x | j) he hne
    · refine hf.rim x hne fun hx ↦ ?_
      rw [mem_eset_rim] at hx
      rw [hS, mem_eset_rim] at he
      have h2 := on_circ hn hc (nr_nonroot hn x) hx
      rw [he] at h2
      revert h2
      cases phase π s x
      · rw [circ_false]; split <;> omega
      · rw [circ_true]; split <;> omega
    · exact hf.spoke j hne
  intro e he
  by_cases h : e = e₀
  · subst h
    exact Weighted.even_no_single hev he f h1
  · exact h1 e he h

/-- The colouring is constant on `C_m`. -/
theorem circ_const (hodd : n % 2 = 1) (hn : 5 ≤ n) (hc : IsChain π s t lev)
    (hf : Few π (eset π s (On π s lev i D)) f e₀) {m : ℕ} (hm : m < i ∨ i + 1 < m) (c : Bool)
    {x y : Bool × Fin n} (hx : ¬ IsRoot π s x) (hy : ¬ IsRoot π s y)
    (hxm : circ c (lev (lab π x)) = m) (hym : circ c (lev (lab π y)) = m) : f x = f y := by
  have hR := circ_resp hodd hn hc hf hm
  have hrim : ∀ z, phase π s z = c → circ c (lev (lab π (nr π s z))) = m → f z = f (nxt z) :=
    fun z hz h ↦ hR (Sum.inl z) (by rw [mem_eset_rim, hz]; exact h)
  have key : f x = f y ∧ circ c (lev (lab π (nr π s y))) = m := by
    have hp := hc.conn c x y hx hy (hxm.trans hym.symm)
    clear hy hym
    induction hp with
    | refl => exact ⟨rfl, by rw [nr, ite_eq_right hx]; exact hxm⟩
    | @tail z w _ h ih =>
      obtain ⟨h1, h2⟩ := ih
      rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, h'⟩
      · have hz : ¬ IsRoot π s z := fun h' ↦ h ((isRoot_iff π s z).1 h')
        rw [nr, ite_eq_right hz] at h2
        constructor
        · rw [h1]
          refine (spoke_eq (hR (Sum.inr (lab π z)) ?_)).symm
          rw [mem_eset_spoke]
          refine ⟨h, ?_⟩
          have h3 : lab π (false, lab π z) = lab π z := rfl
          rw [h3]
          revert h2
          rw [circ_false, circ_true]
          cases c
          · rw [circ_false]; split <;> omega
          · rw [circ_true]; split <;> omega
        · rw [nr, ite_eq_right (across_nonroot π s hz), lab_across]
          exact h2
      · refine ⟨h1.trans (hrim z h h2), ?_⟩
        have := circ_nr_nxt hn hc z
        rw [h] at this
        exact this.trans h2
      · have h4 : z = nxt w := h'
        subst h4
        have := circ_nr_nxt hn hc w
        rw [h] at this
        have h5 := this.symm.trans h2
        exact ⟨h1.trans (hrim w h h5).symm, h5⟩
  exact key.1

/-- The root has the colour of the circuit through it. -/
theorem root_const (hodd : n % 2 = 1) (hn : 5 ≤ n) (hc : IsChain π s t lev)
    (hf : Few π (eset π s (On π s lev i D)) f e₀) {m : ℕ} (hm : m < i ∨ i + 1 < m)
    {x : Bool × Fin n} (hx : IsRoot π s x) (h : circ false (lev (lab π (nxt x))) = m) :
    f (nxt x) = f x := by
  refine (circ_resp hodd hn hc hf hm (Sum.inl x) ?_).symm
  rw [mem_eset_rim, phase_root π s hx, nr, ite_eq_left hx]
  exact h

theorem exists_level (hc : IsChain π s t lev) {l : ℕ} (h1 : 1 ≤ l) (h2 : l < t) :
    ∃ z, ¬ IsRoot π s z ∧ lev (lab π z) = l := by
  obtain ⟨j, hj, hl⟩ := hc.nonempty l h1 h2
  exact ⟨(false, j), hj, hl⟩

/-- Two vertices of consecutive levels, or of one level, lie on a common circuit. -/
theorem step_const (hodd : n % 2 = 1) (hn : 5 ≤ n) (hc : IsChain π s t lev)
    (hf : Few π (eset π s (On π s lev i D)) f e₀) {l : ℕ} (hl : l + 1 < i ∨ i < l)
    {x y : Bool × Fin n} (hx : ¬ IsRoot π s x) (hy : ¬ IsRoot π s y)
    (hxl : lev (lab π x) = l) (hyl : lev (lab π y) = l + 1) : f x = f y := by
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · refine circ_const hodd hn hc hf (m := l + 1) (by omega) false hx hy ?_ ?_
    · rw [circ_false, hxl]; split <;> omega
    · rw [circ_false, hyl]; split <;> omega
  · refine circ_const hodd hn hc hf (m := l + 1) (by omega) true hx hy ?_ ?_
    · rw [circ_true, hxl]; split <;> omega
    · rw [circ_true, hyl]; split <;> omega

/-- The vertices of level below `i` have the colour of the root of the first rim. -/
theorem below_const (hodd : n % 2 = 1) (hn : 5 ≤ n) (hc : IsChain π s t lev)
    (hf : Few π (eset π s (On π s lev i D)) f e₀) (hit : i < t) (l : ℕ) (hl : l + 1 < i) :
    ∀ z, ¬ IsRoot π s z → lev (lab π z) = l + 1 → f z = f (false, s) := by
  induction l with
  | zero =>
    intro z hz hzl
    have hr : IsRoot π s (false, s) := rfl
    have h1 : lev (lab π (nxt (false, s))) = 1 := by
      rcases root_levels hc hr with h | h
      · exact h.2.1
      · exact absurd h.1 Bool.false_ne_true
    have h2 : circ false 1 = 1 := by decide
    rw [← root_const hodd hn hc hf (m := 1) (by omega) hr (by rw [h1, h2])]
    exact circ_const hodd hn hc hf (m := 1) (by omega) false hz (nxt_root π s hn hr)
      (by rw [hzl, h2]) (by rw [h1, h2])
  | succ l ih =>
    intro z hz hzl
    obtain ⟨y, hy, hyl⟩ := exists_level hc (l := l + 1) (by omega) (by omega)
    rw [← ih (by omega) y hy hyl]
    exact (step_const hodd hn hc hf (by omega) hy hz hyl hzl).symm

/-- The vertices of level above `i` have the colour of the root of the second rim. -/
theorem above_const (hodd : n % 2 = 1) (hn : 5 ≤ n) (hc : IsChain π s t lev)
    (hf : Few π (eset π s (On π s lev i D)) f e₀) (d l : ℕ) (hd : l + 1 + d = t) (hl : i < l) :
    ∀ z, ¬ IsRoot π s z → lev (lab π z) = l → f z = f (true, π s) := by
  have ht := hc.odd
  induction d generalizing l with
  | zero =>
    intro z hz hzl
    have hr : IsRoot π s (true, π s) := rfl
    have h1 : lev (lab π (nxt (true, π s))) = l := by
      rcases root_levels hc hr with h | h
      · exact absurd h.1 Bool.false_ne_true.symm
      · rw [h.2.1]; omega
    have h2 : circ false l = t := by rw [circ_false]; split <;> omega
    rw [← root_const hodd hn hc hf (m := t) (by omega) hr (by rw [h1, h2])]
    exact circ_const hodd hn hc hf (m := t) (by omega) false hz (nxt_root π s hn hr)
      (by rw [hzl, h2]) (by rw [h1, h2])
  | succ d ih =>
    intro z hz hzl
    obtain ⟨y, hy, hyl⟩ := exists_level hc (l := l + 1) (by omega) (by omega)
    rw [← ih (l + 1) (by omega) (by omega) y hy hyl]
    exact step_const hodd hn hc hf (by omega) hz hy hzl hyl

end Insert
end RemovableCircuits
end GraphPuzzles
