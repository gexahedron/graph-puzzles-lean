module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# The signed graph `H` (Section 11)

Neighbours and boundary of a label, the effect of switching, and the count (84) for the
boundaries of two sets.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Gra

variable {ι : Type} [DecidableEq ι]

/-! ## Next and previous labels in a cyclic list -/

theorem succ_mod {n a : ℕ} (ha : a < n) : (a + 1) % n = if a + 1 = n then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem pred_mod {n a : ℕ} (ha : a < n) : (a + n - 1) % n = if a = 0 then n - 1 else a - 1 := by
  split_ifs with h
  · rw [h, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show a + n - 1 = a - 1 + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem getD_spec {l : List ι} (hl : l.Nodup) {k : ℕ} (hk : k < l.length) (i : ι) :
    l.getD k i ∈ l ∧ l.idxOf (l.getD k i) = k := by
  have h : l.getD k i = l[k] := by simp [hk]
  rw [h]
  exact ⟨List.getElem_mem hk, hl.idxOf_getElem k hk⟩

theorem cycNext_spec {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycNext l i ∈ l ∧
      (l.idxOf i + 1 = l.length ∧ l.idxOf (cycNext l i) = 0 ∨
        l.idxOf i + 1 < l.length ∧ l.idxOf (cycNext l i) = l.idxOf i + 1) := by
  have ha := List.idxOf_lt_length_iff.2 hi
  have h := getD_spec hl (Nat.mod_lt (l.idxOf i + 1) (by omega : 0 < l.length)) i
  refine ⟨h.1, ?_⟩
  have h2 : l.idxOf (cycNext l i) = _ := h.2.trans (succ_mod ha)
  rw [h2]
  split_ifs <;> omega

theorem cycPrev_spec {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycPrev l i ∈ l ∧
      (l.idxOf i = 0 ∧ l.idxOf (cycPrev l i) + 1 = l.length ∨
        l.idxOf (cycPrev l i) + 1 = l.idxOf i) := by
  have ha := List.idxOf_lt_length_iff.2 hi
  have h := getD_spec hl (Nat.mod_lt (l.idxOf i + l.length - 1) (by omega : 0 < l.length)) i
  refine ⟨h.1, ?_⟩
  have h2 : l.idxOf (cycPrev l i) = _ := h.2.trans (pred_mod ha)
  rw [h2]
  split_ifs <;> omega

/-- Labels of a list are equal if and only if their positions are. -/
theorem eq_iff_idxOf {l : List ι} {i j : ι} (hi : i ∈ l) : i = j ↔ l.idxOf i = l.idxOf j :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ (List.idxOf_inj hi).1 h⟩

/-- The facts on the two neighbours of a label in a cyclic list with at least three entries. -/
theorem cyc_facts {l : List ι} (hl : l.Nodup) (h3 : 3 ≤ l.length) {i : ι} (hi : i ∈ l) :
    cycNext l i ∈ l ∧ cycPrev l i ∈ l ∧ cycNext l (cycPrev l i) = i ∧
      cycPrev l (cycNext l i) = i ∧ cycNext l i ≠ i ∧ cycPrev l i ≠ i ∧
      cycNext l i ≠ cycPrev l i ∧
      ∀ j, Strip.CycAdj l i j ↔ j = cycNext l i ∨ j = cycPrev l i := by
  have ha := List.idxOf_lt_length_iff.2 hi
  obtain ⟨n1, n2⟩ := cycNext_spec hl hi
  obtain ⟨p1, p2⟩ := cycPrev_spec hl hi
  obtain ⟨m1, m2⟩ := cycNext_spec hl p1
  obtain ⟨q1, q2⟩ := cycPrev_spec hl n1
  refine ⟨n1, p1, ?_, ?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · rw [eq_iff_idxOf m1]
    omega
  · rw [eq_iff_idxOf q1]
    omega
  · rw [Ne, eq_iff_idxOf n1]
    omega
  · rw [Ne, eq_iff_idxOf p1]
    omega
  · rw [Ne, eq_iff_idxOf n1]
    omega
  · rw [@eq_comm _ j, eq_iff_idxOf n1, @eq_comm _ j, eq_iff_idxOf p1]
    constructor
    · rintro ⟨-, hj, -, h⟩
      have hb := List.idxOf_lt_length_iff.2 hj
      rw [succ_mod ha, succ_mod hb] at h
      split_ifs at h <;> omega
    · intro h
      have hb : l.idxOf j < l.length := by omega
      refine ⟨hi, List.idxOf_lt_length_iff.1 hb, ?_, ?_⟩
      · rw [Ne, eq_iff_idxOf hi]
        omega
      · rw [succ_mod ha, succ_mod hb]
        split_ifs <;> omega

/-! ## The rows of a strip -/

theorem row_perm (T : Strip ι) (b : Bool) : (T.S11row b).Perm T.α := by
  cases b
  · exact List.Perm.refl _
  · exact T.perm.symm

theorem row_nodup (T : Strip ι) (b : Bool) : (T.S11row b).Nodup :=
  (row_perm T b).nodup_iff.2 T.nodup

theorem mem_edges (T : Strip ι) (e : Bool × ι) : e ∈ T.S11edges ↔ e.2 ∈ T.α := by
  simp [Strip.S11edges, Strip.labels]

theorem mem_bd (T : Strip ι) (X : Finset ι) (e : Bool × ι) :
    e ∈ T.S11bd X ↔ e.2 ∈ T.α ∧ ¬ (e.2 ∈ X ↔ T.S11nxt e.1 e.2 ∈ X) := by
  rw [Strip.S11bd, Finset.mem_filter, mem_edges]

/-- The facts on the two neighbours of a label along one rim. -/
theorem rim_facts (T : Strip ι) (h3 : 3 ≤ T.len) {i : ι} (hi : i ∈ T.α) (b : Bool) :
    T.S11nxt b i ∈ T.α ∧ T.S11prv b i ∈ T.α ∧ T.S11nxt b (T.S11prv b i) = i ∧
      T.S11prv b (T.S11nxt b i) = i ∧ T.S11nxt b i ≠ i ∧ T.S11prv b i ≠ i ∧
      T.S11nxt b i ≠ T.S11prv b i ∧
      ∀ j, Strip.CycAdj (T.S11row b) i j ↔ j = T.S11nxt b i ∨ j = T.S11prv b i := by
  have hp := row_perm T b
  have h := cyc_facts (row_nodup T b) (by rw [hp.length_eq]; exact h3) (hp.mem_iff.2 hi)
  rw [hp.mem_iff, hp.mem_iff] at h
  exact h

/-- The four neighbours of a label, and the four edges at a label. -/
theorem s11NeighbourStatement : S11NeighbourStatement := by
  intro ι _ T h5 hs i hi
  have hf := rim_facts T (by omega) hi
  have hb : T.S11bd {i} =
      {(false, i), (false, T.S11prv false i), (true, i), (true, T.S11prv true i)} := by
    ext ⟨b, k⟩
    obtain ⟨-, p1, p2, -, n0, p0, -, -⟩ := hf b
    have key : (b, k) ∈ T.S11bd {i} ↔ k = i ∨ k = T.S11prv b i := by
      rw [mem_bd]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hk, h⟩
        by_cases hki : k = i
        · exact Or.inl hki
        · have hn : T.S11nxt b k = i := by
            by_contra hn
            exact h ⟨fun h ↦ absurd h hki, fun h ↦ absurd h hn⟩
          right
          rw [← hn]
          exact ((rim_facts T (by omega) hk b).2.2.2.1).symm
      · rintro (rfl | rfl)
        · exact ⟨hi, fun h ↦ n0 (h.1 rfl)⟩
        · exact ⟨p1, fun h ↦ p0 (h.2 p2)⟩
    rw [key]
    cases b <;> simp
  refine ⟨hf, fun j ha hb ↦ hs i j ⟨ha, hb⟩, hb, ?_⟩
  have h0 := (hf false).2.2.2.2.2.1
  have h1 := (hf true).2.2.2.2.2.1
  rw [hb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using h1.symm
  · simp
  · simpa using h0.symm

/-! ## Switching -/

/-- The effect of switching at a set of labels, and the negative edges of `η`: they are the
breaks. -/
theorem s11SwitchStatement (hB : S9BreakBitStatement) : S11SwitchStatement := by
  intro ι _ T hodd
  have hneg : ∀ i ∈ T.α, T.S11neg (fun _ ↦ false) (true, i) = true ↔ T.IsBreakAt (T.rkB i) := by
    intro i hi
    rw [(hB ι T hodd).1 i hi]
    simp [Strip.S11neg, Strip.S11nxt, Strip.S11row]
  refine ⟨fun γ Y e he ↦ ?_, hneg, ?_⟩
  · have hbd : decide (e ∈ T.S11bd Y) = (decide (e.2 ∈ Y) != decide (T.S11nxt e.1 e.2 ∈ Y)) := by
      rw [mem_edges] at he
      by_cases h1 : e.2 ∈ Y <;> by_cases h2 : T.S11nxt e.1 e.2 ∈ Y <;> simp [mem_bd, he, h1, h2]
    rw [hbd]
    unfold Strip.S11neg
    beta_reduce
    generalize (e.1 && (T.bitR e.2 == T.bitR (T.S11nxt e.1 e.2))) = p
    generalize γ e.2 = q
    generalize γ (T.S11nxt e.1 e.2) = r
    generalize decide (e.2 ∈ Y) = s
    generalize decide (T.S11nxt e.1 e.2 ∈ Y) = t
    revert p q r s t
    decide
  · classical
    unfold Strip.breaks
    have hmem : ∀ e, e ∈ T.S11marks (fun _ ↦ false) ↔
        e.1 = true ∧ e.2 ∈ T.α ∧ T.IsBreakAt (T.rkB e.2) := by
      rintro ⟨b, i⟩
      rw [Strip.S11marks, Finset.mem_filter, mem_edges]
      cases b
      · simp [Strip.S11neg]
      · simp only [true_and]
        exact and_congr_right fun hi ↦ hneg i hi
    refine Finset.card_bij (fun e _ ↦ T.rkB e.2) ?_ ?_ ?_
    · intro e he
      obtain ⟨-, hi, hk⟩ := (hmem e).1 he
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hk⟩
      have := List.idxOf_lt_length_iff.2 (T.perm.mem_iff.1 hi)
      rwa [← T.perm.length_eq] at this
    · rintro ⟨b, i⟩ he ⟨b', i'⟩ he' h
      obtain ⟨h1, hi, -⟩ := (hmem _).1 he
      obtain ⟨h1', -, -⟩ := (hmem _).1 he'
      exact Prod.ext (h1.trans h1'.symm) ((List.idxOf_inj (T.perm.mem_iff.1 hi)).1 h)
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hk' : k < T.β.length := by rw [← T.perm.length_eq]; exact hk.1
      have hr : T.rkB T.β[k] = k := (T.perm.nodup_iff.1 T.nodup).idxOf_getElem k hk'
      refine ⟨(true, T.β[k]), (hmem _).2 ⟨rfl, T.perm.mem_iff.2 (List.getElem_mem hk'), ?_⟩, hr⟩
      rw [hr]
      exact hk.2

/-! ## Two sets -/

/-- **(84)**: every edge is counted equally often on both sides. -/
theorem s11UncrossStatement : S11UncrossStatement := by
  intro ι _ T M N
  unfold Strip.S11bd Strip.S11between
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  by_cases h1 : e.2 ∈ M <;> by_cases h2 : e.2 ∈ N <;>
    by_cases h3 : T.S11nxt e.1 e.2 ∈ M <;> by_cases h4 : T.S11nxt e.1 e.2 ∈ N <;>
    simp [h1, h2, h3, h4]

end S11Gra
end SignedPermutationSnarks
end GraphPuzzles
