module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Runs, edges of spoke paths and neighbours in a test graph
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Bnd

open TestGraph

/-! ## Runs of a predicate on `ℕ` -/

theorem exists_start {P : ℕ → Prop} : ∀ b, P b → ∃ j ≤ b, P j ∧ (j = 0 ∨ ¬ P (j - 1))
  | 0, h => ⟨0, le_rfl, h, Or.inl rfl⟩
  | b + 1, h => by
    by_cases hb : P b
    · obtain ⟨j, hj, h'⟩ := exists_start b hb
      exact ⟨j, by omega, h'⟩
    · exact ⟨b + 1, le_rfl, h, Or.inr hb⟩

theorem exists_start_after {P : ℕ → Prop} {a : ℕ} (ha : ¬ P a) :
    ∀ b, a < b → P b → ∃ j, j ≠ 0 ∧ P j ∧ ¬ P (j - 1)
  | 0, h, _ => by omega
  | b + 1, h, hb => by
    by_cases hb' : P b
    · have : a ≠ b := fun e ↦ ha (e ▸ hb')
      exact exists_start_after ha b (by omega) hb'
    · exact ⟨b + 1, by omega, hb, hb'⟩

theorem interval_of_unique_start {P : ℕ → Prop} {n p : ℕ} (hn : ∀ j, P j → j < n) (hp : P p)
    (hu : ∀ j, P j → (j = 0 ∨ ¬ P (j - 1)) → j = p) :
    ∃ l, 1 ≤ l ∧ p + l ≤ n ∧ ∀ j, P j ↔ p ≤ j ∧ j < p + l := by
  classical
  have hex : ∃ l, ¬ P (p + l) := ⟨n, fun h ↦ by have := hn _ h; omega⟩
  have hl := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → P (p + m) := fun m hm ↦ not_not.1 (Nat.find_min hex hm)
  generalize Nat.find hex = l at hl hmin
  have h1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; exact absurd hp hl
    · exact h
  refine ⟨l, h1, ?_, fun j ↦ ⟨fun hj ↦ ⟨?_, ?_⟩, fun hj ↦ ?_⟩⟩
  · have := hn _ (hmin (l - 1) (by omega)); omega
  · obtain ⟨i, hi, h, h'⟩ := exists_start j hj
    have := hu i h h'; omega
  · by_contra hc
    have hne : p + l ≠ j := fun e ↦ hl (e ▸ hj)
    have key : ∀ m, ¬ P (p + l + m) := by
      intro m
      induction m with
      | zero => exact hl
      | succ m ih =>
        intro h
        have := hu _ h (Or.inr ih); omega
    exact key (j - (p + l)) (by rwa [show p + l + (j - (p + l)) = j by omega])
  · have := hmin (j - p) (by omega)
    rwa [show p + (j - p) = j by omega] at this

/-! ## Runs on a path -/

section

variable {ι : Type} [DecidableEq ι]

/-- The path vertex at the position `j` lies in `K`. -/
def At (mk : ι → TV ι) (l : List ι) (K : Finset (TV ι)) (j : ℕ) : Prop :=
  ∃ i, l[j]? = some i ∧ mk i ∈ K

omit [DecidableEq ι] in
theorem At.lt {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {j : ℕ} (h : At mk l K j) :
    j < l.length := by
  obtain ⟨i, hi, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 hi).1

omit [DecidableEq ι] in
theorem at_of_mem {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {i : ι} (hi : i ∈ l)
    (h : mk i ∈ K) : ∃ j, At mk l K j := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hi
  exact ⟨j, i, hj, h⟩

omit [DecidableEq ι] in
theorem not_at_iff {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {j : ℕ} (hj : j < l.length) :
    ¬ At mk l K j ↔ ∃ i, l[j]? = some i ∧ mk i ∉ K := by
  have h : l[j]? = some l[j] := List.getElem?_eq_getElem hj
  simp [At, h]

/-- The set of the positions where a run begins. -/
theorem mem_starts {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {j : ℕ} :
    (j ∈ (Finset.range l.length).filter fun j ↦
      (∃ i ∈ l[j]?, mk i ∈ K) ∧ (j = 0 ∨ ∃ i ∈ l[j - 1]?, mk i ∉ K)) ↔
    At mk l K j ∧ (j = 0 ∨ ¬ At mk l K (j - 1)) := by
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h1, h2.imp id fun h2 ↦ (not_at_iff (by omega)).2 h2⟩
  · rintro ⟨h1, h2⟩
    have := h1.lt
    exact ⟨this, h1, h2.imp id fun h2 ↦ (not_at_iff (by omega)).1 h2⟩

theorem numRuns_pos {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {i : ι} (hi : i ∈ l)
    (h : mk i ∈ K) : 1 ≤ numRuns mk l K := by
  obtain ⟨j, hj⟩ := at_of_mem hi h
  obtain ⟨j', -, h'⟩ := exists_start j hj
  exact Finset.card_pos.2 ⟨j', mem_starts.2 h'⟩

theorem oneRun_of_numRuns {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)}
    (h : numRuns mk l K = 1) : ∃ p m, OneRun mk l K p m := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h
  have hs : ∀ j, (At mk l K j ∧ (j = 0 ∨ ¬ At mk l K (j - 1))) ↔ j = p := fun j ↦ by
    rw [← mem_starts, hp, Finset.mem_singleton]
  obtain ⟨m, h1, h2, h3⟩ := interval_of_unique_start (fun j hj ↦ At.lt hj) ((hs p).2 rfl).1
    fun j hj hj' ↦ (hs j).1 ⟨hj, hj'⟩
  refine ⟨p, m, h1, h2, fun j i hi ↦ ?_⟩
  rw [← h3 j]
  simp [At, hi]

theorem numRunsA_eq (Θ : TestGraph ι) {K : Finset (TV ι)} (hz : TV.z ∉ K) :
    Θ.numRunsA K = numRuns .u Θ.A K := by
  unfold numRunsA numRuns
  simp only [hz, false_and, ↓reduceIte, add_zero, not_false_eq_true, and_true]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  by_cases h : j = 0 <;> simp [h]

theorem numRunsA_pos (Θ : TestGraph ι) {K : Finset (TV ι)} (hZ : ¬ Θ.ContainsZ K) {i : ι}
    (hi : i ∈ Θ.A) (h : TV.u i ∈ K) : 1 ≤ Θ.numRunsA K := by
  by_cases hz : TV.z ∈ K
  swap
  · rw [numRunsA_eq Θ hz]; exact numRuns_pos hi h
  have hx : ∃ i' ∈ Θ.A, TV.u i' ∉ K := by
    by_contra hc
    push Not at hc
    exact hZ ⟨hz, hc⟩
  obtain ⟨i', hi', h'⟩ := hx
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hi'
  have hal := (List.getElem?_eq_some_iff.1 ha).1
  have hna : ¬ At TV.u Θ.A K a := (not_at_iff hal).2 ⟨i', ha, h'⟩
  unfold numRunsA
  by_cases hl : ∃ i ∈ Θ.A.getLast?, TV.u i ∉ K
  · simp only [hz, hl, and_self, ↓reduceIte]; omega
  · have hlast : At TV.u Θ.A K (Θ.A.length - 1) := by
      by_contra hc
      obtain ⟨x, hx, hx'⟩ := (not_at_iff (by omega)).1 hc
      exact hl ⟨x, by rw [List.getLast?_eq_getElem?]; exact hx, hx'⟩
    have hne : a ≠ Θ.A.length - 1 := fun e ↦ hna (e ▸ hlast)
    obtain ⟨j, hj0, hj, hj'⟩ := exists_start_after hna _ (by omega) hlast
    have hjl := hj.lt
    refine le_trans (Finset.card_pos.2 ⟨j, ?_⟩) (Nat.le_add_right _ _)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hjl, hj, Or.inr ⟨hj0, (not_at_iff (by omega)).1 hj'⟩⟩

/-! ## Edges of spoke paths in the boundary -/

theorem card_le_spokeCut (Θ : TestGraph ι) {K : Finset (TV ι)} {I : Finset ι}
    (hI : ∀ i ∈ I, i ∈ Θ.A ∧ ¬ (TV.u i ∈ K ↔ TV.v i ∈ K)) : I.card ≤ Θ.spokeCut K := by
  unfold spokeCut
  rw [Finset.card_eq_sum_ones]
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
    (Finset.sum_le_sum_of_subset fun i hi ↦ List.mem_toFinset.2 (hI i hi).1)
  have := (hI i hi).2
  by_cases h1 : TV.u i ∈ K <;> by_cases h2 : TV.v i ∈ K <;> by_cases h3 : TV.w i ∈ K <;>
    by_cases h4 : Θ.t i = true <;> simp_all

theorem one_le_spokeCut (Θ : TestGraph ι) {K : Finset (TV ι)} {i : ι} (hi : i ∈ Θ.A)
    (h : ¬ (TV.u i ∈ K ↔ TV.v i ∈ K)) : 1 ≤ Θ.spokeCut K := by
  have := card_le_spokeCut Θ (K := K) (I := {i}) (by simpa using ⟨hi, h⟩)
  simpa using this

theorem two_le_spokeCut (Θ : TestGraph ι) {K : Finset (TV ι)} {i : ι} (hi : i ∈ Θ.A)
    (ht : Θ.t i = true) (hw : TV.w i ∈ K) (hu : TV.u i ∉ K) (hv : TV.v i ∉ K) :
    2 ≤ Θ.spokeCut K := by
  unfold spokeCut
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (List.mem_toFinset.2 hi))
  simp [ht, hw, hu, hv]

theorem full_of_spokeCut (Θ : TestGraph ι) {K : Finset (TV ι)} (h : Θ.spokeCut K = 0) {i : ι}
    (hi : i ∈ Θ.A) : TV.u i ∈ K ↔ TV.v i ∈ K := by
  by_contra hc
  have := one_le_spokeCut Θ hi hc
  omega

/-! ## Neighbours -/

theorem adj_u {Θ : TestGraph ι} {i : ι} {y : TV ι} (h : Θ.Adj (.u i) y) :
    (y = .w i ∧ Θ.t i = true) ∨ (y = .v i ∧ Θ.t i = false) ∨
      (y = .z ∧ (Θ.A.head? = some i ∨ Θ.A.getLast? = some i)) ∨
      ∃ i', y = .u i' ∧ (Consec Θ.A i i' ∨ Consec Θ.A i' i) := by
  classical
  cases y <;> simp [Adj, arcW] at h ⊢ <;> grind

theorem adj_v {Θ : TestGraph ι} {i : ι} {y : TV ι} (h : Θ.Adj (.v i) y) :
    y = .w i ∨ y = .u i ∨ ∃ i', y = .v i' ∧
      ((Consec Θ.E i i' ∨ Consec Θ.E i' i) ∨ (Consec Θ.F i i' ∨ Consec Θ.F i' i)) := by
  classical
  cases y <;> simp [Adj, arcW] at h ⊢ <;> grind

theorem adj_w {Θ : TestGraph ι} {i : ι} {y : TV ι} (h : Θ.Adj (.w i) y) :
    y = .u i ∨ y = .v i := by
  classical
  cases y <;> simp [Adj, arcW] at h ⊢ <;> grind

theorem adj_z {Θ : TestGraph ι} {y : TV ι} (h : Θ.Adj .z y) :
    ∃ i, y = .u i ∧ (Θ.A.head? = some i ∨ Θ.A.getLast? = some i) := by
  classical
  cases y <;> simp [Adj, arcW] at h ⊢
  grind

theorem both_of_degIn {Θ : TestGraph ι} {K : Finset (TV ι)} {x a b : TV ι}
    (h : 2 ≤ Θ.degIn K x) (hab : ∀ y ∈ K, Θ.Adj x y → y = a ∨ y = b) :
    a ∈ K ∧ b ∈ K ∧ a ≠ b := by
  classical
  unfold degIn at h
  obtain ⟨y, hy, y', hy', hne⟩ := Finset.one_lt_card.1 h
  rw [Finset.mem_filter] at hy hy'
  have h1 := hab y hy.1 (by convert hy.2)
  have h2 := hab y' hy'.1 (by convert hy'.2)
  grind

omit [DecidableEq ι] in
theorem consec_pos {l : List ι} (hl : l.Nodup) {i i' : ι} {j : ℕ} (hj : l[j]? = some i)
    (h : Consec l i i') : l[j + 1]? = some i' := by
  obtain ⟨k, hk, hk'⟩ := h
  have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hj).1 hl).1 (hj.trans hk.symm)
  rwa [this]

omit [DecidableEq ι] in
theorem consec_pos' {l : List ι} (hl : l.Nodup) {i i' : ι} {j : ℕ} (hj : l[j]? = some i)
    (h : Consec l i' i) : 1 ≤ j ∧ l[j - 1]? = some i' := by
  obtain ⟨k, hk, hk'⟩ := h
  have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hj).1 hl).1 (hj.trans hk'.symm)
  subst this
  exact ⟨by omega, hk⟩

end

end S9Bnd
end SignedPermutationSnarks
end GraphPuzzles
