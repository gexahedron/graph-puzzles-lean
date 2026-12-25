module

public import GraphPuzzles.EvenCycles.BridgePath5
public import GraphPuzzles.EvenCycles.AlgoCost

@[expose] public section

/-!
# Lemma 7.1, part 1: bit vectors, the adjacency encoding, components

The programs of Lemma 7.1 work on a cubic frame over `ℕ` whose active vertices are
`0, …, n - 1` (`AdjEnc F n adj`: `adj[k]` is the bit vector of the neighbours of `k`).
Vertex sets are bit vectors; `dec n S` is the set of the bits of `S` below `n`.

`cyCompV n adj A a b s` is the component of `s` in the subgraph induced by `A` from which the
edge `ab` is deleted (no edge is deleted when `a = b = n`), computed by `n` passes of
neighbourhood expansion. Its specification (`comp_*`): it contains `s`, lies in `A`, is
connected, is closed under the remaining adjacencies inside `A`, and is the smallest such set
and contains every connected set through `s` that does not use the edge `ab`.
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### Bit vectors as sets -/

/-- The set of bits of `S` below `n`. -/
def dec (n S : ℕ) : Finset ℕ := (Finset.range n).filter fun k => S.testBit k = true

/-- Bitwise difference `S ∖ T`. -/
def sd (S T : ℕ) : ℕ := S ^^^ (S &&& T)

theorem testBit_sd (S T k : ℕ) : (sd S T).testBit k = (S.testBit k && !T.testBit k) := by
  unfold sd
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases S.testBit k <;> cases T.testBit k <;> rfl

variable {n : ℕ}

@[simp] theorem mem_dec {S k : ℕ} : k ∈ dec n S ↔ k < n ∧ S.testBit k = true := by
  simp [dec]

theorem dec_subset_range (S : ℕ) : dec n S ⊆ Finset.range n := Finset.filter_subset _ _

theorem card_dec_le (S : ℕ) : (dec n S).card ≤ n := by
  have := Finset.card_le_card (dec_subset_range (n := n) S); simpa using this

theorem dec_and (S T : ℕ) : dec n (S &&& T) = dec n S ∩ dec n T := by
  ext k; simp [Nat.testBit_and]; tauto

theorem dec_or (S T : ℕ) : dec n (S ||| T) = dec n S ∪ dec n T := by
  ext k; simp [Nat.testBit_or]; tauto

theorem dec_sd (S T : ℕ) : dec n (sd S T) = dec n S \ dec n T := by
  ext k; simp [testBit_sd]; tauto

theorem dec_single {k : ℕ} (hk : k < n) : dec n (2 ^ k) = {k} := by
  ext j; simp [Nat.testBit_two_pow]; constructor
  · rintro ⟨-, rfl⟩; rfl
  · rintro rfl; exact ⟨hk, rfl⟩

theorem dec_full : dec n (2 ^ n - 1) = Finset.range n := by
  ext j; simp [Nat.testBit_two_pow_sub_one]

theorem dec_zero : dec n 0 = ∅ := by ext; simp

theorem testBit_of_lt {S k : ℕ} (hS : S < 2 ^ n) (h : S.testBit k = true) : k < n := by
  by_contra hk
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega)
    (Nat.le_of_not_lt hk)))
  rw [this] at h; exact absurd h (by simp)

theorem eq_of_dec_eq {S T : ℕ} (hS : S < 2 ^ n) (hT : T < 2 ^ n) (h : dec n S = dec n T) :
    S = T := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have h1 : k ∈ dec n S ↔ k ∈ dec n T := by rw [h]
    simp only [mem_dec, hk, true_and] at h1
    cases hs : S.testBit k <;> cases ht : T.testBit k <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega)
      (Nat.le_of_not_lt hk))), Nat.testBit_lt_two_pow (lt_of_lt_of_le hT
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))]

theorem eq_zero_of_dec {S : ℕ} (hS : S < 2 ^ n) (h : dec n S = ∅) : S = 0 :=
  eq_of_dec_eq hS (Nat.two_pow_pos n) (h.trans dec_zero.symm)

theorem and_lt {S T : ℕ} (hS : S < 2 ^ n) : S &&& T < 2 ^ n :=
  lt_of_le_of_lt Nat.and_le_left hS

theorem and_lt' {S T : ℕ} (hT : T < 2 ^ n) : S &&& T < 2 ^ n :=
  lt_of_le_of_lt Nat.and_le_right hT

theorem sd_lt {S T : ℕ} (hS : S < 2 ^ n) : sd S T < 2 ^ n :=
  Nat.xor_lt_two_pow hS (and_lt hS)

theorem or_lt {S T : ℕ} (hS : S < 2 ^ n) (hT : T < 2 ^ n) : S ||| T < 2 ^ n :=
  Nat.or_lt_two_pow hS hT

theorem single_lt {k : ℕ} (hk : k < n) : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by omega) hk

theorem full_lt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) (by omega)

/-- Subset test. -/
theorem dec_subset_iff {S T : ℕ} (hS : S < 2 ^ n) : dec n S ⊆ dec n T ↔ S &&& T = S := by
  constructor
  · intro h
    apply eq_of_dec_eq (and_lt hS) hS
    rw [dec_and]; exact Finset.inter_eq_left.mpr h
  · intro h
    rw [← h, dec_and]; exact Finset.inter_subset_right

/-- Disjointness test. -/
theorem disjoint_dec_iff {S T : ℕ} (hS : S < 2 ^ n) : Disjoint (dec n S) (dec n T) ↔ S &&& T = 0 := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← dec_and]
  exact ⟨eq_zero_of_dec (and_lt hS), fun h => by rw [h, dec_zero]⟩

theorem testBit_log2_mem {S : ℕ} (hS : S < 2 ^ n) (h : S ≠ 0) : S.log2 ∈ dec n S := by
  have := Nat.testBit_log2 h
  exact mem_dec.mpr ⟨testBit_of_lt hS this, this⟩

theorem ne_zero_of_mem {S k : ℕ} (h : k ∈ dec n S) : S ≠ 0 := by
  rintro rfl; simp at h

/-! ### Frames on `ℕ` and the adjacency encoding -/

/-- Adjacency in a frame. -/
def fadj (F : Frame ℕ) (a b : ℕ) : Prop := ∃ i : Fin 3, (F.mate (a, i)).1 = b

theorem fadj_symm {F : Frame ℕ} {a b : ℕ} (h : fadj F a b) : fadj F b a := by
  obtain ⟨i, hi⟩ := h
  refine ⟨(F.mate (a, i)).2, ?_⟩
  have : (b, (F.mate (a, i)).2) = F.mate (a, i) := by rw [← hi]
  rw [this, F.mate_mate]

/-- **The adjacency encoding**: the active vertices are `0, …, n - 1` and `adj[k]` is the
bit vector of the neighbours of `k`. -/
structure AdjEnc (F : Frame ℕ) (n : ℕ) (adj : List ℕ) : Prop where
  cub : F.Cubic
  vs : F.vs = Finset.range n
  len : adj.length = n
  bit : ∀ k < n, ∀ l, (adj.getD k 0).testBit l = true ↔ fadj F k l

/-- The neighbour vector of `k`. -/
def nb (adj : List ℕ) (k : ℕ) : ℕ := adj.getD k 0

variable {F : Frame ℕ} {adj : List ℕ}

theorem fadj_lt (he : AdjEnc F n adj) {a b : ℕ} (ha : a < n) (h : fadj F a b) : b < n := by
  obtain ⟨i, rfl⟩ := h
  have := F.mate_vs (a, i) (by rw [he.vs]; exact Finset.mem_range.mpr ha)
  rw [he.vs] at this; exact Finset.mem_range.mp this

theorem mem_vs (he : AdjEnc F n adj) {a : ℕ} : a ∈ F.vs ↔ a < n := by
  rw [he.vs, Finset.mem_range]

theorem testBit_nb (he : AdjEnc F n adj) {k : ℕ} (hk : k < n) (l : ℕ) :
    (nb adj k).testBit l = true ↔ fadj F k l := he.bit k hk l

theorem nb_lt (he : AdjEnc F n adj) (k : ℕ) : nb adj k < 2 ^ n := by
  by_cases hk : k < n
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_contra h
    have := fadj_lt he hk ((testBit_nb he hk i).mp (by simpa using h))
    omega
  · have : nb adj k = 0 := by
      unfold nb; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [he.len]; omega)]
      rfl
    rw [this]; exact Nat.two_pow_pos n

theorem mem_dec_nb (he : AdjEnc F n adj) {k l : ℕ} (hk : k < n) :
    l ∈ dec n (nb adj k) ↔ fadj F k l := by
  rw [mem_dec, testBit_nb he hk]
  exact ⟨fun h => h.2, fun h => ⟨fadj_lt he hk h, h⟩⟩

theorem fadj_irrefl (he : AdjEnc F n adj) {k : ℕ} (hk : k < n) : ¬ fadj F k k := by
  rintro ⟨i, hi⟩
  have hv := (mem_vs he).mpr hk
  exact F.loopless (k, i) hv (he.cub _ hv) hi

/-! ### Degrees through neighbours -/

theorem dg_pos_iff {A : Finset ℕ} {v : ℕ} : 0 < F.dg A v ↔ ∃ u ∈ A, fadj F v u := by
  rw [Frame.dg_pos]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨_, hi, i, rfl⟩
  · rintro ⟨u, hu, i, rfl⟩; exact ⟨i, hu⟩

/-- A set of neighbours of `v` inside `A` gives a lower bound for `dg A v`. -/
theorem card_le_dg {A S : Finset ℕ} {v : ℕ} (hSA : S ⊆ A) (hS : ∀ u ∈ S, fadj F v u) :
    S.card ≤ F.dg A v := by
  classical
  choose f hf using hS
  refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ S then f u h else 0) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe] at hu
    simp only [dite_eq_left hu, Finset.mem_coe, Frame.mem_dg_filter]
    rw [hf u hu]; exact hSA hu
  · intro u hu u' hu' h
    simp only [Finset.mem_coe] at hu hu'
    simp only [dite_eq_left hu, dite_eq_left hu'] at h
    rw [← hf u hu, ← hf u' hu', h]

/-- If every neighbour of `v` inside `A` lies in `S`, then `dg A v ≤ |S|` (simple frames). -/
theorem dg_le_card (hs : F.Simple) {A S : Finset ℕ} {v : ℕ} (hv : v ∈ F.vs)
    (hS : ∀ u ∈ A, fadj F v u → u ∈ S) : F.dg A v ≤ S.card := by
  refine Finset.card_le_card_of_injOn (fun i => (F.mate (v, i)).1) ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    exact hS _ hi ⟨i, rfl⟩
  · intro i _ j _ h
    by_contra hij
    exact hs v hv i j hij h

/-- In a simple cubic frame a vertex has exactly three neighbours. -/
theorem dg_vs_three (he : AdjEnc F n adj) {v : ℕ} (hv : v < n) : F.dg F.vs v = 3 :=
  Frame.dg_vs ((mem_vs he).mpr hv)

/-! ### One expansion pass, with an excluded edge -/

/-- The neighbours of `k`, without the edge `ab`. -/
def nbEx (adj : List ℕ) (a b k : ℕ) : ℕ :=
  if k = a then sd (nb adj k) (2 ^ b) else if k = b then sd (nb adj k) (2 ^ a) else nb adj k

/-- Adjacency without the edge `ab`. -/
def exAdj (F : Frame ℕ) (a b x y : ℕ) : Prop :=
  fadj F x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)

theorem testBit_nbEx (he : AdjEnc F n adj) {a b k : ℕ} (hk : k < n) (y : ℕ) :
    (nbEx adj a b k).testBit y = true ↔ exAdj F a b k y := by
  unfold nbEx exAdj
  by_cases h1 : k = a
  · rw [ite_eq_left h1, testBit_sd, Nat.testBit_two_pow, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, testBit_nb he hk]
    constructor
    · rintro ⟨h, hb⟩
      refine ⟨h, fun h' => hb h'.2.symm, ?_⟩
      rintro ⟨-, rfl⟩
      subst h1
      exact fadj_irrefl he hk h
    · rintro ⟨h, h2, -⟩; exact ⟨h, fun h' => h2 ⟨h1, h'.symm⟩⟩
  · by_cases h2 : k = b
    · rw [ite_eq_right h1, ite_eq_left h2, testBit_sd, Nat.testBit_two_pow, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, testBit_nb he hk]
      constructor
      · rintro ⟨h, ha⟩; exact ⟨h, fun h' => h1 h'.1, fun h' => ha h'.2.symm⟩
      · rintro ⟨h, -, h3⟩; exact ⟨h, fun h' => h3 ⟨h2, h'.symm⟩⟩
    · rw [ite_eq_right h1, ite_eq_right h2, testBit_nb he hk]
      constructor
      · intro h; exact ⟨h, fun h' => h1 h'.1, fun h' => h2 h'.1⟩
      · exact fun h => h.1

theorem nbEx_lt (he : AdjEnc F n adj) (a b k : ℕ) : nbEx adj a b k < 2 ^ n := by
  unfold nbEx
  split
  · exact sd_lt (nb_lt he k)
  · split
    · exact sd_lt (nb_lt he k)
    · exact nb_lt he k

/-- The step of a pass at vertex `k`. -/
def expStep (adj : List ℕ) (A a b R acc k : ℕ) : ℕ :=
  if R.testBit k then acc ||| (nbEx adj a b k &&& A) else acc

/-- One pass: add the remaining neighbours inside `A` of all vertices of `R`. -/
def expandV (n : ℕ) (adj : List ℕ) (A a b R : ℕ) : ℕ :=
  (List.range n).foldl (expStep adj A a b R) R

theorem testBit_foldl_expStep (A a b R : ℕ) (l : List ℕ) (acc y : ℕ) :
    (l.foldl (expStep adj A a b R) acc).testBit y = true ↔
      acc.testBit y = true ∨ ∃ k ∈ l, R.testBit k = true ∧
        (nbEx adj a b k).testBit y = true ∧ A.testBit y = true := by
  induction l generalizing acc with
  | nil => simp
  | cons k l ih =>
    rw [List.foldl_cons, ih]
    unfold expStep
    by_cases hk : R.testBit k = true
    · simp only [hk, ite_true, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨k', hk', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inl rfl, hk, h⟩
        · exact Or.inr ⟨k', Or.inr hk', h⟩
      · rintro (h | ⟨k', rfl | hk', h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h.2)
        · exact Or.inr ⟨k', hk', h⟩
    · simp only [hk, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · rintro (h | ⟨k', hk', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k', Or.inr hk', h⟩
      · rintro (h | ⟨k', rfl | hk', h⟩)
        · exact Or.inl h
        · exact absurd h.1 hk
        · exact Or.inr ⟨k', hk', h⟩

theorem testBit_expandV (A a b R y : ℕ) :
    (expandV n adj A a b R).testBit y = true ↔
      R.testBit y = true ∨ ∃ k < n, R.testBit k = true ∧
        (nbEx adj a b k).testBit y = true ∧ A.testBit y = true := by
  unfold expandV
  rw [testBit_foldl_expStep]
  simp

theorem expandV_lt (he : AdjEnc F n adj) {A a b R : ℕ} (hR : R < 2 ^ n) :
    expandV n adj A a b R < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  rcases (testBit_expandV A a b R i).mp (by simpa using h) with h' | ⟨k, -, -, h', -⟩
  · exact absurd (testBit_of_lt hR h') (by omega)
  · exact absurd (testBit_of_lt (nbEx_lt he a b k) h') (by omega)

theorem dec_expandV_mono (A a b R : ℕ) : dec n R ⊆ dec n (expandV n adj A a b R) := by
  intro y hy
  rw [mem_dec] at hy ⊢
  exact ⟨hy.1, (testBit_expandV A a b R y).mpr (Or.inl hy.2)⟩

/-! ### Iteration to a fixed point -/

/-- An inflationary map on bit vectors below `2 ^ n` is stable after `n` iterations. -/
theorem iterate_fix (f : ℕ → ℕ) (hlt : ∀ R, R < 2 ^ n → f R < 2 ^ n)
    (hmono : ∀ R, dec n R ⊆ dec n (f R)) {R : ℕ} (hR : R < 2 ^ n) :
    f (f^[n] R) = f^[n] R := by
  have hlt' : ∀ k, f^[k] R < 2 ^ n := by
    intro k; induction k with
    | zero => exact hR
    | succ k ih => rw [Function.iterate_succ_apply']; exact hlt _ ih
  have hstep : ∃ k ≤ n, f^[k + 1] R = f^[k] R := by
    by_contra hc
    push Not at hc
    have hgrow : ∀ k ≤ n + 1, k ≤ (dec n (f^[k] R)).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h1 := ih (by omega)
        have hne := hc k (by omega)
        have hsub : dec n (f^[k] R) ⊆ dec n (f^[k + 1] R) := by
          rw [Function.iterate_succ_apply']; exact hmono _
        have hss : dec n (f^[k] R) ⊂ dec n (f^[k + 1] R) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne ?_⟩
          exact eq_of_dec_eq (hlt' _) (hlt' _) h.symm
        have := Finset.card_lt_card hss
        omega
    have := hgrow (n + 1) le_rfl
    have := card_dec_le (n := n) (f^[n + 1] R)
    omega
  obtain ⟨k, hk, hfix⟩ := hstep
  have hall : ∀ m, f^[k + m] R = f^[k] R := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' f k,
        hfix]
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [← Function.iterate_succ_apply' f, show (k + m).succ = k + (m + 1) by omega, hall, hall]

/-! ### Components -/

/-- **The component** of `s` in `G[A] − ab`: `n` passes from `{s}`. -/
def cyCompV (n : ℕ) (adj : List ℕ) (A a b s : ℕ) : ℕ := (expandV n adj A a b)^[n] (2 ^ s)

section Comp

variable (he : AdjEnc F n adj) {A a b s : ℕ} (hs : s ∈ dec n A)
include he hs

theorem iter_lt (k : ℕ) : (expandV n adj A a b)^[k] (2 ^ s) < 2 ^ n := by
  induction k with
  | zero => exact single_lt (mem_dec.mp hs).1
  | succ k ih => rw [Function.iterate_succ_apply']; exact expandV_lt he ih

theorem cyCompV_lt : cyCompV n adj A a b s < 2 ^ n := iter_lt he hs n

theorem iter_sub (k : ℕ) : dec n ((expandV n adj A a b)^[k] (2 ^ s)) ⊆ dec n A := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, dec_single (mem_dec.mp hs).1]
    exact Finset.singleton_subset_iff.mpr hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro y hy
    rw [mem_dec] at hy
    rcases (testBit_expandV A a b _ y).mp hy.2 with h | ⟨k', -, -, -, h⟩
    · exact ih (mem_dec.mpr ⟨hy.1, h⟩)
    · exact mem_dec.mpr ⟨hy.1, h⟩

theorem comp_sub : dec n (cyCompV n adj A a b s) ⊆ dec n A := iter_sub he hs n

theorem iter_mem (k : ℕ) : s ∈ dec n ((expandV n adj A a b)^[k] (2 ^ s)) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, dec_single (mem_dec.mp hs).1]; exact Finset.mem_singleton_self s
  | succ k ih => rw [Function.iterate_succ_apply']; exact dec_expandV_mono A a b _ ih

theorem comp_mem : s ∈ dec n (cyCompV n adj A a b s) := iter_mem he hs n

theorem iter_rconn (k : ℕ) : F.RConn (dec n ((expandV n adj A a b)^[k] (2 ^ s))) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, dec_single (mem_dec.mp hs).1]; exact Frame.rconn_singleton s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set R := (expandV n adj A a b)^[k] (2 ^ s)
    have e : dec n (expandV n adj A a b R) = dec n R ∪ (dec n (expandV n adj A a b R) \ dec n R) :=
      (Finset.union_sdiff_of_subset (dec_expandV_mono A a b R)).symm
    rw [e]
    refine ih.union fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
    rw [mem_dec] at hy1
    rcases (testBit_expandV A a b R y).mp hy1.2 with h | ⟨k', hk', hR, hnb, -⟩
    · exact absurd (mem_dec.mpr ⟨hy1.1, h⟩) hy2
    · have := ((testBit_nbEx he hk' y).mp hnb).1
      exact dg_pos_iff.mpr ⟨k', mem_dec.mpr ⟨hk', hR⟩, fadj_symm this⟩

theorem comp_rconn : F.RConn (dec n (cyCompV n adj A a b s)) := iter_rconn he hs n

/-- The component is closed under the remaining adjacencies inside `A`. -/
theorem comp_closed {x y : ℕ} (hx : x ∈ dec n (cyCompV n adj A a b s)) (hy : y ∈ dec n A)
    (hxy : exAdj F a b x y) : y ∈ dec n (cyCompV n adj A a b s) := by
  have hfix := iterate_fix (n := n) (expandV n adj A a b) (fun R hR => expandV_lt he hR)
    (dec_expandV_mono A a b) (single_lt (mem_dec.mp hs).1)
  rw [cyCompV, ← hfix]
  rw [mem_dec] at hx hy ⊢
  refine ⟨hy.1, (testBit_expandV A a b _ y).mpr (Or.inr ⟨x, hx.1, hx.2, ?_, hy.2⟩)⟩
  exact (testBit_nbEx he hx.1 y).mpr hxy

/-- The component is contained in every closed set through `s`. -/
theorem comp_min {Y : Finset ℕ} (hsY : s ∈ Y)
    (hY : ∀ x ∈ Y, ∀ y ∈ dec n A, exAdj F a b x y → y ∈ Y) :
    dec n (cyCompV n adj A a b s) ⊆ Y := by
  have key : ∀ k, dec n ((expandV n adj A a b)^[k] (2 ^ s)) ⊆ Y := by
    intro k; induction k with
    | zero =>
      rw [Function.iterate_zero_apply, dec_single (mem_dec.mp hs).1]
      exact Finset.singleton_subset_iff.mpr hsY
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro y hy
      rw [mem_dec] at hy
      rcases (testBit_expandV A a b _ y).mp hy.2 with h | ⟨k', hk', hR, hnb, hA⟩
      · exact ih (mem_dec.mpr ⟨hy.1, h⟩)
      · exact hY k' (ih (mem_dec.mpr ⟨hk', hR⟩)) y (mem_dec.mpr ⟨hy.1, hA⟩)
          ((testBit_nbEx he hk' y).mp hnb)
  exact key n

/-- The component contains every connected set through `s` that does not use the edge `ab`. -/
theorem comp_max {Y : Finset ℕ} (hYA : Y ⊆ dec n A) (hsY : s ∈ Y) (hYc : F.RConn Y)
    (hYe : ∀ x ∈ Y, ∀ y ∈ Y, fadj F x y → exAdj F a b x y) :
    Y ⊆ dec n (cyCompV n adj A a b s) := by
  classical
  by_contra hc
  set X := dec n (cyCompV n adj A a b s)
  set T := Y.filter (· ∈ X)
  have hT : T ⊆ Y := Finset.filter_subset _ _
  have hTne : T.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hsY, comp_mem he hs⟩⟩
  have hTY : T ≠ Y := by
    intro h; apply hc; intro y hy; rw [← h] at hy; exact (Finset.mem_filter.mp hy).2
  obtain ⟨d, hd⟩ := hYc T hT hTne hTY
  obtain ⟨hd1, hd2⟩ := Frame.mem_drt.mp hd
  obtain ⟨hd3, hd4⟩ := Finset.mem_sdiff.mp hd2
  obtain ⟨hdY, hdX⟩ := Finset.mem_filter.mp hd1
  have hadj : fadj F d.1 (F.mate d).1 := ⟨d.2, rfl⟩
  exact hd4 (Finset.mem_filter.mpr ⟨hd3, comp_closed he hs hdX (hYA hd3)
    (hYe _ hdY _ hd3 hadj)⟩)

end Comp

/-! ### Components without an excluded edge -/

theorem exAdj_none {x y : ℕ} (hx : x < n) (h : fadj F x y) :
    exAdj F n n x y :=
  ⟨h, fun h' => by omega, fun h' => by omega⟩

/-- The component of `s` in `G[A]` is closed: no edge leaves it inside `A`. -/
theorem comp_drt_empty (he : AdjEnc F n adj) {A s : ℕ} (hs : s ∈ dec n A) :
    F.drt (dec n (cyCompV n adj A n n s)) (dec n A \ dec n (cyCompV n adj A n n s)) = ∅ := by
  ext d
  simp only [Frame.mem_drt, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
  intro hd hA hX
  exact hX (comp_closed he hs hd hA (exAdj_none (mem_dec.mp hd).1 ⟨d.2, rfl⟩))

theorem comp_max' (he : AdjEnc F n adj) {A s : ℕ} (hs : s ∈ dec n A) {Y : Finset ℕ}
    (hYA : Y ⊆ dec n A) (hsY : s ∈ Y) (hYc : F.RConn Y) :
    Y ⊆ dec n (cyCompV n adj A n n s) :=
  comp_max he hs hYA hsY hYc fun _ hx _ _ h =>
    exAdj_none (mem_dec.mp (hYA hx)).1 h

end GraphPuzzles.EvenCycles.Algo
