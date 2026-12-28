module

public import GraphPuzzles.FrankNonStrong.StatementsOc
public import GraphPuzzles.FrankPermutation.FOrientMain
public import GraphPuzzles.FrankPermutation.FFlowMain
public import GraphPuzzles.FrankPermutation.FColourDirection
public import GraphPuzzles.FiveFlowOddness.IsoBasic

@[expose] public section

/-! # Section 4, basic facts: values of a signed assignment at the ends of an edge -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- The edges with an end at `x`. -/
def inc (G : LoopMultigraph V E) (x : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.endAt e 0 = x ∨ G.endAt e 1 = x

omit [DecidableEq V] [DecidableEq E] in
theorem at_iff {e : E} {x : V} : AtVertex G e x ↔ G.endAt e 0 = x ∨ G.endAt e 1 = x := by
  unfold AtVertex
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact .inl hi
    · exact .inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

omit [DecidableEq E] in
theorem mem_inc {e : E} {x : V} : e ∈ inc G x ↔ AtVertex G e x := by
  simp [inc, at_iff]

omit [DecidableEq V] [DecidableEq E] in
theorem joins_at {e : E} {x y : V} (h : G.Joins e x y) : AtVertex G e x ∧ AtVertex G e y := by
  rw [at_iff, at_iff]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

omit [DecidableEq V] [DecidableEq E] in
theorem joins_symm {e : E} {x y : V} (h : G.Joins e x y) : G.Joins e y x := Or.symm h

omit [DecidableEq V] [DecidableEq E] in
/-- An edge at `x` has another end. -/
theorem exists_joins {e : E} {x : V} (h : AtVertex G e x) : ∃ y, G.Joins e x y := by
  rcases at_iff.1 h with h | h
  · exact ⟨_, .inl ⟨h, rfl⟩⟩
  · exact ⟨_, .inr ⟨rfl, h⟩⟩

omit [DecidableEq V] [DecidableEq E] in
theorem joins_ne (hs : G.IsSimple) {e : E} {x y : V} (h : G.Joins e x y) : x ≠ y := by
  rintro rfl
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact hs.loopless e (h0.trans h1.symm)

omit [DecidableEq V] [DecidableEq E] in
theorem joins_edge_eq (hs : G.IsSimple) {e f : E} {x y : V} (h : G.Joins e x y)
    (h' : G.Joins f x y) : e = f := by
  apply hs.no_parallel
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  · exact h'
  · exact joins_symm h'

omit [DecidableEq V] [DecidableEq E] in
theorem joins_other {e : E} {x y z : V} (h : G.Joins e x y) (h' : G.Joins e x z) : y = z := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> simp_all

omit [DecidableEq V] [DecidableEq E] in
theorem joins_at_cases {e : E} {x y z : V} (h : G.Joins e x y) (h' : AtVertex G e z) :
    z = x ∨ z = y := by
  rcases at_iff.1 h' with h' | h' <;> rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp_all

omit [DecidableEq V] [DecidableEq E] in
theorem joins_of_at {e : E} {x y : V} (hxy : x ≠ y) (h : AtVertex G e x) (h' : AtVertex G e y) :
    G.Joins e x y := by
  obtain ⟨z, hz⟩ := exists_joins h
  rcases joins_at_cases hz h' with rfl | rfl
  · exact absurd rfl hxy
  · exact hz

/-! ### Values -/

omit [DecidableEq E] in
theorem valueAt_not {h : E → ℤ} {e : E} {x : V} (hx : ¬ AtVertex G e x) : valueAt G h e x = 0 := by
  rw [at_iff, not_or] at hx
  simp [valueAt, hx.1, hx.2]

omit [DecidableEq E] in
theorem valueAt_zero {h : E → ℤ} {e : E} {x : V} (hx : h e = 0) : valueAt G h e x = 0 := by
  simp [valueAt, hx]

omit [DecidableEq E] in
theorem valueAt_f (F U : E → ℤ) (e : E) (x : V) :
    valueAt G (fOf F U) e x = valueAt G F e x + 2 * valueAt G U e x := by
  unfold valueAt fOf
  split_ifs <;> ring

omit [DecidableEq E] in
theorem valueAt_g (F U : E → ℤ) (e : E) (x : V) :
    valueAt G (gOf F U) e x = 2 * valueAt G F e x - valueAt G U e x := by
  unfold valueAt gOf
  split_ifs <;> ring

omit [DecidableEq E] in
theorem valueAt_congr {h k : E → ℤ} {e : E} (he : h e = k e) (x : V) :
    valueAt G h e x = valueAt G k e x := by
  simp [valueAt, he]

omit [DecidableEq E] in
theorem valueAt_neg {h k : E → ℤ} {e : E} (he : h e = -k e) (x : V) :
    valueAt G h e x = -valueAt G k e x := by
  unfold valueAt
  split_ifs <;> simp [he]

omit [DecidableEq E] in
theorem valueAt_joins (hs : G.IsSimple) (h : E → ℤ) {e : E} {x y : V} (hj : G.Joins e x y) :
    valueAt G h e y = -valueAt G h e x := by
  have hne := joins_ne hs hj
  rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [valueAt, h0, h1, hne, hne.symm]

omit [DecidableEq E] in
theorem abs_valueAt {h : E → ℤ} {e : E} {x : V} (hx : AtVertex G e x) :
    |valueAt G h e x| = |h e| := by
  unfold valueAt
  rcases at_iff.1 hx with hx | hx
  · simp [hx]
  · split_ifs <;> simp

omit [DecidableEq E] in
theorem ne_zero_of_valueAt {h : E → ℤ} {e : E} {x : V} (hx : valueAt G h e x ≠ 0) : h e ≠ 0 :=
  fun h0 ↦ hx (valueAt_zero h0)

omit [DecidableEq E] in
theorem divergence_eq_sum (hs : G.IsSimple) (h : E → ℤ) (x : V) :
    divergence G h x = ∑ e, valueAt G h e x := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := hs.loopless e
  unfold valueAt
  by_cases h0 : G.endAt e 0 = x
  · have h1 : G.endAt e 1 ≠ x := fun h ↦ this (h0.trans h.symm)
    simp [h0, h1]
  · by_cases h1 : G.endAt e 1 = x <;> simp [h0, h1]

omit [DecidableEq E] in
theorem divergence_eq_inc (hs : G.IsSimple) (h : E → ℤ) (x : V) :
    divergence G h x = ∑ e ∈ inc G x, valueAt G h e x := by
  rw [divergence_eq_sum hs]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  exact valueAt_not fun h' ↦ he (mem_inc.2 h')

omit [DecidableEq E] in
/-- The total divergence is zero. -/
theorem sum_divergence (G : LoopMultigraph V E) (h : E → ℤ) : ∑ x, divergence G h x = 0 := by
  unfold divergence
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  simp [Finset.sum_sub_distrib]

theorem degreeIn_eq (hs : G.IsSimple) (F : Finset E) (x : V) :
    G.degreeIn F x = (F ∩ inc G x).card := by
  unfold degreeIn
  rw [Finset.card_filter, Finset.sum_product, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  have := hs.loopless e
  by_cases h0 : G.endAt e 0 = x
  · have h1 : G.endAt e 1 ≠ x := fun h ↦ this (h0.trans h.symm)
    simp [mem_inc, at_iff, h0, h1]
  · by_cases h1 : G.endAt e 1 = x <;> simp [mem_inc, at_iff, h0, h1]

theorem card_inc (hs : G.IsSimple) (x : V) : (inc G x).card = G.degree x := by
  have h := degreeIn_eq hs Finset.univ x
  rw [Finset.univ_inter] at h
  rw [← h]
  exact (Fintype.card_subtype (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = x)).symm

/-- Three different edges at a vertex of degree three. -/
theorem inc_eq (hs : G.IsSimple) {x : V} (hd : G.degree x = 3) {a b c : E} (ha : AtVertex G a x)
    (hb : AtVertex G b x) (hc : AtVertex G c x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    inc G x = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rwa [mem_inc]
  · rw [card_inc hs, hd, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]

theorem at_cases (hs : G.IsSimple) {x : V} (hd : G.degree x = 3) {a b c : E} (ha : AtVertex G a x)
    (hb : AtVertex G b x) (hc : AtVertex G c x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {e : E} (he : AtVertex G e x) : e = a ∨ e = b ∨ e = c := by
  have h := mem_inc.2 he
  rw [inc_eq hs hd ha hb hc hab hac hbc] at h
  simpa using h

theorem div_three (hs : G.IsSimple) {x : V} (hd : G.degree x = 3) {a b c : E} (ha : AtVertex G a x)
    (hb : AtVertex G b x) (hc : AtVertex G c x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : E → ℤ) :
    divergence G h x = valueAt G h a x + valueAt G h b x + valueAt G h c x := by
  rw [divergence_eq_inc hs, inc_eq hs hd ha hb hc hab hac hbc,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

omit [DecidableEq E] in
/-- The divergence only depends on the values at the vertex. -/
theorem div_congr (hs : G.IsSimple) {h k : E → ℤ} {x : V} (hx : ∀ e, AtVertex G e x → h e = k e) :
    divergence G h x = divergence G k x := by
  rw [divergence_eq_inc hs, divergence_eq_inc hs]
  exact Finset.sum_congr rfl fun e he ↦ valueAt_congr (hx e (mem_inc.1 he)) x

omit [DecidableEq E] in
theorem div_neg (hs : G.IsSimple) {h k : E → ℤ} {x : V} (hx : ∀ e, AtVertex G e x → h e = -k e) :
    divergence G h x = -divergence G k x := by
  rw [divergence_eq_inc hs, divergence_eq_inc hs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e he ↦ valueAt_neg (hx e (mem_inc.1 he)) x

/-- The change of the divergence if one edge is changed. -/
theorem div_update (hs : G.IsSimple) {h k : E → ℤ} {s : E} (hk : ∀ e, e ≠ s → h e = k e) (x : V) :
    divergence G h x = divergence G k x + (valueAt G h s x - valueAt G k s x) := by
  rw [divergence_eq_sum hs, divergence_eq_sum hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    ← Finset.add_sum_erase _ (fun e ↦ valueAt G k e x) (Finset.mem_univ s),
    Finset.sum_congr rfl fun e he ↦ valueAt_congr (hk e (Finset.ne_of_mem_erase he)) x]
  ring

omit [DecidableEq E] in
theorem div_f (G : LoopMultigraph V E) (F U : E → ℤ) (x : V) :
    divergence G (fOf F U) x = divergence G F x + 2 * divergence G U x := by
  unfold divergence fOf
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

omit [DecidableEq E] in
theorem div_g (G : LoopMultigraph V E) (F U : E → ℤ) (x : V) :
    divergence G (gOf F U) x = 2 * divergence G F x - divergence G U x := by
  unfold divergence gOf
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

/-! ### Tails, heads and deletable arcs -/

omit [DecidableEq E] in
theorem tail_of_pos (hs : G.IsSimple) {h : E → ℤ} {e : E} {x : V} (hx : 0 < valueAt G h e x) :
    tail G (orientationOf h) e = x := by
  have hl := hs.loopless e
  rcases FFlow.ends_cases G h e with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ <;> rw [h2] <;>
    unfold valueAt at hx <;> split_ifs at hx with h3 h4 <;> first | assumption | omega

omit [DecidableEq E] in
theorem head_of_neg (hs : G.IsSimple) {h : E → ℤ} {e : E} {x : V} (hx : valueAt G h e x < 0) :
    head G (orientationOf h) e = x := by
  have hl := hs.loopless e
  rcases FFlow.ends_cases G h e with ⟨h1, -, h2, -⟩ | ⟨h1, -, h2, -⟩ <;> rw [h2] <;>
    unfold valueAt at hx <;> split_ifs at hx with h3 h4 <;> first | assumption | omega

/-- **Lemma 2.7 for `k = 5`**, with the local test expressed by values at the two ends. -/
theorem deletable_of (hunit : UnitStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    {h : E → ℤ} (h0 : ∀ e, h e ≠ 0) (hst : IsStrong G (orientationOf h)) {e a b : E} {x y : V}
    (hj : G.Joins e x y) (hx : 0 < valueAt G h e x) (hae : a ≠ e) (ha : 0 < valueAt G h a x)
    (hbe : b ≠ e) (hb : valueAt G h b y < 0)
    (hdiv : ∀ S : Finset V, x ∈ S → y ∉ S → |h e| - 3 ≤ ∑ v ∈ S, divergence G h v) :
    IsDeletable G (orientationOf h) e := by
  have hs := hG.simple
  have ht := tail_of_pos hs hx
  have hy : valueAt G h e y < 0 := by rw [valueAt_joins hs h hj]; omega
  have hh := head_of_neg hs hy
  refine hunit V E G 5 hG (by norm_num) h5 h h0 hst e
    ⟨⟨a, hae, by rw [ht, tail_of_pos hs ha]⟩, ⟨b, hbe, by rw [hh, head_of_neg hs hb]⟩⟩ ?_
  rw [ht, hh]
  intro S h1 h2
  have := hdiv S h1 h2
  push_cast
  omega

/-- A unit edge with divergence zero at both ends is deletable (Lemmas 2.7 and 2.8). -/
theorem deletable_unit (hunit : UnitStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    {h : E → ℤ} (h0 : ∀ e, h e ≠ 0) (hst : IsStrong G (orientationOf h)) {e : E}
    (he : |h e| = 1) (hz : ∀ x, AtVertex G e x → divergence G h x = 0)
    (hdiv : ∀ S : Finset V, -2 ≤ ∑ v ∈ S, divergence G h v) :
    IsDeletable G (orientationOf h) e := by
  have hl := FFlow.unitLocalStatement V E G h hG.cubic h0 e he
  refine hunit V E G 5 hG (by norm_num) h5 h h0 hst e
    ⟨hl.1 (hz _ ⟨_, rfl⟩), hl.2 (hz _ ⟨_, rfl⟩)⟩ ?_
  intro S _ _
  have := hdiv S
  rw [he]
  push_cast
  omega

/-! ### Sums over a vertex set without outgoing edges -/

omit [DecidableEq E] in
/-- If no edge of `M` leaves `K` and `s` takes opposite values at the ends of the edges of `M`, the
sum of `s` over `K`, weighted by the degrees in `M`, vanishes. -/
theorem sum_weighted (M : Finset E) (K : Finset V) (s : V → ℤ)
    (hK : ∀ e ∈ M, ¬ Crosses G K e) (hM : ∀ e ∈ M, s (G.endAt e 0) + s (G.endAt e 1) = 0) :
    ∑ x ∈ K, s x * (G.degreeIn M x : ℤ) = 0 := by
  have hdeg : ∀ x, (G.degreeIn M x : ℤ) = ∑ e ∈ M, ((if G.endAt e 0 = x then (1 : ℤ) else 0) +
      if G.endAt e 1 = x then 1 else 0) := fun x ↦ by
    unfold degreeIn
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    exact Finset.sum_congr rfl fun e _ ↦ by rw [Fin.sum_univ_two]
  simp only [hdeg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq]
  have h1 := hK e he
  have h2 := hM e he
  unfold Crosses at h1
  by_cases h3 : G.endAt e 0 ∈ K <;> by_cases h4 : G.endAt e 1 ∈ K <;> simp_all

omit [DecidableEq E] in
/-- If no edge of `M` leaves `K`, the sum of the degrees in `M` over `K` is even. -/
theorem even_sum_degreeIn (M : Finset E) (K : Finset V) (hK : ∀ e ∈ M, ¬ Crosses G K e) :
    Even (∑ x ∈ K, G.degreeIn M x) := by
  have h := Forest.sum_boundary G K M
  have hempty : M.filter (Crosses G K) = ∅ := Finset.filter_eq_empty_iff.2 hK
  rw [hempty, Finset.card_empty, Nat.cast_zero] at h
  refine (ZMod.natCast_eq_zero_iff_even).1 ?_
  rw [Nat.cast_sum]
  exact (Finset.sum_congr rfl fun x _ ↦ G.degreeIn_cast M x).trans h

end Oc
end FrankNonStrong
end GraphPuzzles
