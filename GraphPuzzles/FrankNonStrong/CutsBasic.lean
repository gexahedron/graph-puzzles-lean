module

public import GraphPuzzles.FrankNonStrong.StatementsCuts
public import GraphPuzzles.FiveFlowOddness.ShoreMain
public import GraphPuzzles.FiveFlowOddness.FrameTerminal

@[expose] public section

/-!
# Lane `cuts`: counting edges between vertex sets

`ec G F X Y` is the number of edges of `F` with one end in `X` and the other in `Y`, where an edge
with both ends in `X ∩ Y` counts twice. It is additive in both sets, so that every cut is a sum over
the parts of a partition, and equation (3) (`nh:sum`) and its relatives are linear arithmetic.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The number of edges of `F` from `X` to `Y`; an edge inside `X ∩ Y` counts twice. -/
def ec (G : LoopMultigraph V E) (F : Finset E) (X Y : Finset V) : ℕ :=
  ∑ e ∈ F, ((if G.endAt e 0 ∈ X ∧ G.endAt e 1 ∈ Y then 1 else 0) +
    if G.endAt e 0 ∈ Y ∧ G.endAt e 1 ∈ X then 1 else 0)

variable {G : LoopMultigraph V E} {F : Finset E}

omit [DecidableEq E] in
theorem ec_comm (X Y : Finset V) : ec G F X Y = ec G F Y X := by
  unfold ec
  exact Finset.sum_congr rfl fun e _ ↦ add_comm _ _

omit [DecidableEq E] in
theorem ec_union (X : Finset V) {Y Z : Finset V} (h : Disjoint Y Z) :
    ec G F X (Y ∪ Z) = ec G F X Y + ec G F X Z := by
  unfold ec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h0 : G.endAt e 0 ∈ Y → G.endAt e 0 ∉ Z := fun a b ↦ Finset.disjoint_left.mp h a b
  have h1 : G.endAt e 1 ∈ Y → G.endAt e 1 ∉ Z := fun a b ↦ Finset.disjoint_left.mp h a b
  by_cases a0 : G.endAt e 0 ∈ X <;> by_cases a1 : G.endAt e 1 ∈ X <;>
    by_cases b0 : G.endAt e 0 ∈ Y <;> by_cases b1 : G.endAt e 1 ∈ Y <;>
    by_cases c0 : G.endAt e 0 ∈ Z <;> by_cases c1 : G.endAt e 1 ∈ Z <;> simp_all

omit [DecidableEq E] in
theorem ec_split (X Y Z : Finset V) : ec G F X Y = ec G F X (Y ∩ Z) + ec G F X (Y \ Z) := by
  rw [← ec_union X (Finset.disjoint_sdiff_inter Y Z).symm]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

omit [DecidableEq E] in
/-- The count from `X` to a subset and to the rest. -/
theorem ec_sub (X : Finset V) {Y Z : Finset V} (h : Z ⊆ Y) :
    ec G F X Y = ec G F X Z + ec G F X (Y \ Z) := by
  rw [ec_split X Y Z, Finset.inter_eq_right.mpr h]

omit [DecidableEq E] in
theorem ec_mono (X : Finset V) {Y Z : Finset V} (h : Z ⊆ Y) : ec G F X Z ≤ ec G F X Y := by
  rw [ec_sub X h]; omega

omit [DecidableEq E] in
theorem ec_empty (X : Finset V) : ec G F X ∅ = 0 := by simp [ec]

omit [DecidableEq E] in
theorem ec_sum (X Y : Finset V) : ec G F X Y = ∑ y ∈ Y, ec G F X {y} := by
  induction Y using Finset.induction_on with
  | empty => simp [ec_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← ec_union X (Finset.disjoint_singleton_left.mpr ha)]
    rfl

omit [DecidableEq E] in
theorem ec_sum_left (X Y : Finset V) : ec G F X Y = ∑ x ∈ X, ec G F {x} Y := by
  rw [ec_comm, ec_sum]
  exact Finset.sum_congr rfl fun x _ ↦ ec_comm _ _

omit [DecidableEq E] in
theorem ec_even (X : Finset V) : Even (ec G F X X) := by
  unfold ec
  exact ⟨∑ e ∈ F, if G.endAt e 0 ∈ X ∧ G.endAt e 1 ∈ X then 1 else 0, Finset.sum_add_distrib⟩

omit [DecidableEq E] in
theorem ec_single_univ (x : V) : ec G F {x} Finset.univ = G.degreeIn F x := by
  rw [Frame.degreeIn_eq_sum]
  unfold ec
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp

omit [DecidableEq E] in
theorem ec_compl (X : Finset V) : ec G Finset.univ X Xᶜ = cutCard G X := by
  unfold ec cutCard
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold Crosses
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1]

omit [DecidableEq E] in
theorem ec_pos {X Y : Finset V} :
    0 < ec G F X Y ↔ ∃ e ∈ F, ∃ x ∈ X, ∃ y ∈ Y, G.Joins e x y := by
  unfold ec
  rw [Finset.sum_pos_iff]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    by_cases h1 : G.endAt e 0 ∈ X ∧ G.endAt e 1 ∈ Y
    · exact ⟨_, h1.1, _, h1.2, .inl ⟨rfl, rfl⟩⟩
    · by_cases h2 : G.endAt e 0 ∈ Y ∧ G.endAt e 1 ∈ X
      · exact ⟨_, h2.2, _, h2.1, .inr ⟨rfl, rfl⟩⟩
      · simp [h1, h2] at h
  · rintro ⟨x, hx, y, hy, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ <;> simp [h0, h1, hx, hy]

omit [DecidableEq E] in
theorem ec_zero {X Y : Finset V} (h : ec G F X Y = 0) {e : E} (he : e ∈ F) {x y : V} (hx : x ∈ X)
    (hy : y ∈ Y) : ¬ G.Joins e x y := fun hj ↦ by
  have := ec_pos.mpr ⟨e, he, x, hx, y, hy, hj⟩
  omega

omit [DecidableEq E] in
theorem isNbr_iff {x y : V} : IsNbr G x y ↔ 0 < ec G Finset.univ {x} {y} := by
  rw [ec_pos]
  simp [IsAnchor]

omit [DecidableEq E] in
theorem ec_le_one (hs : G.IsSimple) (x y : V) : ec G F {x} {y} ≤ 1 := by
  have h : ∀ e, ((if G.endAt e 0 ∈ ({x} : Finset V) ∧ G.endAt e 1 ∈ ({y} : Finset V) then 1 else 0) +
      if G.endAt e 0 ∈ ({y} : Finset V) ∧ G.endAt e 1 ∈ ({x} : Finset V) then 1 else 0) =
      if (G.endAt e 0 = x ∧ G.endAt e 1 = y) ∨ (G.endAt e 0 = y ∧ G.endAt e 1 = x)
        then 1 else 0 := by
    intro e
    have := hs.1 e
    simp only [Finset.mem_singleton]
    have hn : ¬ ((G.endAt e 0 = x ∧ G.endAt e 1 = y) ∧ G.endAt e 0 = y ∧ G.endAt e 1 = x) :=
      fun a ↦ this (a.1.1.trans a.2.2.symm)
    split_ifs <;> first | rfl | tauto
  unfold ec
  simp only [h]
  rw [← Finset.card_filter, Finset.card_le_one]
  intro a ha b hb
  have ha := (Finset.mem_filter.mp ha).2
  have hb := (Finset.mem_filter.mp hb).2
  rcases ha with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hb with ⟨b0, b1⟩ | ⟨b0, b1⟩
  · exact hs.2 a b (.inl ⟨b0.trans a0.symm, b1.trans a1.symm⟩)
  · exact hs.2 a b (.inr ⟨b0.trans a1.symm, b1.trans a0.symm⟩)
  · exact hs.2 a b (.inr ⟨b0.trans a1.symm, b1.trans a0.symm⟩)
  · exact hs.2 a b (.inl ⟨b0.trans a0.symm, b1.trans a1.symm⟩)

omit [DecidableEq E] in
theorem ec_self (hs : G.IsSimple) (x : V) : ec G F {x} {x} = 0 := by
  have h1 := ec_le_one (F := F) hs x x
  obtain ⟨k, hk⟩ := ec_even (G := G) (F := F) {x}
  omega

omit [DecidableEq E] in
/-- A bound for every vertex gives a bound for a set. -/
theorem ec_le_mul {X Y : Finset V} {k : ℕ} (h : ∀ x ∈ X, ec G F {x} Y ≤ k) :
    ec G F X Y ≤ k * X.card := by
  rw [ec_sum_left, mul_comm, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ h

omit [DecidableEq E] in
theorem ec_ge_mul {X Y : Finset V} {k : ℕ} (h : ∀ x ∈ X, k ≤ ec G F {x} Y) :
    k * X.card ≤ ec G F X Y := by
  rw [ec_sum_left, mul_comm, ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ h

omit [DecidableEq E] in
/-- In a simple graph a vertex has at most `|Y|` edges to `Y`. -/
theorem ec_single_le_card (hs : G.IsSimple) (x : V) (Y : Finset V) :
    ec G F {x} Y ≤ Y.card := by
  rw [ec_comm]
  simpa using ec_le_mul (k := 1) fun y _ ↦ ec_le_one (F := F) hs y x

/-! ### Partitions -/

omit [DecidableEq E] in
/-- The cuts given by a partition of the vertices into four parts. -/
theorem cut_four {P Q R S : Finset V} (h : ∀ x, (x ∈ P ∧ x ∉ Q ∧ x ∉ R ∧ x ∉ S) ∨
    (x ∉ P ∧ x ∈ Q ∧ x ∉ R ∧ x ∉ S) ∨ (x ∉ P ∧ x ∉ Q ∧ x ∈ R ∧ x ∉ S) ∨
    (x ∉ P ∧ x ∉ Q ∧ x ∉ R ∧ x ∈ S)) :
    cutCard G P = ec G Finset.univ P Q + ec G Finset.univ P R + ec G Finset.univ P S ∧
    cutCard G (P ∪ Q) = ec G Finset.univ P R + ec G Finset.univ P S + ec G Finset.univ Q R +
      ec G Finset.univ Q S := by
  have hQR : Disjoint Q R := Finset.disjoint_left.mpr fun x a b ↦ by have := h x; tauto
  have hQS : Disjoint (Q ∪ R) S := Finset.disjoint_left.mpr fun x a b ↦ by
    have := h x; rw [Finset.mem_union] at a; tauto
  have hRS : Disjoint R S := Finset.disjoint_left.mpr fun x a b ↦ by have := h x; tauto
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun x a b ↦ by have := h x; tauto
  have e1 : Pᶜ = (Q ∪ R) ∪ S := by
    ext x; have := h x; simp only [Finset.mem_compl, Finset.mem_union]; tauto
  have e2 : (P ∪ Q)ᶜ = R ∪ S := by
    ext x; have := h x; simp only [Finset.mem_compl, Finset.mem_union]; tauto
  constructor
  · rw [← ec_compl, e1, ec_union _ hQS, ec_union _ hQR]
  · rw [← ec_compl, e2, ec_union _ hRS, ec_comm _ R, ec_comm _ S, ec_union _ hPQ, ec_union _ hPQ,
      ec_comm R P, ec_comm R Q, ec_comm S P, ec_comm S Q]
    omega

/-! ### Ports -/

omit [DecidableEq E] in
theorem mem_portEnds {A : Finset V} {x : V} :
    x ∈ portEnds G A ↔ x ∈ A ∧ 0 < ec G Finset.univ {x} Aᶜ := by
  unfold portEnds
  rw [Finset.mem_image, ec_pos]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨Shore.innerEnd_mem he, e, Finset.mem_univ _, _, Finset.mem_singleton_self _, ?_⟩
    have h := (Finset.mem_filter.mp he).2
    unfold Crosses at h
    unfold innerEnd
    by_cases h0 : G.endAt e 0 ∈ A
    · refine ⟨G.endAt e 1, ?_, ?_⟩
      · rw [Finset.mem_compl]; tauto
      · simp only [h0, ↓reduceIte]; exact .inl ⟨rfl, rfl⟩
    · refine ⟨G.endAt e 0, Finset.mem_compl.mpr h0, ?_⟩
      simp only [h0, ↓reduceIte]; exact .inr ⟨rfl, rfl⟩
  · rintro ⟨hx, e, -, x', hx', y, hy, hj⟩
    obtain rfl := Finset.mem_singleton.mp hx'
    have hy := Finset.mem_compl.mp hy
    rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨e, by simp [ports, Crosses, h0, h1, hx, hy], by simp [innerEnd, h0, hx]⟩
    · exact ⟨e, by simp [ports, Crosses, h0, h1, hx, hy], by simp [innerEnd, h0, h1, hy]⟩

omit [DecidableEq E] in
theorem card_portEnds_le (A : Finset V) : (portEnds G A).card ≤ cutCard G A :=
  Finset.card_image_le

omit [DecidableEq E] in
theorem ec_innerEnd (hs : G.IsSimple) {A : Finset V} {x : V} (hx : x ∈ A) :
    ec G Finset.univ {x} Aᶜ = ((ports G A).filter fun e ↦ innerEnd G A e = x).card := by
  unfold ec
  rw [ports, Finset.filter_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := hs.1 e
  unfold Crosses innerEnd
  simp only [Finset.mem_singleton, Finset.mem_compl]
  by_cases a0 : G.endAt e 0 ∈ A <;> by_cases a1 : G.endAt e 1 ∈ A <;>
    by_cases b0 : G.endAt e 0 = x <;> by_cases b1 : G.endAt e 1 = x <;> simp_all

omit [DecidableEq E] in
theorem distinctPorts_iff (hs : G.IsSimple) {A : Finset V} :
    DistinctPorts G A ↔ ∀ x ∈ A, ec G Finset.univ {x} Aᶜ ≤ 1 := by
  constructor
  · intro h x hx
    rw [ec_innerEnd hs hx, Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    exact h a ha.1 b hb.1 hab (ha.2.trans hb.2.symm)
  · intro h e he f hf hef heq
    have := h _ (Shore.innerEnd_mem he)
    rw [ec_innerEnd hs (Shore.innerEnd_mem he), Finset.card_le_one] at this
    exact hef (this e (by simp [he]) f (by simp [hf, heq]))

end Cuts
end FrankNonStrong
end GraphPuzzles
