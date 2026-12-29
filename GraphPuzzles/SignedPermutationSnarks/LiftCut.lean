module

public import GraphPuzzles.SignedPermutationSnarks.LiftGraph
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Lemma 2.7: the boundary of an odd set in `H`

Every odd set of vertices of `H` has boundary weight at least `5` (`boundary_ge`), if the cuts
of `G` have at least three edges, with equality only around a single vertex. The number of
vertices of `H` is even (`even_card`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Lift

open LoopMultigraph RemovableCircuits

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {neg : E → Bool} {r : E → Fin 2 → ℕ}

/-- The weight of the boundary of `X`. -/
def bdry (G : LoopMultigraph V E) (neg : E → Bool) (r : E → Fin 2 → ℕ)
    (X : Finset (HV V neg)) : ℕ := ∑ a ∈ X, ∑ b ∈ Xᶜ, wt G neg r a b

/-- The contribution of the edge `e` of `G` to the boundary of `X`. -/
def part (G : LoopMultigraph V E) (neg : E → Bool) (r : E → Fin 2 → ℕ)
    (X : Finset (HV V neg)) (e : E) : ℕ :=
  ∑ i : Fin 2, ((if .inl (G.endAt e i) ∈ X ∧ oth G neg (e, i) ∈ Xᶜ then r e i else 0) +
    (if neg e = false ∧ oth G neg (e, i) ∈ X ∧ .inl (G.endAt e i) ∈ Xᶜ then r e i else 0))

/-- The vertices of `G` in `X`. -/
def trace (X : Finset (HV V neg)) : Finset V := Finset.univ.filter fun v ↦ .inl v ∈ X

theorem bdry_eq (X : Finset (HV V neg)) : bdry G neg r X = ∑ e, part G neg r X e := by
  unfold bdry part
  rw [wt_sum, Fintype.sum_prod_type]

theorem bdry_compl (R : Reps G neg r) (X : Finset (HV V neg)) :
    bdry G neg r Xᶜ = bdry G neg r X := by
  unfold bdry
  rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ wt_symm R _ _

theorem even_inner (R : Reps G neg r) (X : Finset (HV V neg)) :
    Even (∑ a ∈ X, ∑ b ∈ X, wt G neg r a b) := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert x X hx ih =>
    have h1 : ∀ a, ∑ b ∈ insert x X, wt G neg r a b = wt G neg r a x + ∑ b ∈ X, wt G neg r a b :=
      fun a ↦ Finset.sum_insert hx
    rw [Finset.sum_insert hx]
    simp only [h1]
    rw [Finset.sum_add_distrib, wt_self R, Finset.sum_congr rfl fun a _ ↦ wt_symm R a x]
    obtain ⟨k, hk⟩ := ih
    refine ⟨∑ b ∈ X, wt G neg r x b + k, ?_⟩
    rw [hk]; ring

/-- The boundary of an odd set has odd weight. -/
theorem odd_bdry (R : Reps G neg r) {X : Finset (HV V neg)} (hX : Odd X.card) :
    Odd (bdry G neg r X) := by
  have h : ∑ a ∈ X, ∑ b ∈ X, wt G neg r a b + bdry G neg r X = X.card * 5 := by
    unfold bdry
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦
      (Finset.sum_add_sum_compl X _).trans (wt_degree R a)]
    simp
  obtain ⟨k, hk⟩ := even_inner R X
  obtain ⟨m, hm⟩ := hX
  rw [Nat.odd_iff]
  omega

theorem part_cut (R : Reps G neg r) {X : Finset (HV V neg)} {e : E} (i : Fin 2)
    (h0 : .inl (G.endAt e i) ∈ X) (h1 : .inl (G.endAt e (1 - i)) ∉ X) :
    part G neg r X e = r e i ∨ part G neg r X e = 5 - r e i := by
  unfold part
  rw [Fin.sum_univ_two]
  cases hn : neg e with
  | true =>
    have := R.negEq e hn
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · rw [sub_zero] at h1
      left; simp [oth_neg hn, h0, h1]
    · rw [sub_self] at h1
      left; simp [oth_neg hn, h0, h1]
  | false =>
    have := R.posSum e hn
    by_cases ht : (Sum.inr ⟨e, hn⟩ : HV V neg) ∈ X
    · right
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · rw [sub_zero] at h1
        simp only [oth_pos hn, h0, h1, ht, Finset.mem_compl]
        simp; omega
      · rw [sub_self] at h1
        simp only [oth_pos hn, h0, h1, ht, Finset.mem_compl]
        simp; omega
    · left
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · rw [sub_zero] at h1
        simp [oth_pos hn, h0, h1, ht]
      · rw [sub_self] at h1
        simp [oth_pos hn, h0, h1, ht]

theorem part_ge_one (R : Reps G neg r) {X : Finset (HV V neg)} {e : E}
    (he : e ∈ cutEdges G (trace X)) : 1 ≤ part G neg r X e := by
  simp only [cutEdges, trace, Finset.mem_filter, Finset.mem_univ, true_and] at he
  have a0 := R.one_le e 0
  have a1 := R.one_le e 1
  have b0 := R.le_four e 0
  have b1 := R.le_four e 1
  rcases he with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · rcases part_cut R 0 h0 (by simpa using h1) with h | h <;> omega
  · rcases part_cut R 1 h0 (by simpa using h1) with h | h <;> omega

/-- A set of subdivision vertices has boundary weight at least `5`. -/
theorem bdry_of_trace_empty (R : Reps G neg r) {X : Finset (HV V neg)} (hX : X.Nonempty)
    (h : trace X = ∅) : 5 ≤ bdry G neg r X := by
  have hv : ∀ v, (.inl v : HV V neg) ∉ X := by
    intro v hv
    have : v ∈ trace X := by simpa [trace] using hv
    rw [h] at this
    exact absurd this (Finset.notMem_empty v)
  obtain ⟨x, hx⟩ := hX
  rcases x with v | ⟨e, hn⟩
  · exact absurd hx (hv v)
  · rw [bdry_eq]
    refine le_trans ?_ (Finset.single_le_sum (f := part G neg r X) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ e))
    unfold part
    rw [Fin.sum_univ_two, ← R.posSum e hn]
    simp [oth_pos hn, hv, hx, hn]

/-- The boundary of `X` cannot have weight one on each edge at the only vertex of `G` in `X`. -/
theorem single_false (R : Reps G neg r) {X : Finset (HV V neg)} (hY : (trace X).card = 1)
    (h1 : ∀ e ∈ cutEdges G (trace X), part G neg r X e = 1) : False := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hY
  have hm : ∀ u, (.inl u : HV V neg) ∈ X ↔ u = v := by
    intro u
    rw [← Finset.mem_singleton, ← hv]
    simp [trace]
  have hr : ∀ h ∈ ends G v, r h.1 h.2 = 1 + 3 * (r h.1 h.2 / 3) := by
    rintro ⟨e, i⟩ hh
    have hi : G.endAt e i = v := by simpa [ends] using hh
    have hl := R.loopless e
    have a := R.one_le e i
    have b := R.le_four e i
    have ho : G.endAt e (1 - i) ≠ v := by
      intro ho
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · exact hl (hi.trans (by simpa using ho.symm))
      · exact hl ((by simpa using ho : G.endAt e 0 = v).trans hi.symm)
    have hc : e ∈ cutEdges G (trace X) := by
      rw [hv]
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · exact Or.inl ⟨hi, by simpa using ho⟩
      · exact Or.inr ⟨by simpa using ho, hi⟩
    have hp := h1 e hc
    change r e i = 1 + 3 * (r e i / 3)
    rcases part_cut R i ((hm _).2 hi) (fun h ↦ ho ((hm _).1 h)) with h | h <;> omega
  have hs := R.vertex v
  rw [Finset.sum_congr rfl hr, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, R.cubic v, smul_eq_mul] at hs
  omega

theorem trace_compl (X : Finset (HV V neg)) : trace Xᶜ = (trace X)ᶜ := by
  ext v
  simp [trace]

omit [DecidableEq E] in
/-- `H` has an even number of vertices. -/
theorem even_card (R : Reps G neg r) (hV : Even (Fintype.card V)) :
    Even (Fintype.card (HV V neg)) := by
  have h1 : ∑ v, ∑ h ∈ ends G v, r h.1 h.2 = Fintype.card V * 5 := by
    simp [R.vertex]
  have h2 : ∑ v, ∑ h ∈ ends G v, r h.1 h.2 = ∑ e, (r e 0 + r e 1) := by
    unfold ends
    rw [Finset.sum_fiberwise, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _
  have h3 : ∑ e, (r e 0 + r e 1) =
      ∑ e, ((if neg e = false then 1 else 0) + 2 * (if neg e = false then 2 else r e 0)) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases hn : neg e with
    | false => simp [R.posSum e hn]
    | true => simp [← R.negEq e hn]; ring
  rw [h3, Finset.sum_add_distrib (f := fun e ↦ if neg e = false then 1 else 0), ← Finset.mul_sum,
    ← Finset.card_filter] at h2
  rw [Fintype.card_sum, Fintype.card_subtype]
  obtain ⟨k, hk⟩ := hV
  rw [Nat.even_iff]
  omega

/-- The hypothesis on the cuts of `G`. -/
def CutHyp (G : LoopMultigraph V E) : Prop :=
  ∀ Y : Finset V, Y.Nonempty → Y ≠ Finset.univ →
    3 ≤ (cutEdges G Y).card ∧ ((cutEdges G Y).card = 3 → Y.card = 1 ∨ Yᶜ.card = 1)

/-- **Every odd set of vertices of `H` has boundary weight at least `5`.** -/
theorem boundary_ge (R : Reps G neg r) (hV : Even (Fintype.card V)) (hC : CutHyp G)
    {X : Finset (HV V neg)} (hX : Odd X.card) : 5 ≤ bdry G neg r X := by
  have hXc : Odd Xᶜ.card := by
    have h1 := even_card R hV
    have h2 := Finset.card_add_card_compl X
    rw [Nat.even_iff] at h1
    rw [Nat.odd_iff] at hX ⊢
    omega
  have hne : ∀ {Z : Finset (HV V neg)}, Odd Z.card → Z.Nonempty := fun h ↦
    Finset.card_pos.1 h.pos
  by_cases h0 : trace X = ∅
  · exact bdry_of_trace_empty R (hne hX) h0
  by_cases h1 : trace X = Finset.univ
  · rw [← bdry_compl R]
    exact bdry_of_trace_empty R (hne hXc) (by rw [trace_compl, h1, Finset.compl_univ])
  obtain ⟨h3, h4⟩ := hC _ (Finset.ne_empty_iff_nonempty.1 h0) h1
  by_contra hlt
  have hodd := odd_bdry R hX
  -- the cut edges contribute at least one each
  have key : ∀ Z : Finset (HV V neg), bdry G neg r Z < 5 → Odd (bdry G neg r Z) →
      3 ≤ (cutEdges G (trace Z)).card →
      (cutEdges G (trace Z)).card = 3 ∧ ∀ e ∈ cutEdges G (trace Z), part G neg r Z e = 1 := by
    intro Z hl ho hc
    have hle : ∑ e ∈ cutEdges G (trace Z), part G neg r Z e ≤ bdry G neg r Z := by
      rw [bdry_eq]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hge : ∑ e ∈ cutEdges G (trace Z), 1 ≤ ∑ e ∈ cutEdges G (trace Z), part G neg r Z e :=
      Finset.sum_le_sum fun e he ↦ part_ge_one R he
    have hcard : ∑ e ∈ cutEdges G (trace Z), 1 = (cutEdges G (trace Z)).card := by simp
    rw [Nat.odd_iff] at ho
    have heq : ∑ e ∈ cutEdges G (trace Z), 1 = ∑ e ∈ cutEdges G (trace Z), part G neg r Z e := by
      omega
    exact ⟨by omega, fun e he ↦
      ((Finset.sum_eq_sum_iff_of_le fun e he ↦ part_ge_one R he).1 heq e he).symm⟩
  obtain ⟨k3, k1⟩ := key X (by omega) hodd h3
  rcases h4 k3 with h | h
  · exact single_false R h k1
  · have hcut : cutEdges G (trace Xᶜ) = cutEdges G (trace X) := by
      rw [trace_compl]
      ext e
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
      tauto
    obtain ⟨-, k2⟩ := key Xᶜ (by rw [bdry_compl R]; omega) (by rw [bdry_compl R]; exact hodd)
      (by rw [hcut]; exact h3)
    exact single_false R (by rw [trace_compl]; exact h) k2

end Lift
end SignedPermutationSnarks
end GraphPuzzles
