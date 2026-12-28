module

public import GraphPuzzles.FrankPermutation.FMoveRoot

@[expose] public section

/-!
# Moving the marks

The first part of the proof of Lemma 3.2 (`fr:marks`) of *Graph Puzzles IV.9*: the edges `ya` and
`bz` can be moved into `Q`. The step is stated for the first mark; the last mark is treated by
reversing all directions.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FMove

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n}

/-- The two vertices missed by a matching of `K` lie on different circuits of `K`, if the ends of
the root spoke do. -/
theorem marks_apart {T : Finset (PEdge n)} {a b : Bool × Fin n} (hab : a ≠ b)
    (hr : ¬ FConn (permGraph π) (KSet π r) (false, r) (true, π r)) (hT : T ⊆ KSet π r)
    (hc : ∀ v, (permGraph π).degreeIn T v = if v = a ∨ v = b then 0 else 1) :
    ¬ FConn (permGraph π) (KSet π r) a b := by
  intro h
  have hcl := comp_closed (G := permGraph π) (KSet π r) (false, r)
  have hodd : Odd (comp (permGraph π) (KSet π r) (false, r)).card :=
    (comp_parity _).2 fun h1 ↦ hr (h1.1 .refl)
  have h1 := Frame.even_card_add_missed (G := permGraph π) (N := T) (fun w ↦ by
    rw [hc]; split_ifs <;> omega) _ fun e he ↦ hcl e (hT he)
  have h2 : ((comp (permGraph π) (KSet π r) (false, r)).filter fun w ↦
      (permGraph π).degreeIn T w = 0) =
      ({a, b} : Finset _).filter fun w ↦ w ∈ comp (permGraph π) (KSet π r) (false, r) := by
    ext w
    simp only [Finset.mem_filter, hc, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  have h3 : a ∈ comp (permGraph π) (KSet π r) (false, r) ↔
      b ∈ comp (permGraph π) (KSet π r) (false, r) := by
    rw [mem_comp, mem_comp]
    exact ⟨fun h1 ↦ h1.trans h, fun h1 ↦ h1.trans (fconn_symm h)⟩
  rw [h2, Finset.card_filter, Finset.sum_pair hab] at h1
  rw [← Nat.not_even_iff_odd] at hodd
  refine hodd ?_
  revert h1
  by_cases hb : b ∈ comp (permGraph π) (KSet π r) (false, r) <;>
    simp [h3, hb, Nat.even_add]

theorem marked_symm {T : Finset (PEdge n)} {a b : Bool × Fin n} {U : PEdge n → ℤ}
    (h : IsMarked π r T a b U) : IsMarked π r T b a fun e ↦ -U e where
  ne := h.ne.symm
  sub := h.sub
  cover v := by rw [h.cover]; simp only [or_comm]
  signs := signs_neg h.signs
  div v := by
    have hne := h.ne
    rw [div_neg, h.div]
    by_cases h1 : v = a
    · subst h1; simp [hne]
    · by_cases h2 : v = b <;> simp [h1, h2, hne.symm]

/-- Moving the first mark. The edges of `T` on the other circuits of `K` are kept. -/
theorem move_first (hn : n % 2 = 1) {T : Finset (PEdge n)} {a b : Bool × Fin n}
    {U : PEdge n → ℤ} (hm : IsMarked π r T a b U) {y : Bool × Fin n} {e t : PEdge n}
    (he : e ∈ KSet π r) (hj : Bridge.Joins (permGraph π) e y a) (ht : t ∈ T)
    (hl : Leaves (permGraph π) U t y) :
    ∃ T' a' U', IsMarked π r T' a' b U' ∧
      (∃ y', (∃ e' ∈ QSet π r, Bridge.Joins (permGraph π) e' y' a') ∧
        ∃ t' ∈ T', Leaves (permGraph π) U' t' y') ∧
      FConn (permGraph π) (KSet π r) a a' ∧
      ∀ x, ¬ FConn (permGraph π) (KSet π r) a x → ∀ t' ∈ T,
        (Leaves (permGraph π) U t' x → t' ∈ T' ∧ Leaves (permGraph π) U' t' x) ∧
        (Enters (permGraph π) U t' x → t' ∈ T' ∧ Enters (permGraph π) U' t' x) := by
  rcases Finset.mem_union.1 he with heQ | heS
  · exact ⟨T, a, U, hm, ⟨y, ⟨e, heQ, hj⟩, t, ht, hl⟩, .refl, fun x _ t' ht' ↦
      ⟨fun h ↦ ⟨ht', h⟩, fun h ↦ ⟨ht', h⟩⟩⟩
  have hdeg := hm.cover
  have hJ : ∀ {d}, d ∈ KSet π r → d ∉ JSet π r := fun hd hd' ↦
    Finset.disjoint_left.1 disjoint_JK hd' hd
  have heT : e ∉ T := by
    intro h
    have h1 := inc_le (G := permGraph π) h a
    rw [inc_joins hj, hdeg] at h1
    simp at h1
  have het : e ≠ t := fun h ↦ heT (h ▸ ht)
  have hUe : U e = 0 := hm.signs.1 e (by simp [hJ he, heT])
  obtain ⟨w, hw, hcw⟩ := leaves_joins (hm.signs.2 t (Finset.mem_union_right _ ht)) hl
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_dir hj
  -- the edge `t` belongs to `Q`
  have htQ : t ∈ QSet π r := by
    refine (Finset.mem_union.1 (hm.sub ht)).resolve_right fun htS ↦ het ?_
    refine eq_of_degree (G := permGraph π) (x := y) (N := SSet r) ?_ heS htS ?_ ?_
    · rw [degree_S]; split_ifs <;> omega
    · rw [inc_joins hj]; simp
    · rw [inc_joins hw]; simp
  -- the vertices `y`, `w` are covered and different from each other
  have hy := inc_le (G := permGraph π) ht y
  have hw' := inc_le (G := permGraph π) ht w
  rw [inc_joins hw, hdeg] at hy hw'
  have hyab : ¬ (y = a ∨ y = b) := fun h ↦ by simp [h] at hy
  have hwab : ¬ (w = a ∨ w = b) := fun h ↦ by simp [h] at hw'
  have hyw : y ≠ w := fun h ↦ by simp [h, hwab] at hy
  push Not at hyab hwab
  have hKa : FConn (permGraph π) (KSet π r) a w :=
    (fconn_joins he (joins_symm hj)).trans (fconn_joins (hm.sub ht) hw)
  have hKy : FConn (permGraph π) (KSet π r) a y := fconn_joins he (joins_symm hj)
  refine ⟨insert e (T.erase t), w, Function.update (Function.update U t 0) e c, ?_, ?_, hKa, ?_⟩
  · refine ⟨hwab.2, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset he ((Finset.erase_subset _ _).trans hm.sub)
    · intro v
      have h := degreeIn_exchange (G := permGraph π) ht heT v
      rw [inc_joins hw, inc_joins hj, hdeg] at h
      have hab := hm.ne
      by_cases h1 : v = a
      · subst h1; simp_all [eq_comm]
      by_cases h2 : v = b
      · subst h2; simp_all [eq_comm]
      by_cases h3 : v = w
      · subst h3; simp_all [eq_comm]
      by_cases h4 : v = y <;> simp_all
    · constructor
      · intro d hd
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hd
        rw [Function.update_of_ne hd.2.1]
        by_cases h1 : d = t
        · rw [h1, Function.update_self]
        · rw [Function.update_of_ne h1]
          exact hm.signs.1 d (by simp [hd.1, hd.2.2 h1])
      · intro d hd
        by_cases h1 : d = e
        · rw [h1, Function.update_self]; exact hc1
        · have h2 : d ≠ t := by
            rintro rfl
            simp [h1, hJ (hm.sub ht)] at hd
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          refine hm.signs.2 d ?_
          simpa [h1, h2] using hd
    · intro v
      rw [div_update, div_update, Function.update_of_ne het, hUe, con_zero, con_zero, hcw, hc3,
        hm.div]
      have hab := hm.ne
      by_cases h1 : v = a
      · subst h1; simp [hab, hwab.1.symm]
      · by_cases h2 : v = w
        · subst h2; simp [hwab]
        · simp [h1, h2]
  · refine ⟨y, ⟨t, htQ, hw⟩, e, Finset.mem_insert_self _ _, ?_⟩
    unfold Leaves
    rw [Function.update_self]
    exact hc2
  · intro x hx t' ht'
    have h1 : t' ≠ e := fun h ↦ heT (h ▸ ht')
    have hxy : ∀ i, (permGraph π).endAt t i ≠ x := by
      intro i h
      rcases hw with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> fin_cases i <;> simp only [Fin.zero_eta,
        Fin.mk_one, h2, h3] at h <;> subst h <;> first | exact hx hKa | exact hx hKy
    by_cases h2 : t' = t
    · subst h2
      constructor <;> rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (hxy _)
    · have h3 : t' ∈ insert e (T.erase t) := by simp [h2, ht']
      have h4 : Function.update (Function.update U t 0) e c t' = U t' := by
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
      unfold Leaves Enters
      rw [h4]
      exact ⟨fun h ↦ ⟨h3, h⟩, fun h ↦ ⟨h3, h⟩⟩

end FMove
end FrankPermutation
end GraphPuzzles
