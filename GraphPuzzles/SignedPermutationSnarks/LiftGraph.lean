module

public import GraphPuzzles.SignedPermutationSnarks.Statements

@[expose] public section

/-!
# Lemma 2.7: the subdivided graph and its weights

`Reps G neg r`: representatives `r e i ∈ {1, 2, 3, 4}` on the edge ends of a simple cubic graph,
with sum `5` at every vertex, equal on the two ends of a negative edge and with sum `5` on a
positive edge. The graph `H` of the paper has the vertices `HV neg` (the vertices of `G` and one
vertex for every positive edge); `wt` is its weight function.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Lift

open LoopMultigraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edge ends at a vertex. -/
def ends (G : LoopMultigraph V E) (v : V) : Finset (E × Fin 2) :=
  Finset.univ.filter fun h ↦ G.endAt h.1 h.2 = v

/-- Normalized representatives. -/
structure Reps (G : LoopMultigraph V E) (neg : E → Bool) (r : E → Fin 2 → ℕ) : Prop where
  loopless : ∀ e, G.endAt e 0 ≠ G.endAt e 1
  simple : ∀ h h' : E × Fin 2, G.endAt h.1 h.2 = G.endAt h'.1 h'.2 →
    G.endAt h.1 (1 - h.2) = G.endAt h'.1 (1 - h'.2) → h = h'
  cubic : ∀ v, (ends G v).card = 3
  one_le : ∀ e i, 1 ≤ r e i
  le_four : ∀ e i, r e i ≤ 4
  vertex : ∀ v, ∑ h ∈ ends G v, r h.1 h.2 = 5
  negEq : ∀ e, neg e = true → r e 0 = r e 1
  posSum : ∀ e, neg e = false → r e 0 + r e 1 = 5

/-- The vertices of `H`: those of `G` and the subdivision vertices of the positive edges. -/
abbrev HV (V : Type) (neg : E → Bool) : Type := V ⊕ {e : E // neg e = false}

/-- The other end of the half of an edge of `G` in `H`. -/
def oth (G : LoopMultigraph V E) (neg : E → Bool) (h : E × Fin 2) : HV V neg :=
  if hn : neg h.1 = false then .inr ⟨h.1, hn⟩ else .inl (G.endAt h.1 (1 - h.2))

/-- The weights of `H`. -/
def wt (G : LoopMultigraph V E) (neg : E → Bool) (r : E → Fin 2 → ℕ) (a b : HV V neg) : ℕ :=
  ∑ h : E × Fin 2, ((if .inl (G.endAt h.1 h.2) = a ∧ oth G neg h = b then r h.1 h.2 else 0) +
    (if neg h.1 = false ∧ oth G neg h = a ∧ .inl (G.endAt h.1 h.2) = b then r h.1 h.2 else 0))

variable {G : LoopMultigraph V E} {neg : E → Bool} {r : E → Fin 2 → ℕ}

omit [DecidableEq V] [DecidableEq E] in
theorem oth_pos {e : E} (hn : neg e = false) (i : Fin 2) :
    oth G neg (e, i) = .inr ⟨e, hn⟩ := by
  simp [oth, hn]

omit [DecidableEq V] [DecidableEq E] in
theorem oth_neg {e : E} (hn : neg e = true) (i : Fin 2) :
    oth G neg (e, i) = .inl (G.endAt e (1 - i)) := by
  simp [oth, hn]

theorem collapse {A : Type} [DecidableEq A] (S T : Finset A) (p q : A) (P : Prop) [Decidable P]
    (c : ℕ) :
    ∑ a ∈ S, ∑ b ∈ T, (if P ∧ p = a ∧ q = b then c else 0) = if P ∧ p ∈ S ∧ q ∈ T then c else 0 := by
  by_cases hP : P
  · have : ∀ a b, (if P ∧ p = a ∧ q = b then c else 0) = if p = a then (if q = b then c else 0) else 0 := by
      intro a b
      by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [hP, h1, h2]
    simp only [this]
    by_cases h1 : p ∈ S <;> by_cases h2 : q ∈ T <;> simp [hP, h1, h2]
  · simp [hP]

/-- The weight between two sets of vertices of `H`. -/
theorem wt_sum (S T : Finset (HV V neg)) :
    ∑ a ∈ S, ∑ b ∈ T, wt G neg r a b =
      ∑ h : E × Fin 2, ((if .inl (G.endAt h.1 h.2) ∈ S ∧ oth G neg h ∈ T then r h.1 h.2 else 0) +
        (if neg h.1 = false ∧ oth G neg h ∈ S ∧ .inl (G.endAt h.1 h.2) ∈ T
          then r h.1 h.2 else 0)) := by
  unfold wt
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have h1 := collapse S T (.inl (G.endAt h.1 h.2)) (oth G neg h) True (r h.1 h.2)
  have h2 := collapse S T (oth G neg h) (.inl (G.endAt h.1 h.2)) (neg h.1 = false) (r h.1 h.2)
  simp only [true_and] at h1
  simp only [Finset.sum_add_distrib]
  rw [h1, h2]

theorem wt_symm (R : Reps G neg r) (a b : HV V neg) : wt G neg r a b = wt G neg r b a := by
  unfold wt
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  cases hn : neg e with
  | false =>
    simp only [oth_pos hn, true_and]
    simp only [and_comm (a := (Sum.inr ⟨e, hn⟩ : HV V neg) = _)]
    ring
  | true =>
    have := R.negEq e hn
    simp only [oth_neg hn, this, Bool.true_eq_false, false_and, ↓reduceIte, sub_zero, sub_self,
      add_zero]
    simp only [and_comm (a := (Sum.inl (G.endAt e 1) : HV V neg) = _)]
    ring

theorem wt_self (R : Reps G neg r) (a : HV V neg) : wt G neg r a a = 0 := by
  unfold wt
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hl := R.loopless e
  rw [Fin.sum_univ_two]
  cases hn : neg e with
  | false =>
    simp only [oth_pos hn]
    rcases a with a | a <;> simp
  | true =>
    simp only [oth_neg hn]
    rcases a with a | a
    · have h1 : ¬ (G.endAt e 0 = a ∧ G.endAt e 1 = a) := fun h ↦ hl (h.1.trans h.2.symm)
      have h2 : ¬ (G.endAt e 1 = a ∧ G.endAt e 0 = a) := fun h ↦ hl (h.2.trans h.1.symm)
      simp [h1, h2]
    · simp

/-- All weighted degrees of `H` are `5`. -/
theorem wt_degree (R : Reps G neg r) (a : HV V neg) : ∑ b, wt G neg r a b = 5 := by
  have h := wt_sum (G := G) (r := r) {a} (Finset.univ : Finset (HV V neg))
  rw [Finset.sum_singleton] at h
  rw [h]
  rcases a with v | ⟨e, hn⟩
  · rw [← R.vertex v, ends, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have : ¬ (neg h.1 = false ∧ oth G neg h = .inl v) := by
      rintro ⟨h1, h2⟩
      rw [show h = (h.1, h.2) from rfl, oth_pos h1] at h2
      cases h2
    simp [this]
  · rw [← R.posSum e hn, Fintype.sum_prod_type, Finset.sum_eq_single e]
    · rw [Fin.sum_univ_two]
      simp [oth_pos hn, hn]
    · intro f _ hf
      rw [Fin.sum_univ_two]
      cases hm : neg f with
      | false => simp [oth_pos hm, hf]
      | true => simp
    · simp

/-- The graph `H`. -/
def H (R : Reps G neg r) : SimpleGraph (HV V neg) where
  Adj a b := 0 < wt G neg r a b
  symm := ⟨fun a b h ↦ by rwa [wt_symm R] at h⟩
  loopless := ⟨fun a h ↦ by rw [wt_self R] at h; exact absurd h (lt_irrefl 0)⟩

/-- A neighbour of a vertex of `G` in `H` is reached through an edge end. -/
theorem exists_end {v : V} {b : HV V neg} (h : 0 < wt G neg r (.inl v) b) :
    ∃ h ∈ ends G v, oth G neg h = b := by
  unfold wt at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  by_cases h1 : (Sum.inl (G.endAt k.1 k.2) : HV V neg) = .inl v ∧ oth G neg k = b
  · exact ⟨k, by simpa [ends] using h1.1, h1.2⟩
  · by_cases h2 : neg k.1 = false ∧ oth G neg k = .inl v ∧ .inl (G.endAt k.1 k.2) = b
    · have := h2.2.1
      rw [show k = (k.1, k.2) from rfl, oth_pos h2.1] at this
      cases this
    · simp only [h1, h2, ↓reduceIte, add_zero, ne_eq, not_true_eq_false] at hk

omit [DecidableEq E] in
/-- Different ends at a vertex lead to different vertices of `H`. -/
theorem oth_inj (R : Reps G neg r) {v : V} {h k : E × Fin 2} (hh : h ∈ ends G v)
    (hk : k ∈ ends G v) (ho : oth G neg h = oth G neg k) : h = k := by
  obtain ⟨e, i⟩ := h
  obtain ⟨f, j⟩ := k
  simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and] at hh hk
  cases hn : neg e with
  | false =>
    cases hm : neg f with
    | false =>
      rw [oth_pos hn, oth_pos hm] at ho
      obtain rfl : e = f := by simpa using ho
      have hl := R.loopless e
      have : i = j := by
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
        · rfl
        · exact absurd (hh.trans hk.symm) hl
        · exact absurd (hk.trans hh.symm) hl
        · rfl
      rw [this]
    | true =>
      rw [oth_pos hn, oth_neg hm] at ho
      cases ho
  | true =>
    cases hm : neg f with
    | false =>
      rw [oth_neg hn, oth_pos hm] at ho
      cases ho
    | true =>
      rw [oth_neg hn, oth_neg hm] at ho
      exact R.simple _ _ (hh.trans hk.symm) (Sum.inl.inj ho)

/-- A neighbour of a subdivision vertex is an end of its edge. -/
theorem exists_end_inr {e : {e : E // neg e = false}} {b : HV V neg}
    (h : 0 < wt G neg r (.inr e) b) : ∃ i, .inl (G.endAt e.1 i) = b := by
  unfold wt at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  by_cases h2 : neg k.1 = false ∧ oth G neg k = .inr e ∧ .inl (G.endAt k.1 k.2) = b
  · have := h2.2.1
    rw [show k = (k.1, k.2) from rfl, oth_pos h2.1] at this
    have h3 : k.1 = e.1 := congrArg Subtype.val (Sum.inr.inj this)
    exact ⟨k.2, by rw [← h3]; exact h2.2.2⟩
  · simp [h2] at hk

/-- **From a perfect matching of `H` to an integer flow.** -/
theorem flow_of_matching (R : Reps G neg r) (M : (H R).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ z : E → Fin 2 → ℤ, (∀ e i, z e i = r e i ∨ z e i = r e i - 5) ∧
      (∀ v, ∑ h ∈ ends G v, z h.1 h.2 = 0) ∧ (∀ e, neg e = true → z e 1 = z e 0) ∧
      (∀ e, neg e = false → z e 1 = - z e 0) := by
  classical
  have hP := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM
  let s : E × Fin 2 → Prop := fun h ↦ M.Adj (.inl (G.endAt h.1 h.2)) (oth G neg h)
  refine ⟨fun e i ↦ (r e i : ℤ) - if s (e, i) then 5 else 0, ?_, ?_, ?_, ?_⟩
  · intro e i
    by_cases h : s (e, i) <;> simp [h]
  · intro v
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ h ∈ ends G v, (r h.1 h.2 : ℤ) = 5 := by exact_mod_cast R.vertex v
    obtain ⟨b, hb, hu⟩ := hP (.inl v)
    obtain ⟨k, hk, hkb⟩ := exists_end (M.adj_sub hb)
    have hkv : G.endAt k.1 k.2 = v := by simpa [ends] using hk
    have h2 : ∑ h ∈ ends G v, (if s (h.1, h.2) then (5 : ℤ) else 0) = 5 := by
      rw [Finset.sum_eq_single k]
      · have : s (k.1, k.2) := by
          change M.Adj (.inl (G.endAt k.1 k.2)) (oth G neg k)
          rw [hkv, hkb]; exact hb
        simp [this]
      · intro h hh hne
        have : ¬ s (h.1, h.2) := by
          intro hs
          have hhv : G.endAt h.1 h.2 = v := by simpa [ends] using hh
          change M.Adj (.inl (G.endAt h.1 h.2)) (oth G neg h) at hs
          rw [hhv] at hs
          exact hne (oth_inj R hh hk ((hu _ hs).trans hkb.symm))
        simp [this]
      · exact fun h ↦ absurd hk h
    rw [h1, h2]; rfl
  · intro e hn
    have h1 : s (e, 1) ↔ s (e, 0) := by
      change M.Adj (.inl (G.endAt e 1)) (oth G neg (e, 1)) ↔
        M.Adj (.inl (G.endAt e 0)) (oth G neg (e, 0))
      rw [oth_neg hn, oth_neg hn, sub_self, sub_zero]
      exact M.adj_comm _ _
    simp only [h1, R.negEq e hn]
  · intro e hn
    have h5 : (r e 0 : ℤ) + r e 1 = 5 := by exact_mod_cast R.posSum e hn
    have hs : ∀ i, s (e, i) ↔ M.Adj (.inr ⟨e, hn⟩) (.inl (G.endAt e i)) := by
      intro i
      change M.Adj (.inl (G.endAt e i)) (oth G neg (e, i)) ↔ _
      rw [oth_pos hn]
      exact M.adj_comm _ _
    obtain ⟨b, hb, hu⟩ := hP (.inr ⟨e, hn⟩)
    obtain ⟨i, hi⟩ := exists_end_inr (M.adj_sub hb)
    have hnot : ¬ (s (e, 0) ∧ s (e, 1)) := by
      rintro ⟨h0, h1⟩
      exact R.loopless e (Sum.inl.inj ((hu _ ((hs 0).1 h0)).trans (hu _ ((hs 1).1 h1)).symm))
    have hsi : s (e, i) := (hs i).2 (hi ▸ hb)
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · have : ¬ s (e, 1) := fun h ↦ hnot ⟨hsi, h⟩
      simp only [hsi, this, ↓reduceIte]; linarith
    · have : ¬ s (e, 0) := fun h ↦ hnot ⟨h, hsi⟩
      simp only [hsi, this, ↓reduceIte]; linarith

end Lift
end SignedPermutationSnarks
end GraphPuzzles
