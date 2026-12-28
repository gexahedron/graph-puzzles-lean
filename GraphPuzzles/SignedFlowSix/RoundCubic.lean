module

public import GraphPuzzles.SignedFlowSix.Statements

@[expose] public section

/-!
# Rounding a circular flow with values below 3 (Lemma 2.1)

At a vertex of a cubic signed graph the contributions of a flow are three numbers with sum zero.
If all absolute values lie in `[1, 3)`, then replacing the absolute values in `[1, 2)` by `1` and
those in `[2, 3)` by `2` gives a nowhere-zero 3-flow.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Round

open LoopMultigraph

/-- At a vertex of degree 3 the sum over the edge ends is a sum of three values. -/
theorem exists_three_ends (S : SG) (v : S.V) (hv : S.graph.degree v = 3) :
    ∃ a b c : S.E × Fin 2, ∀ φ : S.E → Fin 2 → ℝ,
      S.sumAt φ v = φ a.1 a.2 + φ b.1 b.2 + φ c.1 c.2 := by
  have hcard : ((Finset.univ : Finset (S.E × Fin 2)).filter
      (fun h ↦ S.graph.endAt h.1 h.2 = v)).card = 3 := by
    rw [← hv, LoopMultigraph.degree]
    exact (Fintype.card_of_subtype _ (by intro x; simp [LoopMultigraph.vertex])).symm
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := Finset.card_eq_three.mp hcard
  refine ⟨a, b, c, fun φ ↦ ?_⟩
  rw [SG.sumAt, h, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

/-- Both ends of an edge have the same absolute value. -/
theorem abs_end {S : SG} {φ : S.E → Fin 2 → ℝ} (hφ : S.IsFlow φ) (e : S.E) (i : Fin 2) :
    |φ e i| = |φ e 0| := by
  fin_cases i
  · rfl
  · change |φ e 1| = _
    rw [hφ.ends e, SG.sgn]
    split_ifs <;> simp

/-- Round the absolute value down to `1` or `2` and keep the sign. -/
noncomputable def rd (a : ℝ) : ℝ :=
  if 2 ≤ a then 2 else if a ≤ -2 then -2 else if 0 < a then 1 else -1

theorem one_le_abs_cases {a : ℝ} (h : 1 ≤ |a|) : 1 ≤ a ∨ a ≤ -1 := by
  rcases le_abs.mp h with h | h
  · exact .inl h
  · exact .inr (by linarith)

theorem rd_neg {a : ℝ} (h : 1 ≤ |a|) : rd (-a) = -rd a := by
  unfold rd
  rcases one_le_abs_cases h with h | h <;> split_ifs <;> linarith

theorem rd_values (a : ℝ) : rd a = 2 ∨ rd a = -2 ∨ rd a = 1 ∨ rd a = -1 := by
  unfold rd
  split_ifs <;> simp

/-- Two contributions `≥ 1` and one that is `≤ -2`. -/
theorem rd_sum_pos {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : -3 < c) (h : a + b + c = 0) :
    rd a + rd b + rd c = 0 := by
  have h1 : rd a = 1 := by
    rw [rd, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
  have h2 : rd b = 1 := by
    rw [rd, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
  have h3 : rd c = -2 := by
    rw [rd, ite_eq_right (by linarith), ite_eq_left (by linarith)]
  rw [h1, h2, h3]
  norm_num

/-- Two contributions `≤ -1` and one that is `≥ 2`. -/
theorem rd_sum_neg {a b c : ℝ} (ha : a ≤ -1) (hb : b ≤ -1) (hc : c < 3) (h : a + b + c = 0) :
    rd a + rd b + rd c = 0 := by
  have h1 : rd a = -1 := by
    rw [rd, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have h2 : rd b = -1 := by
    rw [rd, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have h3 : rd c = 2 := by
    rw [rd, ite_eq_left (by linarith)]
  rw [h1, h2, h3]
  norm_num

theorem rd_sum {a b c : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hc : 1 ≤ |c|)
    (ha' : |a| < 3) (hb' : |b| < 3) (hc' : |c| < 3) (h : a + b + c = 0) :
    rd a + rd b + rd c = 0 := by
  obtain ⟨a1, a2⟩ := abs_lt.mp ha'
  obtain ⟨b1, b2⟩ := abs_lt.mp hb'
  obtain ⟨c1, c2⟩ := abs_lt.mp hc'
  rcases one_le_abs_cases ha with ha | ha <;> rcases one_le_abs_cases hb with hb | hb
  · exact rd_sum_pos ha hb c1 h
  · rcases one_le_abs_cases hc with hc | hc
    · linarith [rd_sum_pos ha hc b1 (by linarith)]
    · linarith [rd_sum_neg hb hc a2 (by linarith)]
  · rcases one_le_abs_cases hc with hc | hc
    · linarith [rd_sum_pos hb hc a1 (by linarith)]
    · linarith [rd_sum_neg ha hc b2 (by linarith)]
  · exact rd_sum_neg ha hb c2 h

/-- Among three numbers with sum zero and absolute values at least `1`, one has absolute value
at least `2`. -/
theorem exists_two_le {a b c m : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hc : 1 ≤ |c|)
    (ha' : |a| ≤ m) (hb' : |b| ≤ m) (hc' : |c| ≤ m) (h : a + b + c = 0) : 2 ≤ m := by
  obtain ⟨a1, a2⟩ := abs_le.mp ha'
  obtain ⟨b1, b2⟩ := abs_le.mp hb'
  obtain ⟨c1, c2⟩ := abs_le.mp hc'
  rcases one_le_abs_cases ha with ha | ha <;> rcases one_le_abs_cases hb with hb | hb <;>
    rcases one_le_abs_cases hc with hc | hc <;> linarith

/-- The rounded flow. -/
theorem hasNZFlow_three {S : SG} (hS : S.IsCubic) {r : ℝ} (hr : r < 4)
    (h : S.HasCircularFlow r) : S.HasNZFlow 3 := by
  obtain ⟨-, φ, hφ, hb⟩ := h
  have h1 : ∀ e i, 1 ≤ |φ e i| := fun e i ↦ by rw [abs_end hφ]; exact (hb e).1
  have h3 : ∀ e i, |φ e i| < 3 := fun e i ↦ by rw [abs_end hφ]; linarith [(hb e).2]
  refine ⟨by norm_num, fun e i ↦ rd (φ e i), ⟨fun e ↦ ?_, fun v ↦ ?_⟩, fun e ↦ ?_⟩
  · rw [hφ.ends e, SG.sgn]
    split_ifs
    · simp
    · rw [neg_one_mul, neg_one_mul, rd_neg (h1 e 0)]
  · obtain ⟨a, b, c, hs⟩ := exists_three_ends S v (hS v)
    have h0 := hφ.vertex v
    rw [hs] at h0 ⊢
    exact rd_sum (h1 _ _) (h1 _ _) (h1 _ _) (h3 _ _) (h3 _ _) (h3 _ _) h0
  · change (∃ z : ℤ, rd (φ e 0) = z) ∧ 1 ≤ |rd (φ e 0)| ∧ |rd (φ e 0)| ≤ ((3 : ℕ) : ℝ) - 1
    rcases rd_values (φ e 0) with h | h | h | h <;> rw [h]
    · exact ⟨⟨2, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨-2, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨1, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨-1, by norm_num⟩, by norm_num, by norm_num⟩

/-- A nonempty cubic graph has no circular `r`-flow with `r < 3`. -/
theorem three_le {S : SG} (hS : S.IsCubic) (hV : Nonempty S.V) {r : ℝ}
    (h : S.HasCircularFlow r) : 3 ≤ r := by
  obtain ⟨-, φ, hφ, hb⟩ := h
  obtain ⟨v⟩ := hV
  obtain ⟨a, b, c, hs⟩ := exists_three_ends S v (hS v)
  have h0 := hφ.vertex v
  rw [hs] at h0
  have h1 : ∀ e i, 1 ≤ |φ e i| := fun e i ↦ by rw [abs_end hφ]; exact (hb e).1
  have h2 : ∀ e i, |φ e i| ≤ r - 1 := fun e i ↦ by rw [abs_end hφ]; exact (hb e).2
  linarith [exists_two_le (h1 _ _) (h1 _ _) (h1 _ _) (h2 _ _) (h2 _ _) (h2 _ _) h0]

/-- A nowhere-zero `k`-flow is a circular `k`-flow. -/
theorem HasNZFlow.circular {S : SG} {k : ℕ} (h : S.HasNZFlow k) : S.HasCircularFlow k := by
  obtain ⟨hk, φ, hφ, hb⟩ := h
  exact ⟨by exact_mod_cast hk, φ, hφ, fun e ↦ (hb e).2⟩

end Round
end SignedFlowSix
end GraphPuzzles
