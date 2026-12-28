module

public import GraphPuzzles.FrankNonStrong.RepairFrame

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The second repair: values of a signed assignment at a vertex

`valueAt G h e v` is the value of `h` on `e` in the direction leaving `v`. The arc of `e` leaves `v`
if it is positive and enters `v` if it is negative. The divergence is the sum of the values, so a
change of `h` on one edge changes the divergence by the change of the value of that edge.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem valueAt_eq_ov (hs : G.IsSimple) (h : E → ℤ) (e : E) (x : V) :
    valueAt G h e x = FMarks.ov G h e x := by
  have := hs.loopless e
  unfold valueAt FMarks.ov
  by_cases h0 : G.endAt e 0 = x
  · have h1 : G.endAt e 1 ≠ x := fun h1 ↦ this (h0.trans h1.symm)
    simp [h0, h1]
  · by_cases h1 : G.endAt e 1 = x <;> simp [h0, h1]

theorem div_eq_sum (hs : G.IsSimple) (h : E → ℤ) (x : V) :
    divergence G h x = ∑ e, valueAt G h e x := by
  rw [FMarks.div_eq]
  exact Finset.sum_congr rfl fun e _ ↦ (valueAt_eq_ov hs h e x).symm

theorem tail_iff (hs : G.IsSimple) {h : E → ℤ} {e : E} (he : h e ≠ 0) (x : V) :
    tail G (orientationOf h) e = x ↔ 0 < valueAt G h e x := by
  rw [valueAt_eq_ov hs]; exact FMarks.tail_iff hs.loopless he x

theorem head_iff (hs : G.IsSimple) {h : E → ℤ} {e : E} (he : h e ≠ 0) (x : V) :
    head G (orientationOf h) e = x ↔ valueAt G h e x < 0 := by
  rw [valueAt_eq_ov hs]; exact FMarks.head_iff hs.loopless he x

theorem value_other (hs : G.IsSimple) (h : E → ℤ) {e : E} {a b : V} (he : G.Joins e a b) :
    valueAt G h e b = -valueAt G h e a := by
  have hab := joins_ne hs he
  unfold valueAt
  rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> simp [hab, hab.symm]

theorem value_zero (h : E → ℤ) {e : E} {x : V} (he : ¬ AtVertex G e x) : valueAt G h e x = 0 := by
  rw [atVertex_iff] at he
  unfold valueAt
  simp only [not_or.mp he, ↓reduceIte]

theorem value_abs (h : E → ℤ) {e : E} {x : V} (he : AtVertex G e x) :
    |valueAt G h e x| = |h e| := by
  unfold valueAt
  by_cases h0 : G.endAt e 0 = x
  · simp only [h0, ↓reduceIte]
  · have h1 := (atVertex_iff.mp he).resolve_left h0
    simp only [h0, h1, ↓reduceIte, abs_neg]

/-- The value is `h e` times a sign that depends on `e` and `x` only. -/
theorem value_mul (h : E → ℤ) (e : E) (x : V) :
    valueAt G h e x = h e * valueAt G (fun _ ↦ 1) e x := by
  unfold valueAt
  split_ifs <;> ring

theorem value_congr {h h' : E → ℤ} {e : E} (he : h e = h' e) (x : V) :
    valueAt G h e x = valueAt G h' e x := by
  rw [value_mul h, value_mul h', he]

theorem value_flip_self (h : E → ℤ) (s : E) (x : V) :
    valueAt G (flipAt h s) s x = -valueAt G h s x := by
  rw [value_mul, value_mul h]
  simp [flipAt]

theorem value_flip_ne (h : E → ℤ) {s e : E} (he : e ≠ s) (x : V) :
    valueAt G (flipAt h s) e x = valueAt G h e x :=
  value_congr (by simp [flipAt, he]) x

theorem value_comb (F U : E → ℤ) (e : E) (x : V) :
    valueAt G (fOf F U) e x = valueAt G F e x + 2 * valueAt G U e x ∧
      valueAt G (gOf F U) e x = 2 * valueAt G F e x - valueAt G U e x := by
  rw [value_mul (fOf F U), value_mul (gOf F U), value_mul F, value_mul U]
  unfold fOf gOf
  constructor <;> ring

/-- A change on one edge. -/
theorem div_change (hs : G.IsSimple) {h h' : E → ℤ} {e₀ : E} (he : ∀ e, e ≠ e₀ → h' e = h e)
    (x : V) : divergence G h' x = divergence G h x + (valueAt G h' e₀ x - valueAt G h e₀ x) := by
  rw [div_eq_sum hs, div_eq_sum hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
    ← Finset.add_sum_erase _ (fun e ↦ valueAt G h e x) (Finset.mem_univ e₀)]
  rw [Finset.sum_congr rfl fun e h1 ↦ value_congr (he e (Finset.ne_of_mem_erase h1)) x]
  ring

theorem div_flip (hs : G.IsSimple) (h : E → ℤ) (s : E) (x : V) :
    divergence G (flipAt h s) x = divergence G h x - 2 * valueAt G h s x := by
  rw [div_change hs (h := h) (e₀ := s) (fun e he ↦ by simp [flipAt, he]), value_flip_self]
  ring

/-- The arc passes the local test: another arc leaves the end `a`, where it starts, and another arc
enters the end `b`. -/
theorem passes (hs : G.IsSimple) {h : E → ℤ} (h0 : ∀ e, h e ≠ 0) {e e₁ e₂ : E} {a b : V}
    (ha : 0 < valueAt G h e a) (hb : valueAt G h e b < 0) (h1 : e₁ ≠ e)
    (ha₁ : 0 < valueAt G h e₁ a) (h2 : e₂ ≠ e) (hb₂ : valueAt G h e₂ b < 0) :
    PassesLocal G (orientationOf h) e := by
  rw [← tail_iff hs (h0 _)] at ha ha₁
  rw [← head_iff hs (h0 _)] at hb hb₂
  exact ⟨⟨e₁, h1, ha₁.trans ha.symm⟩, e₂, h2, hb₂.trans hb.symm⟩

/-- A sum of divergences that vanish outside five vertices. -/
theorem sum_five (S : Finset V) (d : V → ℤ) {a b c e f : V} {α β γ δ ε : ℤ}
    (hd : ∀ x, d x = (if x = a then α else 0) + (if x = b then β else 0) +
      (if x = c then γ else 0) + (if x = e then δ else 0) + (if x = f then ε else 0)) :
    ∑ x ∈ S, d x = (if a ∈ S then α else 0) + (if b ∈ S then β else 0) +
      (if c ∈ S then γ else 0) + (if e ∈ S then δ else 0) + (if f ∈ S then ε else 0) := by
  simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- Refinement of the weight count: if the arc of `e` is the only exit of `S` and `e'` is another
edge of the cut, the size of the cut is at most `|h e| - div(S) + 2 - |h e'|`. -/
theorem cut_le (h : E → ℤ) (h0 : ∀ e, h e ≠ 0) {e e' : E} {S : Finset V}
    (hE : IsOnlyExit G (orientationOf h) S e) (he' : Crosses G S e') (hne : e' ≠ e) :
    (cutCard G S : ℤ) ≤ |h e| - ∑ x ∈ S, divergence G h x + 2 - |h e'| := by
  obtain ⟨-, -, -, h1⟩ := FrankPermutation.outWeight V E G h S
  obtain ⟨h2, h3⟩ := h1 h0 e hE
  have key : (cutCard G S : ℤ) + (|h e| - 1) + (|h e'| - 1) ≤
      Frank.outWeight G h S + Frank.outWeight G h Sᶜ := by
    have hcross : Crosses G S e := by
      obtain ⟨⟨h4, h5⟩, -⟩ := hE
      unfold tail at h4
      unfold head at h5
      unfold Crosses
      by_cases hn : h e < 0
      · simp only [orientationOf, hn, ↓reduceIte] at h4 h5
        exact .inr ⟨h5, h4⟩
      · simp only [orientationOf, hn, ↓reduceIte] at h4 h5
        exact .inl ⟨h4, h5⟩
    have hc1 : ((cutCard G S : ℕ) : ℤ) = ∑ f, if Crosses G S f then (1 : ℤ) else 0 := by
      unfold cutCard
      rw [Finset.card_filter]; push_cast; rfl
    have hc2 : ∑ f, (if f = e then |h e| - 1 else 0) = |h e| - 1 := by simp
    have hc3 : ∑ f, (if f = e' then |h e'| - 1 else 0) = |h e'| - 1 := by simp
    rw [hc1, ← hc2, ← hc3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    unfold Frank.outWeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    have hw : max (h f) 0 + max (-h f) 0 = |h f| := by
      rcases le_total 0 (h f) with h | h
      · rw [max_eq_left h, max_eq_right (by omega), abs_of_nonneg h]; ring
      · rw [max_eq_right h, max_eq_left (by omega), abs_of_nonpos h]; ring
    have h5 := Int.one_le_abs (h0 f)
    have hsum : (if G.endAt f 0 ∈ S ∧ G.endAt f 1 ∉ S then max (h f) 0 else 0) +
        (if G.endAt f 1 ∈ S ∧ G.endAt f 0 ∉ S then max (-h f) 0 else 0) +
        ((if G.endAt f 0 ∈ Sᶜ ∧ G.endAt f 1 ∉ Sᶜ then max (h f) 0 else 0) +
        (if G.endAt f 1 ∈ Sᶜ ∧ G.endAt f 0 ∉ Sᶜ then max (-h f) 0 else 0)) =
        if Crosses G S f then |h f| else 0 := by
      rw [← hw]
      simp only [Finset.mem_compl, not_not, Crosses]
      by_cases h6 : G.endAt f 0 ∈ S <;> by_cases h7 : G.endAt f 1 ∈ S <;> simp [h6, h7, add_comm]
    rw [hsum]
    by_cases h6 : f = e
    · subst h6
      have h7 : f ≠ e' := hne.symm
      simp only [hcross, h7, ↓reduceIte]; omega
    · by_cases h7 : f = e'
      · subst h7
        simp only [he', h6, ↓reduceIte]; omega
      · simp only [h6, h7, ↓reduceIte]
        split_ifs <;> omega
  omega

end Repair
end FrankNonStrong
end GraphPuzzles
