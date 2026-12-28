module

public import GraphPuzzles.FrankNonStrong.RimBasic
public import GraphPuzzles.FrankPermutation.FColourMain

@[expose] public section

/-!
# Values of a signed assignment at the ends of an edge

Local tests in terms of `valueAt`, the unit assignment of one edge, reversal on a component.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem div_eq_sum (hs : G.IsSimple) (h : E → ℤ) (v : V) :
    divergence G h v = ∑ e, valueAt G h e v := by
  unfold divergence
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 := hs.loopless e
  unfold valueAt
  by_cases h0 : G.endAt e 0 = v
  · have h2 : G.endAt e 1 ≠ v := fun h ↦ h1 (h0.trans h.symm)
    simp [h0, h2]
  · by_cases h2 : G.endAt e 1 = v <;> simp [h0, h2]

theorem value_zero {h : E → ℤ} {e : E} {v : V} (hv : ¬ AtVertex G e v) : valueAt G h e v = 0 := by
  have h3 : AtVertex G e v ↔ G.endAt e 0 = v ∨ G.endAt e 1 = v := Fin.exists_fin_two
  rw [h3] at hv
  unfold valueAt
  simp only [not_or.1 hv, ↓reduceIte]

/-- The divergence at a vertex with exactly three edges. -/
theorem div_three (hs : G.IsSimple) (h3 : ∀ v, G.degree v = 3) {v : V} {e f g : E}
    (he : AtVertex G e v) (hf : AtVertex G f v) (hg : AtVertex G g v) (hef : e ≠ f) (heg : e ≠ g)
    (hfg : f ≠ g) (h : E → ℤ) :
    divergence G h v = valueAt G h e v + valueAt G h f v + valueAt G h g v := by
  have h1 : (Finset.univ.filter fun e ↦ AtVertex G e v).card = 3 := by
    rw [← degIn_eq hs, ← h3 v]
    exact Fintype.card_subtype (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = v) |>.symm
  have h2 : ({e, f, g} : Finset E) = Finset.univ.filter fun e ↦ AtVertex G e v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [*]
    · rw [h1, Finset.card_eq_three.2 ⟨e, f, g, hef, heg, hfg, rfl⟩]
  rw [div_eq_sum hs, ← Finset.sum_subset (Finset.subset_univ ({e, f, g} : Finset E))]
  · rw [Finset.sum_insert (by simp [hef, heg]), Finset.sum_insert (by simp [hfg]),
      Finset.sum_singleton, add_assoc]
  · intro x _ hx
    refine value_zero fun hxv ↦ hx ?_
    rw [h2]
    simp [hxv]

/-- Both ends of an edge have opposite values. -/
theorem value_joins (hs : G.IsSimple) {e : E} {a b : V} (hj : G.Joins e a b) (h : E → ℤ) :
    valueAt G h e b = -valueAt G h e a := by
  have h1 := joins_ne hs hj
  unfold valueAt
  rcases hj with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2]
  · simp [h1]
  · simp [h1.symm]

theorem value_abs {e : E} {a : V} (ha : AtVertex G e a) (h : E → ℤ) :
    valueAt G h e a = h e ∨ valueAt G h e a = -h e := by
  have h3 : AtVertex G e a ↔ G.endAt e 0 = a ∨ G.endAt e 1 = a := Fin.exists_fin_two
  rw [h3] at ha
  unfold valueAt
  by_cases h0 : G.endAt e 0 = a
  · simp [h0]
  · simp [h0, ha.resolve_left h0]

theorem value_f (F U : E → ℤ) (e : E) (v : V) :
    valueAt G (fOf F U) e v = valueAt G F e v + 2 * valueAt G U e v := by
  unfold valueAt fOf
  split_ifs <;> ring

theorem value_g (F U : E → ℤ) (e : E) (v : V) :
    valueAt G (gOf F U) e v = 2 * valueAt G F e v - valueAt G U e v := by
  unfold valueAt gOf
  split_ifs <;> ring

theorem div_f (hs : G.IsSimple) (F U : E → ℤ) (v : V) :
    divergence G (fOf F U) v = divergence G F v + 2 * divergence G U v := by
  simp only [div_eq_sum hs, value_f, Finset.sum_add_distrib, Finset.mul_sum]

theorem div_g (hs : G.IsSimple) (F U : E → ℤ) (v : V) :
    divergence G (gOf F U) v = 2 * divergence G F v - divergence G U v := by
  simp only [div_eq_sum hs, value_g, Finset.sum_sub_distrib, Finset.mul_sum]

theorem tail_iff (hs : G.IsSimple) {h : E → ℤ} {e : E} (he : h e ≠ 0) (v : V) :
    tail G (orientationOf h) e = v ↔ 0 < valueAt G h e v := by
  have h1 := hs.loopless e
  unfold tail orientationOf valueAt
  by_cases hp : h e < 0
  · simp only [hp, ↓reduceIte]
    constructor
    · rintro rfl
      simp [h1, hp]
    · intro h2
      split_ifs at h2 with h3 h4
      · omega
      · exact h4
      · omega
  · simp only [hp, ↓reduceIte]
    constructor
    · rintro rfl
      simp only [↓reduceIte]
      omega
    · intro h2
      split_ifs at h2 with h3 h4
      · exact h3
      · omega
      · omega

theorem head_iff (hs : G.IsSimple) {h : E → ℤ} {e : E} (he : h e ≠ 0) (v : V) :
    head G (orientationOf h) e = v ↔ valueAt G h e v < 0 := by
  have h1 := hs.loopless e
  have h01 : Fin.rev (0 : Fin 2) = 1 := rfl
  have h10 : Fin.rev (1 : Fin 2) = 0 := rfl
  unfold head orientationOf valueAt
  by_cases hp : h e < 0
  · simp only [hp, ↓reduceIte, h10]
    constructor
    · rintro rfl
      simp only [↓reduceIte]
      omega
    · intro h2
      split_ifs at h2 with h3 h4
      · exact h3
      · omega
      · omega
  · simp only [hp, ↓reduceIte, h01]
    constructor
    · rintro rfl
      simp only [h1, ↓reduceIte]
      omega
    · intro h2
      split_ifs at h2 with h3 h4
      · omega
      · exact h4
      · omega

/-- The local test at both ends: at each end the divergence is zero and the edge has weight one, or
another edge has the same direction with respect to this end. -/
theorem passes_of (hZ : ZeroStatement.{u, v}) (hs : G.IsSimple) (h3 : ∀ v, G.degree v = 3)
    {h : E → ℤ} (h0 : ∀ e, h e ≠ 0) {e : E}
    (hv : ∀ v, AtVertex G e v → (|h e| = 1 ∧ divergence G h v = 0) ∨
      ∃ e', e' ≠ e ∧ 0 < valueAt G h e v * valueAt G h e' v) :
    PassesLocal G (orientationOf h) e := by
  constructor
  · have h4 := (tail_iff hs (h0 e) (tail G (orientationOf h) e)).1 rfl
    rcases hv (tail G (orientationOf h) e) ⟨_, rfl⟩ with ⟨h1, h2⟩ | ⟨e', hne, h2⟩
    · exact (hZ V E G h h3 h0 e h1).1 h2
    · exact ⟨e', hne, (tail_iff hs (h0 e') _).2 (pos_of_mul_pos_right h2 h4.le)⟩
  · have h4 := (head_iff hs (h0 e) (head G (orientationOf h) e)).1 rfl
    rcases hv (head G (orientationOf h) e) ⟨_, rfl⟩ with ⟨h1, h2⟩ | ⟨e', hne, h2⟩
    · exact (hZ V E G h h3 h0 e h1).2 h2
    · exact ⟨e', hne, (head_iff hs (h0 e') _).2 (by nlinarith)⟩

/-- The unit assignment of one edge, directed away from `a`. -/
def unitAt (G : LoopMultigraph V E) (e : E) (a : V) : E → ℤ := fun f ↦
  if f = e then (if G.endAt e 0 = a then 1 else -1) else 0

theorem value_unit (hs : G.IsSimple) {e : E} {a b : V} (hj : G.Joins e a b) (v : V) :
    valueAt G (unitAt G e a) e v = (if v = a then 1 else 0) - if v = b then 1 else 0 := by
  have h1 := joins_ne hs hj
  unfold valueAt unitAt
  rcases hj with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> subst h0 h2
  · by_cases hv : G.endAt e 0 = v
    · subst hv; simp [h1]
    · by_cases hv' : G.endAt e 1 = v
      · subst hv'; simp [h1.symm, h1]
      · simp [hv, hv', Ne.symm hv, Ne.symm hv']
  · by_cases hv : G.endAt e 0 = v
    · subst hv; simp [h1.symm]
    · by_cases hv' : G.endAt e 1 = v
      · subst hv'; simp [h1.symm, h1]
      · simp [hv, hv', Ne.symm hv, Ne.symm hv']

theorem value_unit_ne {e f : E} (a : V) (hne : f ≠ e) (v : V) :
    valueAt G (unitAt G e a) f v = 0 := by
  unfold valueAt unitAt
  simp [hne]

theorem div_unit (hs : G.IsSimple) {e : E} {a b : V} (hj : G.Joins e a b) (v : V) :
    divergence G (unitAt G e a) v = (if v = a then 1 else 0) - if v = b then 1 else 0 := by
  rw [div_eq_sum hs, Finset.sum_eq_single e, value_unit hs hj]
  · exact fun f _ hf ↦ value_unit_ne a hf v
  · exact fun h ↦ absurd (Finset.mem_univ e) h

theorem value_sum {ι : Type*} (I : Finset ι) (U : ι → E → ℤ) (e : E) (v : V) :
    valueAt G (fun e ↦ ∑ i ∈ I, U i e) e v = ∑ i ∈ I, valueAt G (U i) e v := by
  unfold valueAt
  split_ifs <;> simp

theorem div_sum (hs : G.IsSimple) {ι : Type*} (I : Finset ι) (U : ι → E → ℤ) (v : V) :
    divergence G (fun e ↦ ∑ i ∈ I, U i e) v = ∑ i ∈ I, divergence G (U i) v := by
  simp only [div_eq_sum hs, value_sum]
  exact Finset.sum_comm

/-- Reversal on a vertex set. -/
def flipOn (G : LoopMultigraph V E) (K : Finset V) (F : E → ℤ) : E → ℤ := fun e ↦
  if G.endAt e 0 ∈ K then -F e else F e

theorem flip_signs {K : Finset V} {S : Finset E} {F : E → ℤ} (h : IsSigns S F) :
    IsSigns S (flipOn G K F) := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · simp [flipOn, h.1 e he]
  · have := h.2 e he
    unfold flipOn
    split_ifs <;> omega

/-- On a set that no edge of the support leaves, reversal changes the values at its vertices. -/
theorem value_flip {K : Finset V} {S : Finset E} {F : E → ℤ} (h : IsSigns S F)
    (hK : ∀ e ∈ S, ¬ Crosses G K e) (e : E) (v : V) :
    valueAt G (flipOn G K F) e v = if v ∈ K then -valueAt G F e v else valueAt G F e v := by
  by_cases he : e ∈ S
  · have h1 := hK e he
    rw [crosses_iff_ne] at h1
    unfold valueAt flipOn
    by_cases h0 : G.endAt e 0 = v
    · subst h0
      simp
    · by_cases h2 : G.endAt e 1 = v
      · subst h2
        by_cases h3 : G.endAt e 0 ∈ K
        · have h4 : G.endAt e 1 ∈ K := by tauto
          simp [h0, h3, h4]
        · have h4 : G.endAt e 1 ∉ K := by tauto
          simp [h0, h3, h4]
      · simp [h0, h2]
  · have h1 := h.1 e he
    unfold valueAt flipOn
    simp [h1]

theorem div_flip (hs : G.IsSimple) {K : Finset V} {S : Finset E} {F : E → ℤ} (h : IsSigns S F)
    (hK : ∀ e ∈ S, ¬ Crosses G K e) (hF : ∀ v, divergence G F v = 0) (v : V) :
    divergence G (flipOn G K F) v = 0 := by
  have h1 := hF v
  rw [div_eq_sum hs] at h1 ⊢
  simp only [value_flip h hK]
  split_ifs
  · rw [Finset.sum_neg_distrib, h1, neg_zero]
  · exact h1

end Rim
end FrankNonStrong
end GraphPuzzles
