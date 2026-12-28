module

public import GraphPuzzles.FrankNonStrong.PreKempe
public import GraphPuzzles.FrankPermutation.FColourDirection

@[expose] public section

/-!
# Directions of the paths and circuits of two colours

`kempeDirect`: directions with prescribed signs, reversal of a component, uniqueness on a component,
and the signs at the two ends of a path.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S : Finset V} {c : E → Fin 3} {a b : Fin 3}

/-! ### Values at a vertex -/

theorem valueAt_eq (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (U : E → ℤ) (e : E) (v : V) :
    valueAt G U e v = (if G.endAt e 0 = v then U e else 0) - if G.endAt e 1 = v then U e else 0 := by
  have := hl e
  unfold valueAt
  by_cases h0 : G.endAt e 0 = v
  · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ this (h0.trans h1.symm)
    simp [h0, h1]
  · by_cases h1 : G.endAt e 1 = v <;> simp [h0, h1]

theorem divergence_eq_valueAt (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (U : E → ℤ) (v : V) :
    divergence G U v = ∑ e, valueAt G U e v :=
  Finset.sum_congr rfl fun e _ ↦ (valueAt_eq hl U e v).symm

theorem valueAt_of_not {U : E → ℤ} {e : E} {v : V} (h : ¬ AtVertex G e v) :
    valueAt G U e v = 0 := by
  rw [atVertex_iff, not_or] at h
  simp [valueAt, h.1, h.2]

theorem valueAt_of_zero {U : E → ℤ} {e : E} {v : V} (h : U e = 0) : valueAt G U e v = 0 := by
  simp [valueAt, h]

theorem valueAt_congr {U U' : E → ℤ} {e : E} {v : V} (h : U e = U' e) :
    valueAt G U e v = valueAt G U' e v := by
  simp [valueAt, h]

theorem valueAt_inj {U U' : E → ℤ} {e : E} {v : V} (he : AtVertex G e v)
    (h : valueAt G U e v = valueAt G U' e v) : U e = U' e := by
  unfold valueAt at h
  by_cases h0 : G.endAt e 0 = v
  · simpa [h0] using h
  · have h1 := (atVertex_iff.1 he).resolve_left h0
    simpa [h0, h1] using h

theorem divergence_congr {U U' : E → ℤ} {v : V} (h : ∀ e, AtVertex G e v → U e = U' e) :
    divergence G U v = divergence G U' v := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : AtVertex G e v
  · rw [h e he]
  · rw [atVertex_iff, not_or] at he
    simp [he.1, he.2]

theorem divergence_neg (U : E → ℤ) (v : V) :
    divergence G (fun e ↦ -U e) v = -divergence G U v := by
  unfold divergence
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

/-- The divergence of a vertex set is the sum of the outward values on its cut. -/
theorem sum_divergence (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (U : E → ℤ) (S : Finset V) :
    ∑ v ∈ S, divergence G U v = ∑ e ∈ ports G S, valueAt G U e (innerEnd G S e) := by
  unfold divergence
  rw [Finset.sum_comm, ports, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, valueAt_eq hl]
  have := hl e
  by_cases h0 : G.endAt e 0 ∈ S <;> by_cases h1 : G.endAt e 1 ∈ S
  · simp [Crosses, h0, h1]
  · simp [Crosses, innerEnd, h0, h1, this.symm]
  · simp [Crosses, innerEnd, h0, h1, this]
  · simp [Crosses, h0, h1]

/-! ### Directions -/

/-- `K` is closed at the vertices of `S` for the edges of the colours `a`, `b`. -/
def Closed (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3) (K : E → Prop) :
    Prop :=
  ∀ v ∈ S, ∀ e f, AtVertex G e v → AtVertex G f v → (c e = a ∨ c e = b) → (c f = a ∨ c f = b) →
    K e → K f

theorem directs_zero {U : E → ℤ} (hU : Directs G S c a b U) {e : E}
    (hea : ¬ (c e = a ∨ c e = b)) : U e = 0 :=
  hU.1.1 e fun h ↦ hea (Finset.mem_filter.1 h).2.2

/-- At a vertex of `S` a closed set contains both edges of the two colours or none. -/
theorem closed_cases {K : E → Prop} (hK : Closed G S c a b K) {v : V} (hv : v ∈ S) :
    (∀ e, AtVertex G e v → (c e = a ∨ c e = b) → K e) ∨
      ∀ e, AtVertex G e v → (c e = a ∨ c e = b) → ¬ K e := by
  by_contra h
  rw [not_or] at h
  push Not at h
  obtain ⟨⟨e, he, hea, h1⟩, f, hf, hfa, h2⟩ := h
  exact h1 (hK v hv f e hf he hfa hea h2)

open Classical in
/-- A direction can be reversed on a closed set. -/
theorem directs_reverse {U : E → ℤ} (hU : Directs G S c a b U) {K : E → Prop}
    (hK : Closed G S c a b K) : Directs G S c a b fun f ↦ if K f then -U f else U f := by
  refine ⟨⟨fun e he ↦ ?_, fun e he ↦ ?_⟩, fun v hv ↦ ?_⟩
  · simp [hU.1.1 e he]
  · have := hU.1.2 e he
    dsimp only
    split_ifs <;> omega
  · rcases closed_cases hK hv with h | h
    · rw [divergence_congr (U' := fun e ↦ -U e) fun e he ↦ ?_, divergence_neg, hU.2 v hv, neg_zero]
      by_cases hea : c e = a ∨ c e = b
      · simp [h e he hea]
      · simp [directs_zero hU hea]
    · rw [divergence_congr (U' := U) fun e he ↦ ?_, hU.2 v hv]
      by_cases hea : c e = a ∨ c e = b
      · simp [h e he hea]
      · simp [directs_zero hU hea]

open Classical in
/-- The restriction of a direction to a closed set has divergence zero on `S`. -/
theorem divergence_restrict {U : E → ℤ} (hU : Directs G S c a b U) {K : E → Prop}
    (hK : Closed G S c a b K) {v : V} (hv : v ∈ S) :
    divergence G (fun f ↦ if K f then U f else 0) v = 0 := by
  rcases closed_cases hK hv with h | h
  · rw [divergence_congr (U' := U) fun e he ↦ ?_, hU.2 v hv]
    by_cases hea : c e = a ∨ c e = b
    · simp [h e he hea]
    · simp [directs_zero hU hea]
  · rw [divergence_congr (U' := fun _ ↦ 0) fun e he ↦ ?_]
    · simp [divergence]
    · by_cases hea : c e = a ∨ c e = b
      · simp [h e he hea]
      · simp [directs_zero hU hea]

theorem closed_same (e : E) : Closed G S c a b (SameKempe G S c a b e) :=
  fun _ hv _ _ hf hg hfa hga h ↦ h.trans (same_step hv hf hg hfa hga)

theorem exists_directs (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) : ∃ U, Directs G S c a b U := by
  obtain ⟨U, hU, -, h0⟩ := FColour.directionStatement V E G
    (Finset.univ.filter fun e ↦ Meets G S e ∧ (c e = a ∨ c e = b))
  refine ⟨U, hU, fun v hv ↦ h0 v ?_⟩
  obtain ⟨e, he, hea⟩ := colour_surj h3 hl hc hv a
  obtain ⟨f, hfe, hf, hfa, hall⟩ := partner h3 hl hc hab hv he (.inl hea)
  have : (Finset.univ.filter fun e ↦ Meets G S e ∧ (c e = a ∨ c e = b)) ∩ star G v = {e, f} := by
    ext g
    simp only [Finset.mem_inter, mem_star, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact hall g h2 h1
    · rintro (rfl | rfl)
      · exact ⟨⟨meets_iff.2 ⟨v, hv, he⟩, .inl hea⟩, he⟩
      · exact ⟨⟨meets_iff.2 ⟨v, hv, hf⟩, hfa⟩, hf⟩
  rw [degreeIn_eq_card hl, this, Finset.card_pair hfe.symm]

/-- At a vertex of `S` the two edges of a direction have opposite values. -/
theorem directs_pair (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) {U : E → ℤ} (hU : Directs G S c a b U) {v : V}
    (hv : v ∈ S) {e f : E} (hne : f ≠ e) (he : AtVertex G e v) (hf : AtVertex G f v)
    (hea : c e = a ∨ c e = b) (hfa : c f = a ∨ c f = b) :
    valueAt G U e v + valueAt G U f v = 0 := by
  obtain ⟨g, -, -, -, hall⟩ := partner h3 hl hc hab hv he hea
  obtain rfl := (hall f hf hfa).resolve_left hne
  have h := hU.2 v hv
  rw [divergence_eq_valueAt hl, ← Finset.sum_subset (Finset.subset_univ {e, f}),
    Finset.sum_pair hne.symm] at h
  · exact h
  · intro x _ hx
    by_cases hxv : AtVertex G x v
    · by_cases hxa : c x = a ∨ c x = b
      · exact absurd (hall x hxv hxa) (by simpa using hx)
      · exact valueAt_of_zero (directs_zero hU hxa)
    · exact valueAt_of_not hxv

theorem kempeDirect : KempeDirectStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G S c a b h3 hs hc hab
  have hl := hs.loopless
  refine ⟨fun A s hA hAne hs1 ↦ ?_, fun U hU ↦ ⟨fun e ↦ ?_, ?_, ?_⟩⟩
  · obtain ⟨U, hU⟩ := exists_directs h3 hl hc hab
    let K : E → Prop := fun f ↦ ∃ e ∈ A, SameKempe G S c a b e f ∧ U e ≠ s e
    have hK : Closed G S c a b K := by
      rintro v hv f g hf hg hfa hga ⟨e, he, h1, h2⟩
      exact ⟨e, he, closed_same e v hv f g hf hg hfa hga h1, h2⟩
    refine ⟨_, directs_reverse hU hK, fun e he ↦ ?_⟩
    have hUe : U e = 1 ∨ U e = -1 := hU.1.2 e (by simp [hA e he])
    have hse := hs1 e he
    by_cases h : U e = s e
    · have hn : ¬ K e := by
        rintro ⟨f, hf, h1, h2⟩
        exact h2 (hAne f hf e he h1 ▸ h)
      simp [hn, h]
    · have hy : K e := ⟨e, he, .refl, h⟩
      simp only [hy, ↓reduceIte]
      omega
  · convert directs_reverse hU (closed_same e)
  · intro U' hU' e f hef h
    induction hef with
    | refl => exact h
    | @tail f g _ hfg ih =>
      obtain ⟨hfa, hga, v, hv, hf, hg⟩ := hfg
      by_cases hne : g = f
      · rw [hne]
        exact ih
      · have h1 := directs_pair h3 hl hc hab hU hv hne hf hg hfa hga
        have h2 := directs_pair h3 hl hc hab hU' hv hne hf hg hfa hga
        have h4 := valueAt_congr (G := G) (v := v) ih
        exact valueAt_inj hg (by omega)
  · intro e he f hf hne hea hef
    have h0 := sum_divergence hl (fun x ↦ if SameKempe G S c a b e x then U x else 0) S
    rw [Finset.sum_eq_zero fun v hv ↦ divergence_restrict hU (closed_same e) hv,
      ← Finset.sum_subset (s₁ := {e, f}), Finset.sum_pair hne] at h0
    · rw [valueAt_congr (U' := U) (by simp [show SameKempe G S c a b e e from .refl]),
        valueAt_congr (U' := U) (e := f) (by simp [hef])] at h0
      omega
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact he
      · rwa [Finset.mem_singleton.1 hx]
    · intro x hx hx'
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
      refine valueAt_of_zero ?_
      have : ¬ SameKempe G S c a b e x := fun h ↦
        hx'.2 (end_le_one h3 hl hc hab he hea hx hf hx'.1 hne.symm h hef)
      simp [this]

end Pre
end FrankNonStrong
end GraphPuzzles
