module

public import GraphPuzzles.FrankNonStrong.RimEnd

@[expose] public section

/-!
# Odd circuits of a counterexample, and circuits of length four

Two facts from the conclusion of the proof of Theorem 5.1 of *Graph Puzzles IV.10*. A circuit is
given by its cyclic sequence `s 0, …, s (L - 1)` of vertices.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- `s 0, …, s (L - 1)` is a circuit. -/
structure CycSeq (G : LoopMultigraph V E) (s : ℕ → V) (L : ℕ) : Prop where
  three : 3 ≤ L
  inj : ∀ i < L, ∀ j < L, s i = s j → i = j
  step : ∀ i, i + 1 < L → IsNbr G (s i) (s (i + 1))
  close : IsNbr G (s (L - 1)) (s 0)

/-- Every vertex outside an odd circuit has a neighbour on it. -/
theorem nbr_on {s : ℕ → V} {L : ℕ} (hs : CycSeq G s L) (hL : Odd L) {x : V}
    (hb : IsBipOn G (closedNbhd G x)ᶜ) (hx : ∀ i < L, s i ≠ x) : ∃ i < L, IsNbr G x (s i) := by
  by_contra hcon
  push Not at hcon
  have hout : ∀ i < L, s i ∈ (closedNbhd G x)ᶜ := by
    intro i hi
    rw [Finset.mem_compl, mem_closed]
    rintro (h | h)
    · exact hx i hi h
    · exact hcon i hi h
  obtain ⟨χ, hχ⟩ := hb
  have hedge : ∀ y ∈ (closedNbhd G x)ᶜ, ∀ z ∈ (closedNbhd G x)ᶜ, IsNbr G y z → χ y ≠ χ z := by
    rintro y hy z hz ⟨e, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · have := hχ e ⟨by rwa [h0], by rwa [h1]⟩
      rwa [h0, h1] at this
    · have := hχ e ⟨by rwa [h0], by rwa [h1]⟩
      rw [h0, h1] at this
      exact this.symm
  have hbool : ∀ p q r : Bool, p ≠ q → q ≠ r → r = p := by decide
  have hev : ∀ i, 2 * i < L → χ (s (2 * i)) = χ (s 0) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      exact hbool _ _ _
        (hedge _ (hout _ (by omega)) _ (hout _ (by omega)) (hs.step (2 * i) (by omega)))
        (hedge _ (hout _ (by omega)) _ (hout _ (by omega)) (hs.step (2 * i + 1) (by omega)))
  obtain ⟨m, hm⟩ := hL
  have h1 := hedge _ (hout _ (by omega)) _ (hout _ (by omega)) hs.close
  rw [show L - 1 = 2 * m by omega] at h1
  exact h1 (hev m (by omega))

/-- Every odd circuit has length at least `N / 2`. -/
theorem odd_long (hG : IsSnark G) (hb : ∀ x, IsBipOn G (closedNbhd G x)ᶜ) {s : ℕ → V} {L : ℕ}
    (hs : CycSeq G s L) (hL : Odd L) : Fintype.card V ≤ 2 * L := by
  classical
  have h3 := hs.three
  let K := (Finset.range L).image s
  have hmem : ∀ i < L, s i ∈ K := fun i hi ↦ Finset.mem_image_of_mem s (Finset.mem_range.2 hi)
  have hK : K.card = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact hs.inj i (by simpa using hi) j (by simpa using hj) hij
  have hf : ∀ x, ∃ i, x ∉ K → i < L ∧ IsNbr G x (s i) := by
    intro x
    by_cases hx : x ∈ K
    · exact ⟨0, fun h ↦ absurd hx h⟩
    · obtain ⟨i, hi, h⟩ := nbr_on hs hL (hb x) fun i hi h ↦ hx (h ▸ hmem i hi)
      exact ⟨i, fun _ ↦ ⟨hi, h⟩⟩
  choose f hf using hf
  -- the two neighbours on the circuit
  have htwo : ∀ i < L, ∃ y ∈ K, ∃ z ∈ K, y ≠ z ∧ IsNbr G (s i) y ∧ IsNbr G (s i) z := by
    intro i hi
    have hne : ∀ a < L, ∀ b < L, a ≠ b → s a ≠ s b := fun a ha b hb hab h ↦
      hab (hs.inj a ha b hb h)
    by_cases h0 : i = 0
    · subst h0
      exact ⟨_, hmem (L - 1) (by omega), _, hmem (0 + 1) (by omega),
        hne _ (by omega) _ (by omega) (by omega), anchor_symm hs.close, hs.step 0 (by omega)⟩
    · have hprev : IsNbr G (s i) (s (i - 1)) := by
        have := hs.step (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        exact anchor_symm this
      by_cases hl : i + 1 < L
      · exact ⟨_, hmem (i - 1) (by omega), _, hmem (i + 1) hl,
          hne _ (by omega) _ hl (by omega), hprev, hs.step i hl⟩
      · have h1 : i = L - 1 := by omega
        refine ⟨_, hmem (i - 1) (by omega), _, hmem 0 (by omega),
          hne _ (by omega) _ (by omega) (by omega), hprev, ?_⟩
        rw [h1]
        exact hs.close
  have hcompl : Kᶜ.card ≤ (Finset.range L).card := by
    refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) ?_
    · have hx' : x ∉ K := by simpa using hx
      simpa using (hf x hx').1
    · intro x hx y hy hxy
      have hx' : x ∉ K := by simpa using hx
      have hy' : y ∉ K := by simpa using hy
      by_contra hne
      obtain ⟨hi, h1⟩ := hf x hx'
      obtain ⟨-, h2⟩ := hf y hy'
      rw [← hxy] at h2
      obtain ⟨p, hp, q, hq, hpq, h4, h5⟩ := htwo _ hi
      have h6 : ({x, y, p, q} : Finset V) ⊆ nbrs G (s (f x)) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_nbrs]
        rcases hz with rfl | rfl | rfl | rfl
        · exact anchor_symm h1
        · exact anchor_symm h2
        · exact h4
        · exact h5
      have h7 := (Finset.card_le_card h6).trans (card_nbrs hG _)
      have hxp : x ≠ p := fun h ↦ hx' (h ▸ hp)
      have hxq : x ≠ q := fun h ↦ hx' (h ▸ hq)
      have hyp : y ≠ p := fun h ↦ hy' (h ▸ hp)
      have hyq : y ≠ q := fun h ↦ hy' (h ▸ hq)
      rw [Finset.card_insert_of_notMem (by simp [hne, hxp, hxq]),
        Finset.card_insert_of_notMem (by simp [hyp, hyq]), Finset.card_pair hpq] at h7
      omega
  rw [Finset.card_compl, hK, Finset.card_range] at hcompl
  omega

theorem inside_joins {e : E} {a b : V} {S : Finset V} (h : G.Joins e a b) (ha : a ∈ S)
    (hb : b ∈ S) : Inside G S e := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨by rwa [h0], by rwa [h1]⟩
  · exact ⟨by rwa [h0], by rwa [h1]⟩

/-- A snark of girth at least six has no circuit of length four. -/
theorem no_four (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) (h6 : GirthAtLeast G 6)
    {x y z t : V} (hxz : x ≠ z) (hyt : y ≠ t) (h1 : IsNbr G x y) (h2 : IsNbr G y z)
    (h3 : IsNbr G z t) (h4 : IsNbr G t x) : False := by
  classical
  have hs := hG.simple
  obtain ⟨-, -, -, -, hgirth, hforest, -, -⟩ := (hB V E G).2 hG
  let S : Finset V := {x, y, z, t}
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S]
  have hz : z ∈ S := by simp [S]
  have ht : t ∈ S := by simp [S]
  have hS : S.card ≤ 4 := Finset.card_le_four
  have hno : ¬ HasCycle G S := fun h ↦ by have := hgirth 6 h6 S h; omega
  have hc := hforest S ⟨x, hx⟩ hno
  have hcount := Forest.cutCountStatement V E G hG.cubic S
  obtain ⟨e₁, h1⟩ := h1
  obtain ⟨e₂, h2⟩ := h2
  obtain ⟨e₃, h3⟩ := h3
  obtain ⟨e₄, h4⟩ := h4
  have nxy := joins_ne hs h1
  have nyz := joins_ne hs h2
  have nzt := joins_ne hs h3
  have ntx := joins_ne hs h4
  have d12 : e₁ ≠ e₂ := by rintro rfl; have := joins_pair h1 h2; tauto
  have d13 : e₁ ≠ e₃ := by rintro rfl; have := joins_pair h1 h3; tauto
  have d14 : e₁ ≠ e₄ := by rintro rfl; have := joins_pair h1 h4; tauto
  have d23 : e₂ ≠ e₃ := by rintro rfl; have := joins_pair h2 h3; tauto
  have d24 : e₂ ≠ e₄ := by rintro rfl; have := joins_pair h2 h4; tauto
  have d34 : e₃ ≠ e₄ := by rintro rfl; have := joins_pair h3 h4; tauto
  have hin : ({e₁, e₂, e₃, e₄} : Finset E).card ≤ insideCard G Finset.univ S := by
    refine Finset.card_le_card fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact inside_joins h1 hx hy
    · exact inside_joins h2 hy hz
    · exact inside_joins h3 hz ht
    · exact inside_joins h4 ht hx
  rw [Finset.card_insert_of_notMem (by simp [d12, d13, d14]),
    Finset.card_insert_of_notMem (by simp [d23, d24]), Finset.card_pair d34] at hin
  omega

end Rim
end FrankNonStrong
end GraphPuzzles
