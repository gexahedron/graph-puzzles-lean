module

public import GraphPuzzles.FrankNonStrong.CutsSplit

@[expose] public section

/-!
# Lane `cuts`: a rim that omits an inner vertex of a bipartite shore

If `G[A]` is bipartite, `w ∈ A` and all neighbours of `w` are in `A`, then each of the three gaps of
a rim omitting `w` contains two edges of the cut of `A`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

theorem exists_step (p : ℕ → Prop) {s t : ℕ} (hst : s ≤ t) (h : ¬ (p s ↔ p t)) :
    ∃ i, s ≤ i ∧ i < t ∧ ¬ (p i ↔ p (i + 1)) := by
  induction t, hst using Nat.le_induction with
  | base => exact absurd Iff.rfl h
  | succ n hn ih =>
    by_cases h1 : p s ↔ p n
    · exact ⟨n, hn, by omega, fun h2 ↦ h (h1.trans h2)⟩
    · obtain ⟨i, h2, h3, h4⟩ := ih h1
      exact ⟨i, h2, by omega, h4⟩

/-- The places in `[s, t)` where the reading enters or leaves `A`. -/
def steps (r : ℕ → V) (A : Finset V) (s t : ℕ) : Finset ℕ :=
  (Finset.Ico s t).filter fun i ↦ ¬ (r i ∈ A ↔ r (i + 1) ∈ A)

omit [Fintype V] in
theorem steps_add (r : ℕ → V) (A : Finset V) {s t u : ℕ} (h1 : s ≤ t) (h2 : t ≤ u) :
    (steps r A s u).card = (steps r A s t).card + (steps r A t u).card := by
  unfold steps
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive s t u)

omit [DecidableEq E] in
/-- A gap of odd length between two vertices of one colour leaves `A` and returns. -/
theorem two_steps {C : Finset E} {R A : Finset V} {r : ℕ → V} (hr : IsReading G C R r)
    {χ : V → Bool} (hχ : ∀ e, Inside G A e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) {s t : ℕ}
    (hst : s ≤ t) (hs : r s ∈ A) (ht : r t ∈ A) (hc : χ (r s) = χ (r t)) (ho : Odd (t - s)) :
    2 ≤ (steps r A s t).card := by
  have hj : ∃ j, s ≤ j ∧ j ≤ t ∧ r j ∉ A := by
    by_contra hall
    push Not at hall
    have halt : ∀ m, s + m ≤ t → (χ (r (s + m)) = χ (r s) ↔ Even m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        obtain ⟨e, -, he⟩ := hr.step (s + m)
        have a1 := hall (s + m) (by omega) (by omega)
        have a2 := hall (s + m + 1) (by omega) (by omega)
        have h2 : χ (r (s + m)) ≠ χ (r (s + m + 1)) := by
          rcases he with ⟨e0, e1⟩ | ⟨e0, e1⟩
          · have := hχ e ⟨by rw [e0]; exact a1, by rw [e1]; exact a2⟩
            rwa [e0, e1] at this
          · have := hχ e ⟨by rw [e0]; exact a2, by rw [e1]; exact a1⟩
            rw [e0, e1] at this
            exact this.symm
        rw [Nat.even_add_one, ← h1, ← add_assoc]
        revert h2
        cases χ (r (s + m)) <;> cases χ (r (s + m + 1)) <;> cases χ (r s) <;> simp
    have h3 := (halt (t - s) (by omega)).mp (by rw [Nat.add_sub_cancel' hst, hc])
    exact (Nat.not_even_iff_odd.mpr ho) h3
  obtain ⟨j, j1, j2, j3⟩ := hj
  obtain ⟨a, a1, a2, a3⟩ := exists_step (fun i ↦ r i ∈ A) j1 (by simp [hs, j3])
  obtain ⟨b, b1, b2, b3⟩ := exists_step (fun i ↦ r i ∈ A) j2 (by simp [ht, j3])
  have : ({a, b} : Finset ℕ) ⊆ steps r A s t := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, a3⟩
    · obtain rfl := Finset.mem_singleton.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, b3⟩
  calc 2 = ({a, b} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
    _ ≤ _ := Finset.card_le_card this

omit [DecidableEq E] in
/-- Different places of one turn give different edges. -/
theorem steps_le {C : Finset E} {R A : Finset V} {r : ℕ → V} (hr : IsReading G C R r)
    (h3 : 3 ≤ R.card) (hinj : ∀ i j, r i = r j ↔ i % R.card = j % R.card) :
    (steps r A 0 R.card).card ≤ (C.filter (Crosses G A)).card := by
  choose e he hj using hr.step
  refine Finset.card_le_card_of_injOn e ?_ ?_
  · intro i hi
    have hi := (Finset.mem_filter.mp hi).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨he i, ?_⟩)
    unfold Crosses
    rcases hj i with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1] <;> tauto
  · intro i hi j hj' hij
    have hi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
    have hj' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj').1).2
    have h1 := hj i
    have h2 := hj j
    rw [hij] at h1
    have h4 : r i = r j ∨ (r i = r (j + 1) ∧ r (i + 1) = r j) := by
      rcases h1 with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases h2 with ⟨b0, b1⟩ | ⟨b0, b1⟩
      · exact .inl (a0.symm.trans b0)
      · exact .inr ⟨a0.symm.trans b0, a1.symm.trans b1⟩
      · exact .inr ⟨a1.symm.trans b1, a0.symm.trans b0⟩
      · exact .inl (a1.symm.trans b1)
    rcases h4 with h4 | ⟨h4, h5⟩
    · have := (hinj i j).mp h4
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj'] at this
    · exfalso
      have h4 := (hinj i (j + 1)).mp h4
      have h5 := (hinj (i + 1) j).mp h5
      rw [Nat.mod_eq_of_lt hi] at h4
      rw [Nat.mod_eq_of_lt hj'] at h5
      rcases Nat.lt_or_ge (j + 1) R.card with c | c
      · rw [Nat.mod_eq_of_lt c] at h4
        rcases Nat.lt_or_ge (i + 1) R.card with d | d
        · rw [Nat.mod_eq_of_lt d] at h5; omega
        · have : i + 1 = R.card := by omega
          rw [this, Nat.mod_self] at h5; omega
      · have : j + 1 = R.card := by omega
        rw [this, Nat.mod_self] at h4
        subst h4
        rw [Nat.mod_eq_of_lt (by omega)] at h5
        omega

/-- The three gaps of a rim omitting `w` contain six edges of the cut of `A`. -/
theorem rim_six (hR : ReadingStatement.{u, v}) (hRG : RimGapsStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (hP : ¬ HasPair G) {A : Finset V} {w : V} {C : Finset E}
    (hC : IsRim G w C) (hw : w ∈ A) (hnb : ∀ a, IsAnchor G w a → a ∈ A) {χ : V → Bool}
    (hχ : ∀ e, Inside G A e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) :
    6 ≤ (C.filter (Crosses G A)).card := by
  have hn : (Finset.univ.erase w).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  obtain ⟨h3, hex, hall⟩ := hR V E G C (Finset.univ.erase w) hG.simple
    (by rw [hC.conn]; simp) fun x hx ↦ hC.two x (Finset.ne_of_mem_erase hx)
  have hd : 0 < ec G Finset.univ {w} Finset.univ := by
    rw [ec_single_univ, Frame.degreeIn_univ, hG.cubic]; omega
  obtain ⟨f, -, w', hw', a, -, hf⟩ := ec_pos.mp hd
  rw [Finset.mem_singleton.mp hw'] at hf
  have haw : a ≠ w := by
    rintro rfl
    have := ec_self (F := Finset.univ) hG.simple a
    exact ec_zero this (Finset.mem_univ f) (Finset.mem_singleton_self a)
      (Finset.mem_singleton_self a) hf
  have hd' : 0 < ec G C {a} Finset.univ := by rw [ec_single_univ, hC.two a haw]; omega
  obtain ⟨f', hf', a', ha', x, -, hj⟩ := ec_pos.mp hd'
  rw [Finset.mem_singleton.mp ha'] at hj
  obtain ⟨r, hr, hr0, -⟩ := hex a (Finset.mem_erase.mpr ⟨haw, Finset.mem_univ _⟩) f' hf' x hj
  obtain ⟨β, γ, ⟨b1, b2, b3, b4⟩, o1, o2, o3, -⟩ := hRG V E G hG h5 hP w C r hC hr
    (by rw [hr0]; exact ⟨f, hf⟩)
  have an0 := (b4 0 (by omega)).mpr (.inl rfl)
  have anβ := (b4 β (by omega)).mpr (.inr (.inl rfl))
  have anγ := (b4 γ b3).mpr (.inr (.inr rfl))
  have col : ∀ a b, IsAnchor G w a → IsAnchor G w b → χ a = χ b := by
    have : ∀ a, IsAnchor G w a → χ a = !χ w := by
      rintro a ⟨e, he⟩
      have ha := hnb a ⟨e, he⟩
      rcases he with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · have := hχ e ⟨by rw [e0]; exact hw, by rw [e1]; exact ha⟩
        rw [e0, e1] at this
        revert this; cases χ a <;> cases χ w <;> simp
      · have := hχ e ⟨by rw [e0]; exact ha, by rw [e1]; exact hw⟩
        rw [e0, e1] at this
        revert this; cases χ a <;> cases χ w <;> simp
    intro a b ha hb
    rw [this a ha, this b hb]
  have hper : r (Fintype.card V - 1) = r 0 := by have := hr.period 0; rwa [hn, zero_add] at this
  have s1 := two_steps hr hχ (Nat.zero_le β) (hnb _ an0) (hnb _ anβ) (col _ _ an0 anβ)
    (by simpa using o1)
  have s2 := two_steps hr hχ b2.le (hnb _ anβ) (hnb _ anγ) (col _ _ anβ anγ) o2
  have s3 := two_steps hr hχ b3.le (hnb _ anγ) (by rw [hper]; exact hnb _ an0)
    (by rw [hper]; exact col _ _ anγ an0) o3
  have hle := steps_le (A := A) hr h3 (hall r hr).1
  rw [hn, steps_add r A (Nat.zero_le γ) b3.le, steps_add r A (Nat.zero_le β) b2.le] at hle
  omega

omit [DecidableEq E] in
/-- A shore with more vertices than ports has a vertex whose neighbours are all in the shore. -/
theorem exists_inner {A X : Finset V} (h : cutCard G A < X.card) :
    ∃ w ∈ X, w ∉ portEnds G A := by
  by_contra hall
  push Not at hall
  have := Finset.card_le_card (s := X) (t := portEnds G A) hall
  have := card_portEnds_le (G := G) A
  omega

omit [DecidableEq E] in
theorem inner_nbr {A : Finset V} {w : V} (hw : w ∈ A) (hp : w ∉ portEnds G A) :
    ee G {w} Aᶜ = 0 ∧ ∀ a, IsAnchor G w a → a ∈ A := by
  have h0 : ee G {w} Aᶜ = 0 := by
    by_contra h1
    exact hp (mem_portEnds.mpr ⟨hw, Nat.pos_of_ne_zero h1⟩)
  refine ⟨h0, ?_⟩
  rintro a ⟨e, he⟩
  by_contra ha
  exact ec_zero h0 (Finset.mem_univ e) (Finset.mem_singleton_self w) (Finset.mem_compl.mpr ha) he

end Cuts
end FrankNonStrong
end GraphPuzzles
