module

public import GraphPuzzles.FrankNonStrong.FiniteCode

@[expose] public section

/-!
# Lemma 5.12: every bit set by `states` is the state of a colouring

The run of `states` through the vertices keeps a partial colouring (`Partial`). At the end it is a
colouring of `H` with its terminals. It is not shown, and not needed, that all colourings are
found.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

open IntervalSpec

/-! ### The bit of a state -/

theorem single_of_filter {T : List ℕ} {a : ℕ} : (T.filter (· == a)).length = 1 →
    ∀ i j : ℕ, T[i]? = some a → T[j]? = some a → i = j := by
  induction T with
  | nil => intro h; simp at h
  | cons x t ih =>
    intro h i j hi hj
    by_cases hx : x = a
    · have h0 : ∀ m : ℕ, t[m]? ≠ some a := by
        intro m hm
        have h1 : t.filter (· == a) = [] := by
          have : ((x :: t).filter (· == a)).length = (t.filter (· == a)).length + 1 := by
            simp [hx]
          exact List.length_eq_zero_iff.mp (by omega)
        have h2 := List.mem_of_getElem? hm
        rw [List.filter_eq_nil_iff] at h1
        exact h1 a h2 (by simp)
      rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · exact absurd hj (h0 j)
      · exact absurd hi (h0 i)
      · exact absurd hi (h0 i)
    · have h1 : (t.filter (· == a)).length = 1 := by
        rw [← h]; simp [hx]
      rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · exact absurd (Option.some.inj hi) hx
      · exact absurd (Option.some.inj hj) hx
      · rw [ih h1 i j hi hj]

theorem stateBit_ok {T : List ℕ} {n : ℕ} (h : (stateBit T).testBit n = true) :
    ∃ a b, a < b ∧ b < 5 ∧ n = 5 * a + b ∧ (T.filter (· == T.getD a 9)).length = 1 ∧
      (T.filter (· == T.getD b 9)).length = 1 := by
  unfold stateBit at h
  simp only at h
  split at h
  · rename_i a b he
    have hs : ([a, b] : List ℕ).Pairwise (· < ·) := by
      rw [← he]; exact List.Pairwise.filter _ List.pairwise_lt_range
    have ha : a ∈ [a, b] := by simp
    have hb : b ∈ [a, b] := by simp
    rw [← he, List.mem_filter, List.mem_range] at ha hb
    refine ⟨a, b, by simpa using hs, hb.1, ?_, by simpa using ha.2, by simpa using hb.2⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    exact (of_decide_eq_true h).symm
  · simp at h

/-! ### Partial colourings -/

/-- The vertices `0, …, x - 1` are coloured: `α v` and `α (v + 1)` are the colours of the edges
before and after the vertex `v`, and `β v` is the colour of its chord or terminal. -/
structure Partial (n : ℕ) (mu : Array ℕ) (l s h x c : ℕ) (q : Array ℕ) (α β : ℕ → ℕ) : Prop where
  size : q.size = n
  first : α 0 = 0
  last : α x = c
  lt : ∀ v ≤ x, α v < 3
  col : ∀ v < x, β v < 3 ∧ α v ≠ α (v + 1) ∧ α v ≠ β v ∧ α (v + 1) ≠ β v ∧ q[v]? = some (β v)
  chord : ∀ v < x, mu.getD v v < v → v ≠ l → v ≠ s → v ≠ h → β (mu.getD v v) = β v

theorem Partial.step {n : ℕ} {mu : Array ℕ} {l s h x c : ℕ} {q : Array ℕ} {α β : ℕ → ℕ}
    (hP : Partial n mu l s h x c q α β) (hx : x < n) {d e : ℕ} (hd : d < 3) (hdc : d ≠ c)
    (he : e < 3) (hec : e ≠ c) (hed : e ≠ d)
    (hch : mu.getD x x < x → x ≠ l → x ≠ s → x ≠ h → q.getD (mu.getD x x) 9 = e) :
    Partial n mu l s h (x + 1) d (q.setIfInBounds x e) (fun v ↦ if v = x + 1 then d else α v)
      (fun v ↦ if v = x then e else β v) := by
  have hl := hP.last
  constructor
  · simpa using hP.size
  · have : ¬ 0 = x + 1 := by omega
    simp only [this, ↓reduceIte]; exact hP.first
  · simp
  · intro v hv
    by_cases h1 : v = x + 1
    · simpa only [h1, ↓reduceIte] using hd
    · simp only [h1, ↓reduceIte]; exact hP.lt v (by omega)
  · intro v hv
    have h1 : ¬ v = x + 1 := by omega
    simp only [h1, ↓reduceIte]
    rw [Array.getElem?_setIfInBounds]
    by_cases h2 : v = x
    · subst h2
      simp only [↓reduceIte, hP.size, hx, and_true]
      omega
    · have h3 : ¬ v + 1 = x + 1 := by omega
      have h4 : ¬ x = v := by omega
      simp only [h2, h3, h4, ↓reduceIte]
      exact hP.col v (by omega)
  · intro v hv h1 h2 h3 h4
    by_cases h5 : v = x
    · subst h5
      have h6 : ¬ mu.getD v v = v := by omega
      simp only [h6, ↓reduceIte]
      have h7 := hch h1 h2 h3 h4
      rw [Array.getD_eq_getD_getElem?, (hP.col _ h1).2.2.2.2] at h7
      exact h7
    · have h6 : ¬ mu.getD v v = x := by omega
      simp only [h5, h6, ↓reduceIte]
      exact hP.chord v (by omega) h1 h2 h3 h4

theorem states_ok {k : ℕ} {mu : Array ℕ} {l s h n : ℕ} : ∀ (m x c : ℕ) (q : Array ℕ) (α β : ℕ → ℕ),
    x + m = 2 * k + 1 → Partial (2 * k + 1) mu l s h x c q α β →
    (states k mu l s h 0 m x c q).testBit n = true →
    ∃ c' q' α' β', Partial (2 * k + 1) mu l s h (2 * k + 1) c' q' α' β' ∧
      (stateBit [0, q'.getD l 9, q'.getD s 9, q'.getD h 9, c']).testBit n = true
  | 0, x, c, q, α, β, hx, hP, ht => by
    have : x = 2 * k + 1 := by omega
    subst this
    exact ⟨c, q, α, β, hP, ht⟩
  | m + 1, x, c, q, α, β, hx, hP, ht => by
    have hc : c < 3 := by rw [← hP.last]; exact hP.lt x le_rfl
    have try1 : ∀ d, d < 3 → d ≠ c →
        (if (decide (mu.getD x x < x) && x != l && x != s && x != h &&
            q.getD (mu.getD x x) 9 != 3 - c - d) = true then 0
          else states k mu l s h 0 m (x + 1) d (q.setIfInBounds x (3 - c - d))).testBit n = true →
        ∃ c' q' α' β', Partial (2 * k + 1) mu l s h (2 * k + 1) c' q' α' β' ∧
          (stateBit [0, q'.getD l 9, q'.getD s 9, q'.getD h 9, c']).testBit n = true := by
      intro d hd hdc h1
      split_ifs at h1 with h2
      · simp at h1
      · refine states_ok m (x + 1) d _ _ _ (by omega)
          (hP.step (by omega) hd hdc (by omega) (by omega) (by omega) ?_) h1
        intro g1 g2 g3 g4
        by_contra g5
        refine h2 ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩
    simp only [states, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · exact try1 _ (by omega) (by omega) ht
    · exact try1 _ (by omega) (by omega) ht

/-- **Every bit of `states` is a state.** Here `l`, `s`, `h` are positions of the paper. -/
theorem state_of_bit {k : ℕ} {μ : ℕ → ℕ} {mu : Array ℕ} {l s h n : ℕ}
    (hr : Repr (2 * k + 1) μ mu) (hμ : IsHoled k μ h) (hl : μ l = s) (hsl : μ s = l)
    (hlm : l ∈ Finset.Icc 1 (2 * k + 1)) (hsm : s ∈ Finset.Icc 1 (2 * k + 1))
    (hhm : h ∈ Finset.Icc 1 (2 * k + 1))
    (ht : (states k mu (l - 1) (s - 1) (h - 1) 0 (2 * k + 1) 0 0
      (Array.replicate (2 * k + 1) 9)).testBit n = true) :
    ∃ i j : Fin 5, i < j ∧ n = 5 * i + j ∧ IsHState k μ l s h i j := by
  have hP0 : Partial (2 * k + 1) mu (l - 1) (s - 1) (h - 1) 0 0 (Array.replicate (2 * k + 1) 9)
      (fun _ ↦ 0) (fun _ ↦ 0) := by
    constructor <;> simp
  obtain ⟨c, q, α, β, hP, hb⟩ := states_ok (2 * k + 1) 0 0 _ _ _ (by omega) hP0 ht
  obtain ⟨i, j, hij, hj, hn, h1, h2⟩ := stateBit_ok hb
  have il := Finset.mem_Icc.mp hlm
  have is := Finset.mem_Icc.mp hsm
  have ih := Finset.mem_Icc.mp hhm
  let a : ℕ → Fin 3 := fun x ↦ ⟨α x % 3, Nat.mod_lt _ (by omega)⟩
  let b : ℕ → Fin 3 := fun x ↦ ⟨β (x - 1) % 3, Nat.mod_lt _ (by omega)⟩
  have hcol : IsHColouring k μ l s h a b := by
    constructor
    · intro x hx
      rw [Finset.mem_Icc] at hx
      obtain ⟨v, rfl⟩ : ∃ v, x = v + 1 := ⟨x - 1, by omega⟩
      have g1 := hP.col v (by omega)
      have g2 := hP.lt v (by omega)
      have g3 := hP.lt (v + 1) (by omega)
      simp only [a, b, ne_eq, Fin.mk.injEq, Nat.add_sub_cancel]
      rw [Nat.mod_eq_of_lt g2, Nat.mod_eq_of_lt g3, Nat.mod_eq_of_lt g1.1]
      exact ⟨g1.2.1, g1.2.2.1, g1.2.2.2.1⟩
    · intro x hx n1 n2 n3
      have key : ∀ x ∈ Finset.Icc 1 (2 * k + 1), x ≠ l → x ≠ s → x ≠ h → μ x < x →
          b (μ x) = b x := by
        intro x hx n1 n2 n3 hlt
        have g1 := Finset.mem_Icc.mp (hμ.1 x hx).1
        rw [Finset.mem_Icc] at hx
        have g2 : mu.getD (x - 1) (x - 1) = μ x - 1 := by
          rw [hr.getD (by omega), Nat.sub_add_cancel hx.1]
        have g3 := hP.chord (x - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [g2] at g3
        simp only [b, g3]
      have g1 := hμ.1 x hx
      rcases lt_trichotomy (μ x) x with hlt | heq | hgt
      · exact key x hx n1 n2 n3 hlt
      · rw [heq]
      · have := key (μ x) g1.1 (fun e ↦ n2 (by rw [← g1.2, e, hl]))
          (fun e ↦ n1 (by rw [← g1.2, e, hsl]))
          (fun e ↦ n3 (by rw [← g1.2, e, (hμ.2 h hhm).mpr rfl])) (by rw [g1.2]; exact hgt)
        rw [g1.2] at this
        exact this.symm
  have hq : ∀ x, 1 ≤ x → x ≤ 2 * k + 1 → q.getD (x - 1) 9 = (b x : ℕ) := by
    intro x h1 h2
    have g1 := hP.col (x - 1) (by omega)
    rw [Array.getD_eq_getD_getElem?, g1.2.2.2.2]
    simp only [b, Option.getD_some, Nat.mod_eq_of_lt g1.1]
  have hT : ∀ i : Fin 5, ([0, q.getD (l - 1) 9, q.getD (s - 1) 9, q.getD (h - 1) 9, c] :
      List ℕ)[(i : ℕ)]? = some (hTerminals k l s h a b i : ℕ) := by
    rw [hq l il.1 il.2, hq s is.1 is.2, hq h ih.1 ih.2]
    have e0 : (a 0 : ℕ) = 0 := by simp only [a, hP.first]
    have e1 : (a (2 * k + 1) : ℕ) = c := by
      simp only [a, hP.last]
      exact Nat.mod_eq_of_lt (by rw [← hP.last]; exact hP.lt _ le_rfl)
    intro i
    fin_cases i
    · simp [hTerminals, e0]
    · simp [hTerminals]
    · simp [hTerminals]
    · simp [hTerminals]
    · simp [hTerminals, e1]
  generalize ([0, q.getD (l - 1) 9, q.getD (s - 1) 9, q.getD (h - 1) 9, c] : List ℕ) = T at *
  have honce : ∀ i : Fin 5, (T.filter (· == T.getD (i : ℕ) 9)).length = 1 →
      OnceOn Finset.univ (hTerminals k l s h a b) i := by
    intro i hi t _ hti e
    rw [List.getD_eq_getElem?_getD, hT i, Option.getD_some] at hi
    exact hti (Fin.ext (single_of_filter hi t i (by rw [hT t, e]) (hT i)))
  exact ⟨⟨i, by omega⟩, ⟨j, hj⟩, hij, hn, fun e ↦ by
    have := congrArg Fin.val e; simp only at this; omega, a, b, hcol, honce ⟨i, by omega⟩ h1,
    honce ⟨j, hj⟩ h2⟩

end Finite
end FrankNonStrong
end GraphPuzzles
