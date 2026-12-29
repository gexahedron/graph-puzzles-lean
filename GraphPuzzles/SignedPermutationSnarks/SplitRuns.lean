module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 5.5: maximal runs of the four segments

`Seg.runs s X` is the finite set of the maximal runs of `X`; `gain_bound` is the bookkeeping for
sums of gains in which at most one run is special. The four lemmas `segL`, `segR`, `segS1`,
`segS2` are the estimates of the paper for the segments of Lemma 5.5.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Split

variable {ι : Type}

/-- The maximal runs of `X` in the segment `s`. -/
noncomputable def runs (s : Seg ι) (X : Finset ι) : Finset (ℕ × ℕ) :=
  open Classical in
  ((Finset.range (s.l.length + 1)) ×ˢ (Finset.range (s.l.length + 1))).filter
      (fun pq ↦ s.IsMaxRun X pq.1 pq.2)

theorem mem_runs {s : Seg ι} {X : Finset ι} {p q : ℕ} :
    (p, q) ∈ runs s X ↔ s.IsMaxRun X p q := by
  classical
  unfold runs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have h1 := h.1
    have h2 := h.2.1
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem maxGain_eq (s : Seg ι) (X : Finset ι) :
    s.maxGain X = ∑ pq ∈ runs s X, (s.cmax pq.2 - s.cmin pq.1) := rfl

theorem minGain_eq (s : Seg ι) (X : Finset ι) :
    s.minGain X = -∑ pq ∈ runs s X, (s.cmax pq.1 - s.cmin pq.2) := by
  rw [← Finset.sum_neg_distrib]
  unfold Seg.minGain runs
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Two maximal runs that start at the same gap are equal. -/
theorem run_end_unique {s : Seg ι} {X : Finset ι} {p q q' : ℕ} (h : s.IsMaxRun X p q)
    (h' : s.IsMaxRun X p q') : q = q' := by
  obtain ⟨h1, -, h3, -, h5⟩ := h
  obtain ⟨h1', -, h3', -, h5'⟩ := h'
  rcases Nat.lt_trichotomy q q' with hlt | heq | hlt
  · obtain ⟨i, hi, hX⟩ := h3' q (by omega) hlt
    exact absurd hX (h5 i hi)
  · exact heq
  · obtain ⟨i, hi, hX⟩ := h3 q' (by omega) hlt
    exact absurd hX (h5' i hi)

/-- Two maximal runs that end at the same gap are equal. -/
theorem run_start_unique {s : Seg ι} {X : Finset ι} {p p' q : ℕ} (h : s.IsMaxRun X p q)
    (h' : s.IsMaxRun X p' q) : p = p' := by
  obtain ⟨h1, -, h3, h4, -⟩ := h
  obtain ⟨h1', -, h3', h4', -⟩ := h'
  rcases Nat.lt_trichotomy p p' with hlt | heq | hlt
  · obtain ⟨i, hi, hX⟩ := h3 (p' - 1) (by omega) (by omega)
    exact absurd hX (h4' i (by omega) hi)
  · exact heq
  · obtain ⟨i, hi, hX⟩ := h3' (p - 1) (by omega) (by omega)
    exact absurd hX (h4 i (by omega) hi)

/-- Every label of `X` in the segment lies in a maximal run. -/
theorem exists_run {s : Seg ι} {X : Finset ι} {j : ℕ} {i : ι} (hi : s.l[j]? = some i)
    (hX : i ∈ X) : ∃ p q, p ≤ j ∧ j < q ∧ s.IsMaxRun X p q := by
  classical
  have hjl : j < s.l.length := (List.getElem?_eq_some_iff.mp hi).1
  have hP : ∃ p, p ≤ j ∧ ∀ k, p ≤ k → k ≤ j → ∃ i, s.l[k]? = some i ∧ i ∈ X :=
    ⟨j, le_rfl, fun k h1 h2 ↦ by obtain rfl : k = j := by omega
                                 exact ⟨i, hi, hX⟩⟩
  have hQ : ∃ q, j < q ∧ ∀ i, s.l[q]? = some i → i ∉ X :=
    ⟨s.l.length, hjl, fun i h ↦ by simp at h⟩
  have p1 := Nat.find_spec hP
  have q1 := Nat.find_spec hQ
  have p2 := fun k ↦ Nat.find_min hP (m := k)
  have q2 := fun k ↦ Nat.find_min hQ (m := k)
  have q3 : Nat.find hQ ≤ s.l.length := Nat.find_le ⟨hjl, fun i h ↦ by simp at h⟩
  generalize Nat.find hP = p at *
  generalize Nat.find hQ = q at *
  refine ⟨p, q, p1.1, q1.1, by omega, q3, ?_, ?_, q1.2⟩
  · intro k hk1 hk2
    by_cases hkj : k ≤ j
    · exact p1.2 k hk1 hkj
    · by_contra hcon
      exact q2 k hk2 ⟨by omega, fun i h hiX ↦ hcon ⟨i, h, hiX⟩⟩
  · intro i' hp0 hi' hiX
    refine p2 (p - 1) (by omega) ⟨by omega, fun k hk1 hk2 ↦ ?_⟩
    by_cases hkp : k = p - 1
    · exact ⟨i', by rw [hkp]; exact hi', hiX⟩
    · exact p1.2 k (by omega) hk2

theorem notMem_of_runs_empty {s : Seg ι} {X : Finset ι} (h : runs s X = ∅) {j : ℕ} {i : ι}
    (hi : s.l[j]? = some i) : i ∉ X := by
  intro hX
  obtain ⟨p, q, -, -, hr⟩ := exists_run hi hX
  have := mem_runs.mpr hr
  simp [h] at this

theorem mem_iff_of_runs_singleton {s : Seg ι} {X : Finset ι} {p q : ℕ} (h : runs s X = {(p, q)})
    {j : ℕ} {i : ι} (hi : s.l[j]? = some i) : i ∈ X ↔ p ≤ j ∧ j < q := by
  constructor
  · intro hX
    obtain ⟨p', q', h1, h2, hr⟩ := exists_run hi hX
    have := mem_runs.mpr hr
    simp only [h, Finset.mem_singleton, Prod.mk.injEq] at this
    omega
  · rintro ⟨h1, h2⟩
    have hr : s.IsMaxRun X p q := mem_runs.mp (by simp [h])
    obtain ⟨i', hi', hX⟩ := hr.2.2.1 j h1 h2
    rw [hi] at hi'
    cases hi'
    exact hX

/-- If at most one element is special, the special weights are at least `c ≤ 0` and the other
weights are at least `1`, then the sum is at least `c`; in the case of equality there is only
the special element, or nothing at all. -/
theorem gain_bound {γ : Type} [DecidableEq γ] (F : Finset γ) (w : γ → ℤ) (S : γ → Prop) (c : ℤ)
    (hc : c ≤ 0) (huniq : ∀ x ∈ F, ∀ y ∈ F, S x → S y → x = y) (hS : ∀ x ∈ F, S x → c ≤ w x)
    (hn : ∀ x ∈ F, ¬ S x → 1 ≤ w x) :
    c ≤ ∑ x ∈ F, w x ∧
      (∑ x ∈ F, w x = c → (F = ∅ ∧ c = 0) ∨ ∃ x, F = {x} ∧ S x ∧ w x = c) := by
  have key : ∀ G : Finset γ, (∀ x ∈ G, 1 ≤ w x) → (G.card : ℤ) ≤ ∑ x ∈ G, w x := by
    intro G hG
    have := Finset.card_nsmul_le_sum G w 1 hG
    simpa using this
  by_cases h : ∃ x ∈ F, S x
  · obtain ⟨x, hx, hSx⟩ := h
    have h1 := key (F.erase x) (fun y hy ↦ hn y (Finset.mem_of_mem_erase hy)
      fun hSy ↦ Finset.ne_of_mem_erase hy (huniq y (Finset.mem_of_mem_erase hy) x hx hSy hSx))
    have h2 := Finset.add_sum_erase F w hx
    have h3 := hS x hx hSx
    refine ⟨by omega, fun h4 ↦ Or.inr ⟨x, ?_, hSx, by omega⟩⟩
    have h5 : F.erase x = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [← Finset.insert_erase hx, h5]
    simp
  · have h1 := key F (fun y hy ↦ hn y hy fun hSy ↦ h ⟨y, hy, hSy⟩)
    refine ⟨by omega, fun h4 ↦ Or.inl ⟨Finset.card_eq_zero.mp (by omega), by omega⟩⟩

/-- The segment `(1; L; 1 + a)`: the labels of `X` contribute at least `a - 1` to `M(X)`, and in
the case of equality they are the labels after the gap `j` for some odd `j ≤ |L|`. -/
theorem segL (L : List ι) (a : ℕ) (ha : a = L.length % 2) (X : Finset ι) :
    (a : ℤ) - 1 ≤ (Seg.mk 1 L (1 + a)).maxGain X ∧
      ((Seg.mk 1 L (1 + a)).maxGain X = (a : ℤ) - 1 →
        ∃ j, j ≤ L.length ∧ Odd j ∧ ∀ (k : ℕ) (i : ι), L[k]? = some i → (i ∈ X ↔ j ≤ k)) := by
  rw [maxGain_eq]
  set s : Seg ι := Seg.mk 1 L (1 + a) with hs
  have hr : ∀ x ∈ runs s X, x.1 < x.2 ∧ x.2 ≤ L.length := fun x hx ↦
    ⟨(mem_runs.mp hx).1, (mem_runs.mp hx).2.1⟩
  have := gain_bound (runs s X) (fun pq ↦ s.cmax pq.2 - s.cmin pq.1) (fun pq ↦ pq.2 = L.length)
    ((a : ℤ) - 1) (by omega) ?_ ?_ ?_
  · refine ⟨this.1, fun h ↦ ?_⟩
    rcases this.2 h with ⟨h0, h1⟩ | ⟨⟨p, q⟩, h0, h1, h2⟩
    · refine ⟨L.length, le_rfl, Nat.odd_iff.mpr (by omega), fun k i hi ↦ ?_⟩
      have hk : k < L.length := (List.getElem?_eq_some_iff.mp hi).1
      have := notMem_of_runs_empty h0 (j := k) (i := i) hi
      exact ⟨fun h ↦ absurd h this, fun h ↦ by omega⟩
    · have hpq := hr (p, q) (by simp [h0])
      dsimp only at h1 h2 hpq
      refine ⟨p, by omega, ?_, fun k i hi ↦ ?_⟩
      · rw [Nat.odd_iff]
        simp only [Seg.cmax, Seg.cmin, hs] at h2
        split_ifs at h2 <;> omega
      · have hk : k < L.length := (List.getElem?_eq_some_iff.mp hi).1
        rw [mem_iff_of_runs_singleton h0 (j := k) (i := i) hi]
        omega
  · rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy h1 h2
    dsimp only at h1 h2
    subst h1 h2
    rw [run_start_unique (mem_runs.mp hx) (mem_runs.mp hy)]
  · intro x hx h1
    have := hr x hx
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega
  · intro x hx h1
    have := hr x hx
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega

/-- The segment `(3 + a; R; 3)`: the labels of `X` contribute at least `-a` to `M(X)`, and in the
case of equality they stand at the first places. -/
theorem segR (R : List ι) (a : ℕ) (ha : a ≤ 1) (X : Finset ι) :
    -(a : ℤ) ≤ (Seg.mk (3 + a) R 3).maxGain X ∧
      ((Seg.mk (3 + a) R 3).maxGain X = -(a : ℤ) →
        ∃ q, q ≤ R.length ∧ ∀ (k : ℕ) (i : ι), R[k]? = some i → (i ∈ X ↔ k < q)) := by
  rw [maxGain_eq]
  set s : Seg ι := Seg.mk (3 + a) R 3 with hs
  have hr : ∀ x ∈ runs s X, x.1 < x.2 ∧ x.2 ≤ R.length := fun x hx ↦
    ⟨(mem_runs.mp hx).1, (mem_runs.mp hx).2.1⟩
  have := gain_bound (runs s X) (fun pq ↦ s.cmax pq.2 - s.cmin pq.1) (fun pq ↦ pq.1 = 0)
    (-(a : ℤ)) (by omega) ?_ ?_ ?_
  · refine ⟨this.1, fun h ↦ ?_⟩
    rcases this.2 h with ⟨h0, -⟩ | ⟨⟨p, q⟩, h0, h1, -⟩
    · refine ⟨0, by omega, fun k i hi ↦ ?_⟩
      have := notMem_of_runs_empty h0 (j := k) (i := i) hi
      exact ⟨fun h ↦ absurd h this, fun h ↦ by omega⟩
    · have hpq := hr (p, q) (by simp [h0])
      dsimp only at h1 hpq
      refine ⟨q, by omega, fun k i hi ↦ ?_⟩
      rw [mem_iff_of_runs_singleton h0 (j := k) (i := i) hi]
      omega
  · rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy h1 h2
    dsimp only at h1 h2
    subst h1 h2
    rw [run_end_unique (mem_runs.mp hx) (mem_runs.mp hy)]
  · intro x hx h1
    have := hr x hx
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega
  · intro x hx h1
    have := hr x hx
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega

/-- The segment `S₁ = (1; B; 2)` with `|B|` odd: the minimal gains of `Y` sum to at most `1`, and
in the case of equality `Y` consists there of the first `q` labels for an odd `q`. -/
theorem segS1 (B : List ι) (hB : B.length % 2 = 1) (Y : Finset ι) :
    (Seg.mk 1 B 2).minGain Y ≤ 1 ∧
      ((Seg.mk 1 B 2).minGain Y = 1 →
        ∃ q, q ≤ B.length ∧ Odd q ∧ ∀ (k : ℕ) (i : ι), B[k]? = some i → (i ∈ Y ↔ k < q)) := by
  rw [minGain_eq]
  set s : Seg ι := Seg.mk 1 B 2 with hs
  have hr : ∀ x ∈ runs s Y, x.1 < x.2 ∧ x.2 ≤ B.length := fun x hx ↦
    ⟨(mem_runs.mp hx).1, (mem_runs.mp hx).2.1⟩
  have := gain_bound (runs s Y) (fun pq ↦ s.cmax pq.1 - s.cmin pq.2) (fun pq ↦ pq.1 = 0)
    (-1) (by omega) ?_ ?_ ?_
  · refine ⟨by linarith [this.1], fun h ↦ ?_⟩
    rcases this.2 (by linarith) with ⟨-, h1⟩ | ⟨⟨p, q⟩, h0, h1, h2⟩
    · omega
    · have hpq := hr (p, q) (by simp [h0])
      dsimp only at h1 h2 hpq
      refine ⟨q, by omega, ?_, fun k i hi ↦ ?_⟩
      · rw [Nat.odd_iff]
        simp only [Seg.cmax, Seg.cmin, hs] at h2
        split_ifs at h2 <;> omega
      · rw [mem_iff_of_runs_singleton h0 (j := k) (i := i) hi]
        omega
  · rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy h1 h2
    dsimp only at h1 h2
    subst h1 h2
    rw [run_end_unique (mem_runs.mp hx) (mem_runs.mp hy)]
  · intro x hx h1
    have := hr x hx
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega
  · intro x hx h1
    have := hr x hx
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega

/-- The segment `S₂ = (3; B; 2)`: the minimal gains of `Y` sum to at most `0`, and in the case of
equality `Y` contains no label of it. -/
theorem segS2 (B : List ι) (Y : Finset ι) :
    (Seg.mk 3 B 2).minGain Y ≤ 0 ∧
      ((Seg.mk 3 B 2).minGain Y = 0 → ∀ (k : ℕ) (i : ι), B[k]? = some i → i ∉ Y) := by
  rw [minGain_eq]
  set s : Seg ι := Seg.mk 3 B 2 with hs
  have hr : ∀ x ∈ runs s Y, x.1 < x.2 ∧ x.2 ≤ B.length := fun x hx ↦
    ⟨(mem_runs.mp hx).1, (mem_runs.mp hx).2.1⟩
  have := gain_bound (runs s Y) (fun pq ↦ s.cmax pq.1 - s.cmin pq.2) (fun _ ↦ False)
    0 le_rfl (fun _ _ _ _ h _ ↦ h.elim) (fun _ _ h ↦ h.elim) ?_
  · refine ⟨by linarith [this.1], fun h ↦ ?_⟩
    rcases this.2 (by linarith) with ⟨h0, -⟩ | ⟨-, -, h1, -⟩
    · exact fun k i hi ↦ notMem_of_runs_empty h0 (j := k) (i := i) hi
    · exact h1.elim
  · intro x hx _
    have := hr x hx
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega

end Split
end SignedPermutationSnarks
end GraphPuzzles
