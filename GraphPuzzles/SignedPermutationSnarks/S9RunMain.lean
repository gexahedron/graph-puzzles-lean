module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# Lemma 9.12: the runs of the large component

`s9RunsStatement`: the four possible shapes of the component `K` of Lemma 9.11.

A path is described by the predicate `P j` (the vertex at the position `j` lies in `K`).
`rc P n` counts the runs and `pc P n` the elements of `P` below `n`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Run

/-! ## Runs of a predicate on an initial segment -/

open Classical in
/-- The number of positions below `n` at which a run of `P` begins. -/
noncomputable def rc (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rc P n + if P n ∧ (n = 0 ∨ ¬ P (n - 1)) then 1 else 0

open Classical in
/-- The number of elements of `P` below `n`. -/
noncomputable def pc (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pc P n + if P n then 1 else 0

theorem rc_zero {P : ℕ → Prop} : ∀ n, rc P n = 0 → ∀ j < n, ¬ P j
  | 0, _, j, hj => by omega
  | n + 1, h, j, hj => by
    simp only [rc] at h
    have ih := rc_zero (P := P) n (by omega)
    by_cases hjn : j < n
    · exact ih j hjn
    · obtain rfl : j = n := by omega
      intro hP
      have : P j ∧ (j = 0 ∨ ¬ P (j - 1)) := by
        refine ⟨hP, ?_⟩
        by_cases h0 : j = 0
        · exact Or.inl h0
        · exact Or.inr (ih _ (by omega))
      simp [this] at h

theorem rc_one {P : ℕ → Prop} : ∀ n, rc P n = 1 →
    ∃ p l, 1 ≤ l ∧ p + l ≤ n ∧ pc P n = l ∧ ∀ j < n, (P j ↔ p ≤ j ∧ j < p + l)
  | 0, h => by simp [rc] at h
  | n + 1, h => by
    simp only [rc] at h
    split_ifs at h with hc
    · have ih := rc_zero (P := P) n (by omega)
      have hp : ∀ m ≤ n, pc P m = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m im => intro hm; simp [pc, im (by omega), ih m (by omega)]
      refine ⟨n, 1, le_rfl, le_rfl, by simp [pc, hp n le_rfl, hc.1], fun j hj ↦ ?_⟩
      by_cases hjn : j < n
      · exact ⟨fun h' ↦ absurd h' (ih j hjn), fun h' ↦ by omega⟩
      · obtain rfl : j = n := by omega
        exact ⟨fun _ ↦ by omega, fun _ ↦ hc.1⟩
    · obtain ⟨p, l, hl, hpl, hpc, hP⟩ := rc_one (P := P) n (by omega)
      by_cases hn : P n
      · have h1 : n ≠ 0 ∧ P (n - 1) := by
          constructor
          · exact fun h0 ↦ hc ⟨hn, Or.inl h0⟩
          · by_contra h0
            exact hc ⟨hn, Or.inr h0⟩
        have h2 := (hP (n - 1) (by omega)).1 h1.2
        refine ⟨p, l + 1, by omega, by omega, by simp [pc, hpc, hn], fun j hj ↦ ?_⟩
        by_cases hjn : j < n
        · rw [hP j hjn]; omega
        · obtain rfl : j = n := by omega
          exact ⟨fun _ ↦ by omega, fun _ ↦ hn⟩
      · refine ⟨p, l, hl, by omega, by simp [pc, hpc, hn], fun j hj ↦ ?_⟩
        by_cases hjn : j < n
        · exact hP j hjn
        · obtain rfl : j = n := by omega
          exact ⟨fun h' ↦ absurd h' hn, fun h' ↦ by omega⟩

theorem rc_two {P : ℕ → Prop} : ∀ n, rc P n = 2 →
    ∃ p l p' l', 1 ≤ l ∧ p + l < p' ∧ 1 ≤ l' ∧ p' + l' ≤ n ∧ pc P n = l + l' ∧
      ∀ j < n, (P j ↔ (p ≤ j ∧ j < p + l) ∨ (p' ≤ j ∧ j < p' + l'))
  | 0, h => by simp [rc] at h
  | n + 1, h => by
    simp only [rc] at h
    split_ifs at h with hc
    · obtain ⟨p, l, hl, hpl, hpc, hP⟩ := rc_one (P := P) n (by omega)
      have hlt : p + l < n := by
        rcases hc.2 with h0 | h0
        · omega
        · by_contra h1
          exact h0 ((hP (n - 1) (by omega)).2 (by omega))
      refine ⟨p, l, n, 1, hl, hlt, le_rfl, le_rfl, by simp [pc, hpc, hc.1], fun j hj ↦ ?_⟩
      by_cases hjn : j < n
      · rw [hP j hjn]; omega
      · obtain rfl : j = n := by omega
        exact ⟨fun _ ↦ by omega, fun _ ↦ hc.1⟩
    · obtain ⟨p, l, p', l', hl, hpl, hl', hpl', hpc, hP⟩ := rc_two (P := P) n (by omega)
      by_cases hn : P n
      · have h1 : n ≠ 0 ∧ P (n - 1) := by
          constructor
          · exact fun h0 ↦ hc ⟨hn, Or.inl h0⟩
          · by_contra h0
            exact hc ⟨hn, Or.inr h0⟩
        have h2 := (hP (n - 1) (by omega)).1 h1.2
        refine ⟨p, l, p', l' + 1, hl, hpl, by omega, by omega,
          by simp [pc, hpc, hn, add_assoc], fun j hj ↦ ?_⟩
        by_cases hjn : j < n
        · rw [hP j hjn]; omega
        · obtain rfl : j = n := by omega
          exact ⟨fun _ ↦ by omega, fun _ ↦ hn⟩
      · refine ⟨p, l, p', l', hl, hpl, hl', by omega, by simp [pc, hpc, hn], fun j hj ↦ ?_⟩
        by_cases hjn : j < n
        · exact hP j hjn
        · obtain rfl : j = n := by omega
          exact ⟨fun h' ↦ absurd h' hn, fun h' ↦ by omega⟩

/-- The parity count behind (71): `s` alternates except inside the runs of `P`. -/
theorem parity {P : ℕ → Prop} {s : ℕ → Bool} (hd : ∀ j, P j → s j = false) (n : ℕ)
    (hs : ∀ j, j + 1 < n → (P j ∧ P (j + 1)) ∨ s (j + 1) = !s j) :
    ∀ m < n, Even (pc P (m + 1) + rc P (m + 1) + m + (s 0).toNat + (s m).toNat)
  | 0, _ => by
    by_cases h : P 0
    · simp [pc, rc, h, hd 0 h]
    · simp only [pc, rc, h, false_and, ↓reduceIte]
      cases s 0 <;> decide
  | m + 1, hm => by
    have ih := parity hd n hs m (by omega)
    rcases hs m hm with ⟨h1, h2⟩ | h
    · have e1 : pc P (m + 1 + 1) = pc P (m + 1) + 1 := by rw [pc]; simp [h2]
      have e2 : rc P (m + 1 + 1) = rc P (m + 1) := by rw [rc]; simp [h1]
      rw [e1, e2, hd _ h2]
      rw [hd _ h1] at ih
      rw [Nat.even_iff] at ih ⊢
      omega
    · have hb : (s (m + 1)).toNat + (s m).toNat = 1 := by rw [h]; cases s m <;> rfl
      by_cases h2 : P (m + 1)
      · have h1 : ¬ P m := fun h1 ↦ by simp [hd _ h1, hd _ h2] at h
        have e1 : pc P (m + 1 + 1) = pc P (m + 1) + 1 := by rw [pc]; simp [h2]
        have e2 : rc P (m + 1 + 1) = rc P (m + 1) + 1 := by rw [rc]; simp [h1, h2]
        rw [e1, e2]
        rw [Nat.even_iff] at ih ⊢
        omega
      · have e1 : pc P (m + 1 + 1) = pc P (m + 1) := by rw [pc]; simp [h2]
        have e2 : rc P (m + 1 + 1) = rc P (m + 1) := by rw [rc]; simp [h2]
        rw [e1, e2]
        rw [Nat.even_iff] at ih ⊢
        omega

/-! ## Runs on a path of a test graph -/

variable {ι : Type} [DecidableEq ι]

/-- The vertex at the position `j` lies in `K`. -/
def At (mk : ι → TV ι) (l : List ι) (K : Finset (TV ι)) (j : ℕ) : Prop :=
  ∃ i ∈ l[j]?, mk i ∈ K

omit [DecidableEq ι] in
theorem at_iff {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {j : ℕ} {i : ι}
    (h : l[j]? = some i) : At mk l K j ↔ mk i ∈ K := by
  simp [At, h]

omit [DecidableEq ι] in
theorem not_at_iff {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)} {j : ℕ}
    (h : j < l.length) : ¬ At mk l K j ↔ ∃ i ∈ l[j]?, mk i ∉ K := by
  simp [At, List.getElem?_eq_getElem h]

theorem numRuns_eq (mk : ι → TV ι) (l : List ι) (K : Finset (TV ι)) :
    TestGraph.numRuns mk l K = rc (At mk l K) l.length := by
  have key : ∀ m ≤ l.length, ((Finset.range m).filter fun j ↦
      (∃ i ∈ l[j]?, mk i ∈ K) ∧ (j = 0 ∨ ∃ i ∈ l[j - 1]?, mk i ∉ K)).card =
        rc (At mk l K) m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m im =>
      intro hm
      rw [Finset.card_filter, Finset.sum_range_succ, ← Finset.card_filter, im (by omega), rc]
      congr 1
      have h : ((∃ i ∈ l[m]?, mk i ∈ K) ∧ (m = 0 ∨ ∃ i ∈ l[m - 1]?, mk i ∉ K)) ↔
          (At mk l K m ∧ (m = 0 ∨ ¬ At mk l K (m - 1))) :=
        and_congr_right fun _ ↦ or_congr_right (not_at_iff (by omega)).symm
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (h.1 h1) h2
      · exact absurd (h.2 h2) h1
      · rfl
  exact key _ le_rfl

theorem noRun {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)}
    (h : TestGraph.numRuns mk l K = 0) : TestGraph.NoRun mk l K := by
  intro i hi
  rw [numRuns_eq] at h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hi
  have := rc_zero _ h j hj
  rwa [at_iff (List.getElem?_eq_getElem hj)] at this

theorem oneRun {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)}
    (h : TestGraph.numRuns mk l K = 1) :
    ∃ p m, TestGraph.OneRun mk l K p m ∧ pc (At mk l K) l.length = m := by
  rw [numRuns_eq] at h
  obtain ⟨p, m, h1, h2, h3, h4⟩ := rc_one _ h
  refine ⟨p, m, ⟨h1, h2, fun j i hi ↦ ?_⟩, h3⟩
  rw [← at_iff hi]
  exact h4 j (List.getElem?_eq_some_iff.1 hi).1

theorem twoRuns {mk : ι → TV ι} {l : List ι} {K : Finset (TV ι)}
    (h : TestGraph.numRuns mk l K = 2) :
    ∃ p m p' m', TestGraph.TwoRuns mk l K p m p' m' ∧
      pc (At mk l K) l.length = m + m' := by
  rw [numRuns_eq] at h
  obtain ⟨p, m, p', m', h1, h2, h3, h4, h5, h6⟩ := rc_two _ h
  refine ⟨p, m, p', m', ⟨h1, h2, h3, h4, fun j i hi ↦ ?_⟩, h5⟩
  rw [← at_iff hi]
  exact h6 j (List.getElem?_eq_some_iff.1 hi).1

/-- (71): the parity of the number of even runs, as the parity of `|K ∩ path|` plus the number
of runs. -/
theorem alt_parity {mk : ι → TV ι} {l : List ι} {S K : Finset (TV ι)} {g g' : Bool}
    (hne : l ≠ []) (hKS : ∀ x ∈ K, x ∉ S) (h : TestGraph.AltPath mk l S K g g') :
    (pc (At mk l K) l.length + TestGraph.numRuns mk l K + l.length + g.toNat + g'.toNat) % 2
      = 1 := by
  classical
  have hpos : 0 < l.length := List.length_pos_iff.2 hne
  obtain ⟨h1, h2, h3⟩ := h
  have hsv : ∀ j i, l[j]? = some i → (decide (At mk l S j) = decide (mk i ∈ S)) :=
    fun j i hi ↦ by simp only [at_iff hi]
  have hp := parity (P := At mk l K) (s := fun j ↦ decide (At mk l S j)) (by
      rintro j ⟨i, hi, hK⟩
      rw [hsv j i hi]
      simpa using hKS _ hK) l.length (by
      intro j hj
      have e1 := List.getElem?_eq_getElem (l := l) (i := j) (by omega)
      have e2 := List.getElem?_eq_getElem hj
      rcases h1 j _ _ e1 e2 with h | h
      · exact Or.inl ⟨(at_iff e1).2 h.1, (at_iff e2).2 h.2⟩
      · right
        simp only [hsv _ _ e1, hsv _ _ e2]
        by_cases h' : mk l[j + 1] ∈ S <;> simp [h', h]) (l.length - 1) (by omega)
  have e0 := List.getElem?_eq_getElem hpos
  have e1 := List.getElem?_eq_getElem (l := l) (i := l.length - 1) (by omega)
  have g0 : decide (At mk l S 0) = g := by
    rw [hsv _ _ e0, Bool.eq_iff_iff, decide_eq_true_iff]
    exact h2 _ (by rw [List.head?_eq_getElem?, e0])
  have g1 : decide (At mk l S (l.length - 1)) = g' := by
    rw [hsv _ _ e1, Bool.eq_iff_iff, decide_eq_true_iff]
    exact h3 _ (by rw [List.getLast?_eq_getElem?, e1])
  simp only [g0, g1] at hp
  rw [show l.length - 1 + 1 = l.length by omega, ← numRuns_eq, Nat.even_iff] at hp
  omega

/-! ## The spoke paths -/

/-- The number of edges of the spoke path of `i` in the boundary of `K`. -/
def cutAt (Θ : TestGraph ι) (K : Finset (TV ι)) (i : ι) : ℕ :=
  if Θ.t i then (if (TV.u i ∈ K ↔ TV.w i ∈ K) then 0 else 1) +
      (if (TV.w i ∈ K ↔ TV.v i ∈ K) then 0 else 1)
  else if (TV.u i ∈ K ↔ TV.v i ∈ K) then 0 else 1

theorem cutAt_zero {Θ : TestGraph ι} {K : Finset (TV ι)} {i : ι} (h : cutAt Θ K i = 0) :
    (TV.u i ∈ K ↔ TV.v i ∈ K) ∧ (Θ.t i = true → (TV.w i ∈ K ↔ TV.u i ∈ K)) := by
  unfold cutAt at h
  by_cases h1 : TV.u i ∈ K <;> by_cases h2 : TV.v i ∈ K <;> by_cases h3 : TV.w i ∈ K <;>
    cases ht : Θ.t i <;> simp_all

theorem cutAt_one {Θ : TestGraph ι} {K : Finset (TV ι)} {i : ι} (h : cutAt Θ K i = 1) :
    TV.u i ∈ K ↔ TV.v i ∉ K := by
  unfold cutAt at h
  by_cases h1 : TV.u i ∈ K <;> by_cases h2 : TV.v i ∈ K <;> by_cases h3 : TV.w i ∈ K <;>
    cases ht : Θ.t i <;> simp_all

theorem fullSpokes {Θ : TestGraph ι} {K : Finset (TV ι)} (h : Θ.spokeCut K = 0) :
    Θ.FullSpokes K := fun i hi ↦
  cutAt_zero (Finset.sum_eq_zero_iff.1 h i (List.mem_toFinset.2 hi))

theorem one_spoke {Θ : TestGraph ι} {K : Finset (TV ι)} (h : Θ.spokeCut K = 1) :
    ∃ h ∈ Θ.A, cutAt Θ K h = 1 ∧ ∀ i ∈ Θ.A, i ≠ h → cutAt Θ K i = 0 := by
  have hs : ∑ i ∈ Θ.A.toFinset, cutAt Θ K i = 1 := h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hs]; decide)
  rw [← Finset.add_sum_erase _ _ hx] at hs
  refine ⟨x, List.mem_toFinset.1 hx, by omega, fun i hi hix ↦ ?_⟩
  exact Finset.sum_eq_zero_iff.1 (show ∑ i ∈ Θ.A.toFinset.erase x, cutAt Θ K i = 0 by omega) i
    (Finset.mem_erase.2 ⟨hix, List.mem_toFinset.2 hi⟩)

/-! ## The runs on the `A`-path -/

theorem numRunsA_of_notMem {Θ : TestGraph ι} {K : Finset (TV ι)} (hz : TV.z ∉ K) :
    Θ.numRunsA K = TestGraph.numRuns .u Θ.A K := by
  unfold TestGraph.numRunsA TestGraph.numRuns
  simp only [hz, false_and, ↓reduceIte, add_zero, not_false_eq_true, and_true]
  congr 1
  refine Finset.filter_congr fun j _ ↦ and_congr_right fun _ ↦ ?_
  by_cases h : j = 0 <;> simp [h]

/-- If `z` and both ends of the `A`-path lie in `K`, the run through `z` is counted once by
`numRunsA` and twice by `numRuns`, up to the case of a single run. -/
theorem numRunsA_of_mem {Θ : TestGraph ι} {K : Finset (TV ι)} (hz : TV.z ∈ K)
    (hne : Θ.A ≠ []) (h0 : ∀ i, Θ.A.head? = some i → TV.u i ∈ K)
    (h1 : ∀ i, Θ.A.getLast? = some i → TV.u i ∈ K) :
    TestGraph.numRuns .u Θ.A K = Θ.numRunsA K + 1 := by
  have hpos : 0 < Θ.A.length := List.length_pos_iff.2 hne
  have e0 := List.getElem?_eq_getElem hpos
  have hl : ¬ (TV.z ∈ K ∧ ∃ i ∈ Θ.A.getLast?, TV.u i ∉ K) := by
    rintro ⟨_, i, hi, hK⟩
    exact hK (h1 i hi)
  unfold TestGraph.numRunsA TestGraph.numRuns
  simp only [hl, ↓reduceIte, add_zero]
  rw [← Finset.card_insert_of_notMem (a := 0) (by simp [hz])]
  congr 1
  ext j
  have h00 : TV.u Θ.A[0] ∈ K := h0 _ (by rw [List.head?_eq_getElem?, e0])
  by_cases hj : j = 0
  · subst hj
    simp [hpos, h00]
  · simp [hj]

/-- The two neighbours of `z` lie in `K`. -/
theorem ends_mem {Θ : TestGraph ι} {K : Finset (TV ι)} (h : 2 ≤ Θ.degIn K .z) :
    (∀ i, Θ.A.head? = some i → TV.u i ∈ K) ∧ ∀ i, Θ.A.getLast? = some i → TV.u i ∈ K := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < _ from h)
  have key : ∀ x ∈ K.filter (fun y ↦ Θ.Adj .z y), x ∈ K ∧
      ∃ i, x = .u i ∧ (Θ.A.head? = some i ∨ Θ.A.getLast? = some i) := by
    intro x hx
    obtain ⟨hK, ha⟩ := Finset.mem_filter.1 hx
    refine ⟨hK, ?_⟩
    cases x with
    | u i =>
      refine ⟨i, rfl, ?_⟩
      by_contra hn
      simp [TestGraph.Adj, TestGraph.arcW, hn] at ha
    | v i => simp [TestGraph.Adj, TestGraph.arcW] at ha
    | w i => simp [TestGraph.Adj, TestGraph.arcW] at ha
    | z => simp [TestGraph.Adj, TestGraph.arcW] at ha
  obtain ⟨hxK, i, rfl, hi⟩ := key x (by convert hx)
  obtain ⟨hyK, i', rfl, hi'⟩ := key y (by convert hy)
  have hne : i ≠ i' := fun h ↦ hxy (by rw [h])
  constructor <;> intro k hk <;> rcases hi with hi | hi <;> rcases hi' with hi' | hi' <;>
    simp_all

/-! ## The statements -/

/-- **Lemma 9.12.** -/
theorem s9RunsStatement (hCost : S9CostStatement) : S9RunsStatement := by
  intro ι _ Θ S K hG hB
  have hKv : K ⊆ Θ.verts := fun x hx ↦ (Finset.mem_sdiff.1 (hB.comp.2.1 hx)).1
  have hKS : ∀ x ∈ K, x ∉ S := fun x hx ↦ (Finset.mem_sdiff.1 (hB.comp.2.1 hx)).2
  have hcost := hCost ι Θ hG.toValid K hKv
  have hAne : Θ.A ≠ [] := by
    intro h
    have := hG.two
    simp [h] at this
  -- the parities on the `B`-paths
  have hE := alt_parity hG.E_ne hKS hB.altE
  have hEl := Nat.even_iff.1 hG.evenE
  have hF : (pc (At .v Θ.F K) Θ.F.length + TestGraph.numRuns .v Θ.F K) % 2 = 0 := by
    cases hz : Θ.hasZ
    · rw [hG.F_nil hz]
      rfl
    · have h1 := alt_parity (hG.F_ne hz).1 hKS hB.altF
      have h2 := Nat.odd_iff.1 (hG.oddF hz)
      omega
  have hEpos : TestGraph.numRuns .v Θ.E K ≠ 0 := by
    intro h0
    have hn := h0
    rw [numRuns_eq] at hn
    have hz := rc_zero _ hn
    have hp : ∀ m ≤ Θ.E.length, pc (At .v Θ.E K) m = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m im => intro hm; simp [pc, im (by omega), hz m (by omega)]
    have := hp _ le_rfl
    omega
  constructor
  · intro hz
    have hc := hB.cost_z hz
    obtain ⟨h0, h1⟩ := ends_mem (hB.deg _ hz)
    have hA := numRunsA_of_mem hz hAne h0 h1
    have hpos : 0 < Θ.A.length := List.length_pos_iff.2 hAne
    have e0 := List.getElem?_eq_getElem hpos
    have e1 := List.getElem?_eq_getElem (l := Θ.A) (i := Θ.A.length - 1) (by omega)
    have m0 := h0 _ (by rw [List.head?_eq_getElem?, e0])
    have m1 := h1 _ (by rw [List.getLast?_eq_getElem?, e1])
    have hA1 : TestGraph.numRuns .u Θ.A K ≠ 1 := by
      intro h
      obtain ⟨p, m, ⟨_, _, hr⟩, _⟩ := oneRun h
      have r0 := (hr _ _ e0).1 m0
      have r1 := (hr _ _ e1).1 m1
      refine hB.notZ ⟨hz, fun i hi ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hi
      exact (hr j _ (List.getElem?_eq_getElem hj)).2 (by omega)
    obtain ⟨p, m, p', m', ⟨a1, a2, a3, a4, hr⟩, _⟩ :=
      twoRuns (show TestGraph.numRuns .u Θ.A K = 2 by omega)
    obtain ⟨k, l, hr', hl⟩ := oneRun (show TestGraph.numRuns .v Θ.E K = 1 by omega)
    have r0 := (hr _ _ e0).1 m0
    have r1 := (hr _ _ e1).1 m1
    refine ⟨m, p', k, l, a1, by omega, by omega, fun j i hi ↦ ?_, hr',
      Nat.even_iff.2 (by omega), noRun (by omega), fullSpokes (by omega)⟩
    have hj := (List.getElem?_eq_some_iff.1 hi).1
    rw [hr j i hi]
    omega
  · intro hz
    have hc := hB.cost_noz hz
    rw [numRunsA_of_notMem hz] at hcost
    have hA := alt_parity hAne hKS (hB.altA hz)
    have hAl := Nat.odd_iff.1 hG.oddA
    have hApos : TestGraph.numRuns .u Θ.A K ≠ 0 := by
      intro h
      obtain ⟨i, hi⟩ := hB.hasU
      have hv := hKv hi
      have hiA : i ∈ Θ.A := by
        unfold TestGraph.verts at hv
        split_ifs at hv <;> simpa using hv
      exact noRun h i hiA hi
    by_cases hA2 : TestGraph.numRuns .u Θ.A K = 2
    · right; right
      obtain ⟨p, l, p', l', hr, hl⟩ := twoRuns hA2
      obtain ⟨k, m, hr', hm⟩ := oneRun (show TestGraph.numRuns .v Θ.E K = 1 by omega)
      exact ⟨p, l, p', l', k, m, hr, by rw [Nat.even_iff, Nat.even_iff]; omega, hr',
        Nat.even_iff.2 (by omega), noRun (by omega), fullSpokes (by omega)⟩
    obtain ⟨p, l, hr, hl⟩ := oneRun (show TestGraph.numRuns .u Θ.A K = 1 by omega)
    have hodd : Odd l := Nat.odd_iff.2 (by omega)
    by_cases hE2 : TestGraph.numRuns .v Θ.E K = 2
    · right; left
      obtain ⟨k, m, k', m', hr', hm⟩ := twoRuns hE2
      exact ⟨p, l, hr, hodd, fullSpokes (by omega), Or.inl ⟨k, m, k', m', hr',
        by rw [Nat.even_iff, Nat.odd_iff]; omega, noRun (by omega)⟩⟩
    obtain ⟨k, m, hr', hm⟩ := oneRun (show TestGraph.numRuns .v Θ.E K = 1 by omega)
    have heven : Even m := Nat.even_iff.2 (by omega)
    by_cases hF1 : TestGraph.numRuns .v Θ.F K = 1
    · right; left
      obtain ⟨k', m', hr'', hm'⟩ := oneRun hF1
      exact ⟨p, l, hr, hodd, fullSpokes (by omega), Or.inr ⟨k, m, k', m', hr', heven, hr'',
        Nat.odd_iff.2 (by omega)⟩⟩
    left
    obtain ⟨h, hh, h1, h2⟩ := one_spoke (show Θ.spokeCut K = 1 by omega)
    refine ⟨p, l, k, m, h, hr, hodd, hr', heven, noRun (by omega), hh, cutAt_one h1,
      fun i hi hne ↦ (cutAt_zero (h2 i hi hne)).1, fun i hi ht hu hv ↦ ?_⟩
    have hne : i ≠ h := by
      rintro rfl
      exact (cutAt_one h1).1 hu hv
    exact ((cutAt_zero (h2 i hi hne)).2 ht).2 hu

end S9Run
end SignedPermutationSnarks
end GraphPuzzles
