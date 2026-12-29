module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Section 11: runs of a set of labels

`s11RunsStatement`: the number of runs and the boundary, the run decomposition for one and two
runs, and the constancy of a function along a run.

A cyclic order is described by the sequence `cyc l h : ℕ → ι` of its labels, read modulo the length;
`IsRun a n X s ℓ` is the condition of `S11RunAt` for such a sequence `a` of period `n`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Run

/-! ## Runs of a periodic sequence -/

section Seq

variable {ι : Type} {a : ℕ → ι} {n : ℕ} {X : Finset ι}

/-- The entries at the positions `s, …, s + ℓ - 1` form a run of `X`. -/
def IsRun (a : ℕ → ι) (n : ℕ) (X : Finset ι) (s ℓ : ℕ) : Prop :=
  s < n ∧ 1 ≤ ℓ ∧ ℓ < n ∧ (∀ t < ℓ, a (s + t) ∈ X) ∧ a (s + ℓ) ∉ X ∧ a (s + n - 1) ∉ X

theorem shift (ha : ∀ i j, a i = a j ↔ i % n = j % n) {i j : ℕ} (h : a i = a j) (k : ℕ) :
    a (i + k) = a (j + k) :=
  (ha _ _).2 (Nat.ModEq.add_right k ((ha _ _).1 h))

/-- Every element of `X` lies in a run. -/
theorem exists_run (ha : ∀ i j, a i = a j ↔ i % n = j % n) {j k : ℕ} (hj : j < n)
    (hjX : a j ∈ X) (hk : k < n) (hkX : a k ∉ X) :
    ∃ s ℓ t, IsRun a n X s ℓ ∧ t < ℓ ∧ a j = a (s + t) := by
  classical
  have per : ∀ i, a (i + n) = a i := fun i ↦ (ha _ _).2 (Nat.add_mod_right i n)
  have hU : ∃ u, a (j + u) ∉ X := by
    refine ⟨n - j + k, ?_⟩
    rw [show j + (n - j + k) = k + n by omega, per]
    exact hkX
  have hV : ∃ v, v ≤ n ∧ a (j + n - v) ∉ X := by
    by_cases h : k ≤ j
    · refine ⟨j - k, by omega, ?_⟩
      rw [show j + n - (j - k) = k + n by omega, per]
      exact hkX
    · refine ⟨j + n - k, by omega, ?_⟩
      rw [show j + n - (j + n - k) = k by omega]
      exact hkX
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.find hU := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Nat.find hV := ⟨_, rfl⟩
  have hu1 : a (j + u) ∉ X := hu ▸ Nat.find_spec hU
  have hu2 : ∀ m < u, a (j + m) ∈ X := fun m hm ↦ by
    by_contra h
    exact Nat.find_min hU (hu ▸ hm) h
  have hv1 : v ≤ n ∧ a (j + n - v) ∉ X := hv ▸ Nat.find_spec hV
  have hv2 : ∀ m < v, a (j + n - m) ∈ X := fun m hm ↦ by
    by_contra h
    exact Nat.find_min hV (hv ▸ hm) ⟨by omega, h⟩
  have hu0 : u ≠ 0 := by rintro rfl; exact hu1 hjX
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hv1.2
    rw [Nat.sub_zero, per]
    exact hjX
  have huv : u + v ≤ n := by
    by_contra h
    apply hv1.2
    rw [show j + n - v = j + (n - v) by omega]
    exact hu2 _ (by omega)
  have key : ∀ i, a ((j + n - v + 1) % n + i) = a (j + n - v + 1 + i) := fun i ↦
    shift ha ((ha _ _).2 (Nat.mod_mod _ _)) i
  refine ⟨(j + n - v + 1) % n, u + v - 1, v - 1, ⟨Nat.mod_lt _ (by omega), by omega, by omega,
    fun t ht ↦ ?_, ?_, ?_⟩, by omega, ?_⟩
  · rw [key]
    by_cases h : t + 1 < v
    · rw [show j + n - v + 1 + t = j + n - (v - 1 - t) by omega]
      exact hv2 _ (by omega)
    · rw [show j + n - v + 1 + t = j + (t + 1 - v) + n by omega, per]
      exact hu2 _ (by omega)
  · rw [key, show j + n - v + 1 + (u + v - 1) = j + u + n by omega, per]
    exact hu1
  · rw [Nat.add_sub_assoc (by omega), key,
      show j + n - v + 1 + (n - 1) = j + n - v + n by omega, per]
    exact hv1.2
  · rw [key, show j + n - v + 1 + (v - 1) = j + n by omega, per]

/-- Two runs with a common element have the same last element. -/
theorem last_eq (ha : ∀ i j, a i = a j ↔ i % n = j % n) {s ℓ s' ℓ' t t' : ℕ}
    (h : IsRun a n X s ℓ) (h' : IsRun a n X s' ℓ') (ht : t < ℓ) (ht' : t' < ℓ')
    (e : a (s + t) = a (s' + t')) : a (s + (ℓ - 1)) = a (s' + (ℓ' - 1)) := by
  have hle : ∀ {s ℓ s' ℓ' t t' : ℕ}, IsRun a n X s ℓ → IsRun a n X s' ℓ' → t < ℓ → t' < ℓ' →
      a (s + t) = a (s' + t') → ℓ' - t' ≤ ℓ - t := by
    intro s ℓ s' ℓ' t t' h h' ht ht' e
    by_contra hlt
    apply h.2.2.2.2.1
    rw [show s + ℓ = s + t + (ℓ - t) by omega, shift ha e,
      show s' + t' + (ℓ - t) = s' + (t' + (ℓ - t)) by omega]
    exact h'.2.2.2.1 _ (by omega)
  have h1 := hle h h' ht ht' e
  have h2 := hle h' h ht' ht e.symm
  rw [show s + (ℓ - 1) = s + t + (ℓ - t - 1) by omega, shift ha e]
  congr 1
  omega

/-- A run is determined by its last element. -/
theorem run_unique (ha : ∀ i j, a i = a j ↔ i % n = j % n) {s ℓ s' ℓ' : ℕ}
    (h : IsRun a n X s ℓ) (h' : IsRun a n X s' ℓ')
    (e : a (s + (ℓ - 1)) = a (s' + (ℓ' - 1))) : s = s' ∧ ℓ = ℓ' := by
  have hle : ∀ {s ℓ s' ℓ' : ℕ}, IsRun a n X s ℓ → IsRun a n X s' ℓ' →
      a (s + (ℓ - 1)) = a (s' + (ℓ' - 1)) → ℓ' ≤ ℓ := by
    intro s ℓ s' ℓ' h h' e
    by_contra hlt
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h'
    apply h6
    have e' := shift ha e (n - ℓ)
    rw [show s + n - 1 = s + (ℓ - 1) + (n - ℓ) by omega, e',
      show s' + (ℓ' - 1) + (n - ℓ) = s' + (ℓ' - 1 - ℓ) + n by omega,
      (ha _ _).2 (Nat.add_mod_right _ n)]
    exact h4' _ (by omega)
  obtain rfl : ℓ = ℓ' := le_antisymm (hle h' h e.symm) (hle h h' e)
  have h1 : s + (ℓ - 1) ≡ s' + (ℓ - 1) [MOD n] := (ha _ _).1 e
  have h2 : s % n = s' % n := Nat.ModEq.add_right_cancel' _ h1
  rw [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at h2
  exact ⟨h2, rfl⟩

end Seq

/-! ## The sequence of a cyclic order -/

section Cyc

variable {ι : Type} [DecidableEq ι]

/-- The labels of a cyclic order, read modulo the length. -/
def cyc (l : List ι) (h : 0 < l.length) (j : ℕ) : ι := l[j % l.length]'(Nat.mod_lt _ h)

variable {l : List ι} {h : 0 < l.length}

omit [DecidableEq ι] in
theorem cyc_mem (j : ℕ) : cyc l h j ∈ l := List.getElem_mem _

theorem idxOf_cyc (hl : l.Nodup) (j : ℕ) : l.idxOf (cyc l h j) = j % l.length :=
  hl.idxOf_getElem _ _

omit [DecidableEq ι] in
theorem cyc_eq_iff (hl : l.Nodup) (i j : ℕ) :
    cyc l h i = cyc l h j ↔ i % l.length = j % l.length :=
  hl.getElem_inj_iff

theorem exists_cyc (h : 0 < l.length) {i : ι} (hi : i ∈ l) :
    ∃ j < l.length, cyc l h j = i := by
  have hj := List.idxOf_lt_length_iff.2 hi
  refine ⟨l.idxOf i, hj, ?_⟩
  simp only [cyc, Nat.mod_eq_of_lt hj, List.getElem_idxOf]

omit [DecidableEq ι] in
theorem getElem?_mod (j : ℕ) (i : ι) : l[j % l.length]? = some i ↔ i = cyc l h j := by
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ h), Option.some_inj]
  exact eq_comm

theorem cycNext_cyc (hl : l.Nodup) (j : ℕ) : cycNext l (cyc l h j) = cyc l h (j + 1) := by
  have h1 : (j % l.length + 1) % l.length = (j + 1) % l.length := by simp
  simp only [cycNext, idxOf_cyc hl, h1]
  rw [List.getD_eq_getElem?_getD, (getElem?_mod (h := h) _ _).2 rfl]
  rfl

theorem mem_arc {s ℓ : ℕ} (hℓ : ℓ ≤ l.length) (i : ι) :
    i ∈ ((l.rotate s).take ℓ).toFinset ↔ ∃ t < ℓ, i = cyc l h (s + t) := by
  rw [List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t < ℓ := by
      rw [List.length_take] at ht
      omega
    refine ⟨t, ht', ?_⟩
    rw [List.getElem_take, List.getElem_rotate]
    simp only [cyc, add_comm]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, by rw [List.length_take, List.length_rotate]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_rotate]
    simp only [cyc, add_comm]

end Cyc

/-! ## Strips -/

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

theorem row_nodup (T : Strip ι) (b : Bool) : (T.S11row b).Nodup := by
  cases b
  · exact T.nodup
  · exact T.perm.nodup_iff.1 T.nodup

theorem row_length (T : Strip ι) (b : Bool) : (T.S11row b).length = T.len := by
  cases b
  · rfl
  · exact T.perm.length_eq.symm

theorem mem_row (T : Strip ι) (b : Bool) (i : ι) : i ∈ T.S11row b ↔ i ∈ T.labels := by
  cases b
  · exact List.mem_toFinset.symm
  · exact T.perm.mem_iff.symm.trans List.mem_toFinset.symm

/-- The next label is a label. -/
theorem nxt_mem {b : Bool} {i : ι} (hi : i ∈ T.labels) : T.S11nxt b i ∈ T.labels := by
  have h1 := (mem_row T b i).2 hi
  have h0 := List.length_pos_of_mem h1
  obtain ⟨j, -, rfl⟩ := exists_cyc h0 h1
  rw [Strip.S11nxt, cycNext_cyc (row_nodup T b), ← mem_row T b]
  exact cyc_mem _

/-- The next label determines the label. -/
theorem nxt_inj {b : Bool} {i j : ι} (hi : i ∈ T.labels) (hj : j ∈ T.labels)
    (e : T.S11nxt b i = T.S11nxt b j) : i = j := by
  have h1 := (mem_row T b i).2 hi
  have h2 := (mem_row T b j).2 hj
  have h0 := List.length_pos_of_mem h1
  obtain ⟨p, -, rfl⟩ := exists_cyc h0 h1
  obtain ⟨q, -, rfl⟩ := exists_cyc h0 h2
  rw [Strip.S11nxt, Strip.S11nxt, cycNext_cyc (row_nodup T b), cycNext_cyc (row_nodup T b),
    cyc_eq_iff (row_nodup T b)] at e
  rw [cyc_eq_iff (row_nodup T b)]
  exact Nat.ModEq.add_right_cancel' 1 e

theorem image_nxt (T : Strip ι) (b : Bool) : T.labels.image (T.S11nxt b) = T.labels :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun _ hi ↦ nxt_mem hi)
    (Finset.card_image_of_injOn fun _ hi _ hj e ↦ nxt_inj hi hj e).ge

/-- As many edges of a rim enter `X` as leave it. -/
theorem card_enter (b : Bool) {X : Finset ι} (hX : X ⊆ T.labels) :
    (T.labels.filter fun i ↦ i ∉ X ∧ T.S11nxt b i ∈ X).card = T.S11numRuns b X := by
  have h1 : (T.labels.filter fun i ↦ T.S11nxt b i ∈ X).card = X.card := by
    rw [← Finset.card_image_of_injOn (f := T.S11nxt b)
      (fun i hi j hj e ↦ nxt_inj (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 e)]
    congr 1
    ext i
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨-, hj⟩, rfl⟩
      exact hj
    · intro hi
      have := hX hi
      rw [← image_nxt T b, Finset.mem_image] at this
      obtain ⟨j, hj, rfl⟩ := this
      exact ⟨j, ⟨hj, hi⟩, rfl⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := T.labels.filter fun i ↦ T.S11nxt b i ∈ X)
    (fun i ↦ i ∈ X)
  have h3 := Finset.card_filter_add_card_filter_not (s := X) (fun i ↦ T.S11nxt b i ∈ X)
  have e1 : (T.labels.filter fun i ↦ T.S11nxt b i ∈ X).filter (fun i ↦ i ∈ X) =
      X.filter fun i ↦ T.S11nxt b i ∈ X := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hX h.1, h.2⟩, h.1⟩⟩
  have e2 : (T.labels.filter fun i ↦ T.S11nxt b i ∈ X).filter (fun i ↦ i ∉ X) =
      T.labels.filter fun i ↦ i ∉ X ∧ T.S11nxt b i ∈ X := by
    ext i
    simp only [Finset.mem_filter]
    tauto
  rw [e1, e2] at h2
  unfold Strip.S11numRuns
  omega

/-- The boundary edges on one rim. -/
theorem card_bd_rim (b : Bool) {X : Finset ι} (hX : X ⊆ T.labels) :
    (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ T.S11nxt b i ∈ X)).card = 2 * T.S11numRuns b X := by
  have h2 := Finset.card_filter_add_card_filter_not
    (s := T.labels.filter fun i ↦ ¬ (i ∈ X ↔ T.S11nxt b i ∈ X)) (fun i ↦ i ∈ X)
  have e1 : (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ T.S11nxt b i ∈ X)).filter (fun i ↦ i ∈ X) =
      X.filter fun i ↦ T.S11nxt b i ∉ X := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨-, h1⟩, h⟩
      exact ⟨h, fun h' ↦ h1 ⟨fun _ ↦ h', fun _ ↦ h⟩⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨hX h, fun h1 ↦ h' (h1.1 h)⟩, h⟩
  have e2 : (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ T.S11nxt b i ∈ X)).filter (fun i ↦ i ∉ X) =
      T.labels.filter fun i ↦ i ∉ X ∧ T.S11nxt b i ∈ X := by
    ext i
    simp only [Finset.mem_filter]
    tauto
  rw [e1, e2, card_enter b hX] at h2
  unfold Strip.S11numRuns at h2 ⊢
  omega

/-- The boundary of `X` has two edges for every run. -/
theorem card_bd {X : Finset ι} (hX : X ⊆ T.labels) :
    (T.S11bd X).card = 2 * T.S11numRuns false X + 2 * T.S11numRuns true X := by
  have hb : ∀ b, ((T.S11bd X).filter fun e ↦ e.1 = b).card = 2 * T.S11numRuns b X := by
    intro b
    rw [← card_bd_rim b hX,
      ← Finset.card_map ⟨fun i : ι ↦ (b, i), fun _ _ e ↦ (Prod.mk.inj e).2⟩]
    congr 1
    ext ⟨c, i⟩
    simp only [Strip.S11bd, Strip.S11edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_map]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨i, h, rfl⟩
    · rintro ⟨j, h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨h, rfl⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := T.S11bd X) (fun e ↦ e.1 = false)
  have e2 : (T.S11bd X).filter (fun e ↦ ¬ e.1 = false) = (T.S11bd X).filter fun e ↦ e.1 = true := by
    simp only [Bool.not_eq_false]
  rw [e2, hb, hb] at h2
  exact h2.symm

/-- `S11RunAt` in terms of the sequence of the rim. -/
theorem runAt_iff (b : Bool) (h : 0 < (T.S11row b).length) (X : Finset ι) (s ℓ : ℕ) :
    T.S11RunAt b X s ℓ ↔ IsRun (cyc (T.S11row b) h) T.len X s ℓ := by
  have hn := row_length T b
  unfold Strip.S11RunAt IsRun
  refine and_congr_right fun h1 ↦ and_congr_right fun _ ↦ and_congr_right fun h3 ↦
    and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · exact fun hs t ht ↦ hs ((mem_arc (h := h) (by omega) _).2 ⟨t, ht, rfl⟩)
    · intro hs i hi
      obtain ⟨t, ht, rfl⟩ := (mem_arc (h := h) (by omega) i).1 hi
      exact hs t ht
  · rw [← hn]
    simp only [getElem?_mod (h := h), forall_eq]
  · rw [← hn]
    simp only [getElem?_mod (h := h), forall_eq]

/-- **Runs** (the facts on runs that Section 11 uses). -/
theorem s11RunsStatement : S11RunsStatement := by
  intro ι _ T h3 X hX hne hXne
  refine ⟨card_bd hX, fun b ↦ ?_⟩
  have hn := row_length T b
  have h : 0 < (T.S11row b).length := by omega
  have hl := row_nodup T b
  obtain ⟨a, haa⟩ : ∃ a, a = cyc (T.S11row b) h := ⟨_, rfl⟩
  have ha : ∀ i j, a i = a j ↔ i % T.len = j % T.len := by
    intro i j
    rw [haa, cyc_eq_iff hl, hn]
  have hnext : ∀ j, T.S11nxt b (a j) = a (j + 1) := fun j ↦ by
    rw [haa]
    exact cycNext_cyc hl j
  have hrun : ∀ s ℓ, T.S11RunAt b X s ℓ ↔ IsRun a T.len X s ℓ := fun s ℓ ↦ by
    rw [haa]
    exact runAt_iff b h X s ℓ
  have harc : ∀ {s ℓ}, IsRun a T.len X s ℓ → ∀ i, i ∈ T.S11arc b s ℓ ↔ ∃ t < ℓ, i = a (s + t) := by
    intro s ℓ hr i
    rw [haa]
    exact mem_arc (by have := hr.2.2.1; omega) i
  have hex : ∀ i ∈ T.labels, ∃ j < T.len, a j = i := by
    intro i hi
    rw [haa, ← hn]
    exact exists_cyc h ((mem_row T b i).2 hi)
  obtain ⟨k, hk, hkX⟩ : ∃ k < T.len, a k ∉ X := by
    obtain ⟨i, hi, hiX⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hX, hXne⟩)
    obtain ⟨k, hk, rfl⟩ := hex i hi
    exact ⟨k, hk, hiX⟩
  -- every label of `X` lies in a run, whose last label is counted by `S11numRuns`
  have hcov : ∀ i ∈ X, ∃ s ℓ, IsRun a T.len X s ℓ ∧ i ∈ T.S11arc b s ℓ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := hex i (hX hi)
    obtain ⟨s, ℓ, t, hr, ht, e⟩ := exists_run ha hj hi hk hkX
    exact ⟨s, ℓ, hr, (harc hr _).2 ⟨t, ht, e⟩⟩
  have hlast : ∀ {s ℓ}, IsRun a T.len X s ℓ →
      a (s + (ℓ - 1)) ∈ X.filter fun i ↦ T.S11nxt b i ∉ X := by
    intro s ℓ hr
    have h1 := hr.2.1
    refine Finset.mem_filter.2 ⟨hr.2.2.2.1 _ (by omega), ?_⟩
    rw [hnext, show s + (ℓ - 1) + 1 = s + ℓ by omega]
    exact hr.2.2.2.2.1
  have hends : ∀ z ∈ X.filter fun i ↦ T.S11nxt b i ∉ X,
      ∃ s ℓ, IsRun a T.len X s ℓ ∧ a (s + (ℓ - 1)) = z := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨s, ℓ, hr, hi⟩ := hcov z hz1
    obtain ⟨t, ht, rfl⟩ := (harc hr _).1 hi
    refine ⟨s, ℓ, hr, ?_⟩
    have : t = ℓ - 1 := by
      by_contra hne
      apply hz2
      rw [hnext, add_assoc]
      exact hr.2.2.2.1 _ (by omega)
    rw [this]
  have hsub : ∀ {s ℓ}, IsRun a T.len X s ℓ → T.S11arc b s ℓ ⊆ X :=
    fun hr ↦ ((hrun _ _).2 hr).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨s, ℓ, hr, -⟩ := hcov i hi
    exact Finset.card_pos.2 ⟨_, hlast hr⟩
  · intro h1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
    obtain ⟨s, ℓ, hr, e⟩ := hends z (by rw [hz]; exact Finset.mem_singleton_self z)
    refine ⟨s, ℓ, (hrun _ _).2 hr, Finset.Subset.antisymm (hsub hr) fun i hi ↦ ?_⟩
    obtain ⟨s', ℓ', hr', hi'⟩ := hcov i hi
    have e' := hlast hr'
    rw [hz, Finset.mem_singleton] at e'
    obtain ⟨rfl, rfl⟩ := run_unique ha hr hr' (e.trans e'.symm)
    exact hi'
  · intro h2
    obtain ⟨z, z', hzz, hz⟩ := Finset.card_eq_two.1 h2
    obtain ⟨s, ℓ, hr, e⟩ := hends z (by rw [hz]; simp)
    obtain ⟨s', ℓ', hr', e'⟩ := hends z' (by rw [hz]; simp)
    refine ⟨s, ℓ, s', ℓ', (hrun _ _).2 hr, (hrun _ _).2 hr', ?_,
      Finset.Subset.antisymm (Finset.union_subset (hsub hr) (hsub hr')) fun i hi ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨t, ht, rfl⟩ := (harc hr _).1 hi
      obtain ⟨t', ht', e1⟩ := (harc hr' _).1 hi'
      exact hzz (e.symm.trans ((last_eq ha hr hr' ht ht' e1).trans e'))
    · obtain ⟨s₁, ℓ₁, hr₁, hi₁⟩ := hcov i hi
      have e₁ := hlast hr₁
      rw [hz, Finset.mem_insert, Finset.mem_singleton] at e₁
      rcases e₁ with e₁ | e₁
      · obtain ⟨rfl, rfl⟩ := run_unique ha hr hr₁ (e.trans e₁.symm)
        exact Finset.mem_union_left _ hi₁
      · obtain ⟨rfl, rfl⟩ := run_unique ha hr' hr₁ (e'.trans e₁.symm)
        exact Finset.mem_union_right _ hi₁
  · intro s ℓ hr0
    have hr := (hrun s ℓ).1 hr0
    obtain ⟨-, -, -, r4, r5, r6⟩ := id hr
    refine ⟨fun i hi j hj hij ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨t, ht, rfl⟩ := (harc hr _).1 hi
      obtain ⟨q, hq, rfl⟩ := hex j (hX hj)
      have hidx : ∀ p, (T.S11row b).idxOf (a p) = p % T.len := fun p ↦ by
        rw [haa, idxOf_cyc hl, hn]
      obtain ⟨-, -, -, hor⟩ := hij
      rw [hidx, hidx, hn, Nat.mod_add_mod, Nat.mod_add_mod, ← ha, ← ha] at hor
      rcases hor with e | e
      · rw [← e] at hj ⊢
        refine (harc hr _).2 ⟨t + 1, ?_, by rw [add_assoc]⟩
        by_contra hlt
        apply r5
        rwa [show s + ℓ = s + t + 1 by omega]
      · have e1 : a q = a (s + t + T.len - 1) := by
          have := shift ha e (T.len - 1)
          rw [show q + 1 + (T.len - 1) = q + T.len by omega,
            (ha _ _).2 (Nat.add_mod_right q T.len)] at this
          rw [this]
          congr 1
          omega
        rw [e1] at hj ⊢
        have h0 : t ≠ 0 := by
          rintro rfl
          exact r6 hj
        refine (harc hr _).2 ⟨t - 1, by omega, ?_⟩
        rw [show s + t + T.len - 1 = s + (t - 1) + T.len by omega]
        exact (ha _ _).2 (Nat.add_mod_right _ _)
    · have hc : ∀ t < ℓ, f (a (s + t)) = f (a (s + 0)) := by
        intro t
        induction t with
        | zero => exact fun _ ↦ rfl
        | succ t ih =>
          intro ht
          rw [← ih (by omega), ← add_assoc, ← hnext]
          refine (hf _ ((harc hr _).2 ⟨t, by omega, rfl⟩) ?_).symm
          rw [hnext, add_assoc]
          exact r4 _ ht
      intro i hi j hj
      obtain ⟨t, ht, rfl⟩ := (harc hr _).1 hi
      obtain ⟨t', ht', rfl⟩ := (harc hr _).1 hj
      rw [hc t ht, hc t' ht']

end S11Run
end SignedPermutationSnarks
end GraphPuzzles
