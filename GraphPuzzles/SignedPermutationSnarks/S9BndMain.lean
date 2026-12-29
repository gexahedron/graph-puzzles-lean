module

public import GraphPuzzles.SignedPermutationSnarks.S9BndRuns

@[expose] public section

/-!
# The cost of a component, components without leaves

`s9CostBoundStatement`: *The cost of a component* in the proof of Lemma 9.11.
`s9BigCompStatement`: *No leaves* and the first part of *Components of cost 4*.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Bnd

open TestGraph

section

variable {ι : Type} [DecidableEq ι] {Θ : TestGraph ι} {K : Finset (TV ι)}

/-! ## Vertices of `K` -/

theorem mem_u (hK : K ⊆ Θ.verts) {i : ι} (h : TV.u i ∈ K) : i ∈ Θ.A := by
  have := hK h
  unfold verts at this
  split_ifs at this <;> simpa using this

theorem mem_v (hK : K ⊆ Θ.verts) {i : ι} (h : TV.v i ∈ K) : i ∈ Θ.A := by
  have := hK h
  unfold verts at this
  split_ifs at this <;> simpa using this

theorem mem_w (hK : K ⊆ Θ.verts) {i : ι} (h : TV.w i ∈ K) : i ∈ Θ.A ∧ Θ.t i = true := by
  have := hK h
  unfold verts at this
  split_ifs at this <;> simpa using this

theorem mem_z (hK : K ⊆ Θ.verts) (h : TV.z ∈ K) : Θ.hasZ = true := by
  have := hK h
  unfold verts at this
  split_ifs at this with h'
  · exact h'
  · simp at this

omit [DecidableEq ι] in
theorem mem_EF (hV : Θ.Valid) {i : ι} : i ∈ Θ.A ↔ i ∈ Θ.E ∨ i ∈ Θ.F := by
  rw [← hV.perm.mem_iff, List.mem_append]

omit [DecidableEq ι] in
theorem nodup_EF (hV : Θ.Valid) : Θ.E.Nodup ∧ Θ.F.Nodup ∧ ∀ i ∈ Θ.E, i ∉ Θ.F := by
  have h := List.nodup_append.1 (hV.perm.nodup_iff.2 hV.nodup)
  exact ⟨h.1, h.2.1, fun i hi hi' ↦ h.2.2 i hi i hi' rfl⟩

theorem runsB_pos (hV : Θ.Valid) (hK : K ⊆ Θ.verts) {i : ι} (h : TV.v i ∈ K) :
    1 ≤ numRuns .v Θ.E K + numRuns .v Θ.F K := by
  rcases (mem_EF hV).1 (mem_v hK h) with h' | h'
  · have := numRuns_pos h' h; omega
  · have := numRuns_pos h' h; omega

/-! ## The cost of a component -/

theorem four_le_cost_of_not_containsZ (hC : S9CostStatement) (hV : Θ.Valid) (hK : K ⊆ Θ.verts)
    (hne : K.Nonempty) (hz : K ≠ {TV.z}) (hZ : ¬ Θ.ContainsZ K) : 4 ≤ Θ.cost K := by
  rw [hC ι Θ hV K hK]
  by_cases hu : ∃ i, TV.u i ∈ K
  · obtain ⟨i, hi⟩ := hu
    have h1 := numRunsA_pos Θ hZ (mem_u hK hi) hi
    by_cases hv : ∃ i, TV.v i ∈ K
    · obtain ⟨i', hi'⟩ := hv
      have := runsB_pos hV hK hi'
      omega
    · have := one_le_spokeCut Θ (mem_u hK hi) (K := K) fun h ↦ hv ⟨i, h.1 hi⟩
      omega
  · by_cases hv : ∃ i, TV.v i ∈ K
    · obtain ⟨i, hi⟩ := hv
      have h1 := runsB_pos hV hK hi
      have := one_le_spokeCut Θ (mem_v hK hi) (K := K) fun h ↦ hu ⟨i, h.2 hi⟩
      omega
    · have hw : ∃ i, TV.w i ∈ K := by
        by_contra hw
        refine hz (Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, fun x hx ↦ ?_⟩)
        cases x with
        | u i => exact absurd ⟨i, hx⟩ hu
        | v i => exact absurd ⟨i, hx⟩ hv
        | w i => exact absurd ⟨i, hx⟩ hw
        | z => rfl
      obtain ⟨i, hi⟩ := hw
      have := two_le_spokeCut Θ (mem_w hK hi).1 (mem_w hK hi).2 hi (fun h ↦ hu ⟨i, h⟩)
        fun h ↦ hv ⟨i, h⟩
      omega

/-- If `K` contains the circuit `Z` and no vertex `v_i`, then all labels are split. -/
theorem three_le_spokeCut (hV : Θ.Valid) (hK : K ⊆ Θ.verts) (hZ : Θ.ContainsZ K)
    (hv : ¬ ∃ i, TV.v i ∈ K) : 3 ≤ Θ.spokeCut K := by
  have h := card_le_spokeCut Θ (K := K) (I := Θ.A.toFinset) fun i hi ↦
    ⟨List.mem_toFinset.1 hi, fun h ↦ hv ⟨i, h.1 (hZ.2 i (List.mem_toFinset.1 hi))⟩⟩
  rw [List.toFinset_card_of_nodup hV.nodup] at h
  exact (hV.F_ne (mem_z hK hZ.1)).2.trans h

theorem four_le_cost_of_containsZ (hC : S9CostStatement) (hV : Θ.Valid) (hK : K ⊆ Θ.verts)
    (hZ : Θ.ContainsZ K) : 4 ≤ Θ.cost K := by
  rw [hC ι Θ hV K hK]
  by_cases hv : ∃ i, TV.v i ∈ K
  swap
  · have := three_le_spokeCut hV hK hZ hv
    omega
  obtain ⟨i, hi⟩ := hv
  have h1 := runsB_pos hV hK hi
  by_cases hall : ∀ i ∈ Θ.A, TV.v i ∈ K
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hV.E_ne
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (hV.F_ne (mem_z hK hZ.1)).1
    have h2 := numRuns_pos he (hall e ((mem_EF hV).2 (Or.inl he)))
    have h3 := numRuns_pos hf (hall f ((mem_EF hV).2 (Or.inr hf)))
    omega
  · push Not at hall
    obtain ⟨i', hi', h'⟩ := hall
    have := one_le_spokeCut Θ hi' (K := K) fun h ↦ h' (h.1 (hZ.2 i' hi'))
    omega

omit [DecidableEq ι] in
theorem mem_endPair {mk : ι → TV ι} {l : List ι} {g g' : Bool} {x : TV ι × Bool}
    (h : x ∈ endPair mk l g g') : ∃ i ∈ l, x.1 = mk i := by
  unfold endPair at h
  split at h
  · rename_i i i' hi hi'
    rcases List.mem_pair.1 h with rfl | rfl
    · exact ⟨i, List.mem_of_mem_head? hi, rfl⟩
    · exact ⟨i', List.mem_of_getLast? hi', rfl⟩
  · simp at h

omit [DecidableEq ι] in
/-- In a test at an edge the vertices with a `1`-end are vertices `v_i`. -/
theorem ones_v (hV : Θ.Valid) (hz : Θ.hasZ = true) {x : TV ι} (hx : x ∈ Θ.ones) :
    ∃ i ∈ Θ.A, x = .v i := by
  unfold ones ends at hx
  simp only [hz, ↓reduceIte, List.nil_append, List.mem_map, List.mem_filter,
    List.mem_append] at hx
  obtain ⟨y, ⟨hy | hy, -⟩, rfl⟩ := hx
  · obtain ⟨i, hi, h⟩ := mem_endPair hy
    exact ⟨i, (mem_EF hV).2 (Or.inl hi), h⟩
  · obtain ⟨i, hi, h⟩ := mem_endPair hy
    exact ⟨i, (mem_EF hV).2 (Or.inr hi), h⟩

theorem six_le_cost (hC : S9CostStatement) (hG : Θ.Good) (hK : K ⊆ Θ.verts)
    (hZ : Θ.ContainsZ K) (hc : ¬ Θ.Conflict) (hQ : Disjoint K Θ.Q) : 6 ≤ Θ.cost K := by
  have hV := hG.toValid
  have hz := mem_z hK hZ.1
  rw [hC ι Θ hV K hK]
  by_cases hv : ∃ i, TV.v i ∈ K
  swap
  · have := three_le_spokeCut hV hK hZ hv
    omega
  obtain ⟨i, hi⟩ := hv
  have h1 := runsB_pos hV hK hi
  have hcard : Θ.Q.card = 2 := by
    have h := hG.ones_length
    simp only [hz, ↓reduceIte] at h
    rw [← h]
    exact List.toFinset_card_of_nodup (not_not.1 hc)
  obtain ⟨x, y, hxy, hQe⟩ := Finset.card_eq_two.1 hcard
  have hx : x ∈ Θ.Q := by simp [hQe]
  have hy : y ∈ Θ.Q := by simp [hQe]
  obtain ⟨a, ha, rfl⟩ := ones_v hV hz (List.mem_toFinset.1 hx)
  obtain ⟨b, hb, rfl⟩ := ones_v hV hz (List.mem_toFinset.1 hy)
  have hab : a ≠ b := fun e ↦ hxy (e ▸ rfl)
  have h2 := card_le_spokeCut Θ (K := K) (I := {a, b}) (by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨ha, fun h ↦ Finset.disjoint_left.1 hQ (h.1 (hZ.2 _ ha)) hx⟩
    · rw [Finset.mem_singleton.1 hj]
      exact ⟨hb, fun h ↦ Finset.disjoint_left.1 hQ (h.1 (hZ.2 _ hb)) hy⟩)
  rw [Finset.card_pair hab] at h2
  omega

/-! ## Components without leaves -/

/-- One step along a path: if all neighbours in `K` of a vertex without the leaf property lie on
the path, then the next vertex of the path is in `K`. -/
theorem step {mk : ι → TV ι} {l : List ι} (hl : l.Nodup) {j : ℕ}
    (hd : ∀ x ∈ K, 2 ≤ Θ.degIn K x)
    (hn : ∀ i ∈ l, ∀ y ∈ K, Θ.Adj (mk i) y →
      ∃ i', y = mk i' ∧ (Consec l i i' ∨ Consec l i' i))
    (h : At mk l K j) : At mk l K (j + 1) := by
  obtain ⟨i, hi, hiK⟩ := h
  have hil := List.mem_of_getElem? hi
  by_cases hj : j + 1 < l.length
  · have hj' : l[j + 1]? = some l[j + 1] := List.getElem?_eq_getElem hj
    refine ⟨_, hj', (both_of_degIn (a := mk (l.getD (j - 1) i)) (hd _ hiK) ?_).2.1⟩
    intro y hy hA
    obtain ⟨i', rfl, h | h⟩ := hn i hil y hy hA
    · right
      have := consec_pos hl hi h
      rw [hj'] at this
      rw [Option.some.inj this]
    · left
      have := (consec_pos' hl hi h).2
      simp [List.getD_eq_getElem?_getD, this]
  · refine absurd rfl (both_of_degIn (a := mk (l.getD (j - 1) i))
      (b := mk (l.getD (j - 1) i)) (hd _ hiK) ?_).2.2
    intro y hy hA
    left
    obtain ⟨i', rfl, h | h⟩ := hn i hil y hy hA
    · have := (List.getElem?_eq_some_iff.1 (consec_pos hl hi h)).1
      omega
    · have := (consec_pos' hl hi h).2
      simp [List.getD_eq_getElem?_getD, this]

theorem no_path {mk : ι → TV ι} {l : List ι} (hl : l.Nodup)
    (hd : ∀ x ∈ K, 2 ≤ Θ.degIn K x)
    (hn : ∀ i ∈ l, ∀ y ∈ K, Θ.Adj (mk i) y →
      ∃ i', y = mk i' ∧ (Consec l i i' ∨ Consec l i' i)) {i : ι} (hi : i ∈ l) : mk i ∉ K := by
  intro h
  obtain ⟨j, hj⟩ := at_of_mem hi h
  have key : ∀ m, At mk l K (j + m) := by
    intro m
    induction m with
    | zero => exact hj
    | succ m ih => exact step hl hd hn ih
  have := (key l.length).lt
  omega

omit [DecidableEq ι] in
theorem consec_mem {l : List ι} {i i' : ι} (h : Consec l i i') : i ∈ l ∧ i' ∈ l := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

/-- A set without leaves contains a vertex `u_i`. -/
theorem hasU (hV : Θ.Valid) (hK : K ⊆ Θ.verts) (hne : K.Nonempty)
    (hd : ∀ x ∈ K, 2 ≤ Θ.degIn K x) : ∃ i, TV.u i ∈ K := by
  by_contra hu
  obtain ⟨hE, hF, hEF⟩ := nodup_EF hV
  have hw : ∀ i, TV.w i ∉ K := fun i hi ↦
    hu ⟨i, (both_of_degIn (hd _ hi) fun y _ h ↦ adj_w h).1⟩
  have hz : TV.z ∉ K := fun hz ↦ by
    refine (both_of_degIn (a := TV.z) (b := TV.z) (hd _ hz) fun y hy h ↦ ?_).2.2 rfl
    obtain ⟨i, rfl, -⟩ := adj_z h
    exact absurd ⟨i, hy⟩ hu
  have hv : ∀ i, TV.v i ∉ K := fun i hi ↦ by
    rcases (mem_EF hV).1 (mem_v hK hi) with h | h
    · refine no_path (mk := TV.v) hE hd (fun i hi y hy hA ↦ ?_) h hi
      rcases adj_v hA with rfl | rfl | ⟨i', rfl, h | h | h⟩
      · exact absurd hy (hw i)
      · exact absurd ⟨i, hy⟩ hu
      · exact ⟨i', rfl, h⟩
      · exact absurd (consec_mem h).1 (hEF i hi)
      · exact absurd (consec_mem h).2 (hEF i hi)
    · refine no_path (mk := TV.v) hF hd (fun i hi y hy hA ↦ ?_) h hi
      rcases adj_v hA with rfl | rfl | ⟨i', rfl, (h | h) | h⟩
      · exact absurd hy (hw i)
      · exact absurd ⟨i, hy⟩ hu
      · exact absurd hi (hEF i (consec_mem h).1)
      · exact absurd hi (hEF i (consec_mem h).2)
      · exact ⟨i', rfl, h⟩
  obtain ⟨x, hx⟩ := hne
  cases x with
  | u i => exact hu ⟨i, hx⟩
  | v i => exact hv i hx
  | w i => exact hw i hx
  | z => exact hz hx

/-- A set without leaves that does not contain the circuit `Z` contains a vertex `v_i`. -/
theorem hasV (hV : Θ.Valid) (hK : K ⊆ Θ.verts) (hne : K.Nonempty)
    (hd : ∀ x ∈ K, 2 ≤ Θ.degIn K x) (hZ : ¬ Θ.ContainsZ K) : ∃ i, TV.v i ∈ K := by
  by_contra hv
  have hw : ∀ i, TV.w i ∉ K := fun i hi ↦
    hv ⟨i, (both_of_degIn (hd _ hi) fun y _ h ↦ adj_w h).2.1⟩
  by_cases hz : TV.z ∈ K
  · have hl : 0 < Θ.A.length := by have := hV.two; omega
    have h0 : Θ.A[0]? = some Θ.A[0] := List.getElem?_eq_getElem hl
    have hlast : Θ.A[Θ.A.length - 1]? = some Θ.A[Θ.A.length - 1] :=
      List.getElem?_eq_getElem (by omega)
    have hz0 := both_of_degIn (a := TV.u Θ.A[0]) (b := TV.u Θ.A[Θ.A.length - 1]) (hd _ hz)
      fun y _ h ↦ by
        obtain ⟨i, rfl, h | h⟩ := adj_z h
        · rw [List.head?_eq_getElem?, h0] at h
          exact Or.inl (by rw [Option.some.inj h])
        · rw [List.getLast?_eq_getElem?, hlast] at h
          exact Or.inr (by rw [Option.some.inj h])
    have key : ∀ j, (hj : j < Θ.A.length) → TV.u Θ.A[j] ∈ K := by
      intro j
      induction j with
      | zero => exact fun _ ↦ hz0.1
      | succ j ih =>
        intro hj
        have hi : Θ.A[j]? = some Θ.A[j] := List.getElem?_eq_getElem (by omega)
        have hj' : Θ.A[j + 1]? = some Θ.A[j + 1] := List.getElem?_eq_getElem hj
        refine (both_of_degIn (a := if j = 0 then TV.z else TV.u (Θ.A.getD (j - 1) Θ.A[j]))
          (hd _ (ih (by omega))) ?_).2.1
        intro y hy hA
        rcases adj_u hA with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h | h⟩ | ⟨i', rfl, h | h⟩
        · exact absurd hy (hw _)
        · exact absurd ⟨_, hy⟩ hv
        · left
          rw [List.head?_eq_getElem?] at h
          have := (List.Nodup.getElem?_inj hl hV.nodup).1 (h.trans hi.symm)
          simp [← this]
        · rw [List.getLast?_eq_getElem?] at h
          have := (List.Nodup.getElem?_inj (by omega) hV.nodup).1 (h.trans hi.symm)
          omega
        · right
          have := consec_pos hV.nodup hi h
          rw [hj'] at this
          rw [Option.some.inj this]
        · left
          obtain ⟨h1, h2⟩ := consec_pos' hV.nodup hi h
          have h3 : j ≠ 0 := by omega
          simp [h3, List.getD_eq_getElem?_getD, h2]
    refine hZ ⟨hz, fun i hi ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hi
    exact key j hj
  · obtain ⟨i, hi⟩ := hasU hV hK hne hd
    refine no_path (mk := TV.u) hV.nodup hd (fun i _ y hy hA ↦ ?_) (mem_u hK hi) hi
    rcases adj_u hA with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
    · exact absurd hy (hw i)
    · exact absurd ⟨i, hy⟩ hv
    · exact absurd hy hz
    · exact h

/-! ## Components of cost `4` -/

omit [DecidableEq ι] in
theorem mem_segment {mk : ι → TV ι} {l : List ι} {p m : ℕ} (h : OneRun mk l K p m) {i : ι} :
    i ∈ (l.drop p).take m ↔ i ∈ l ∧ mk i ∈ K := by
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hi
    rw [List.getElem?_take] at hj
    split_ifs at hj with hjm
    rw [List.getElem?_drop] at hj
    exact ⟨List.mem_of_getElem? hj, (h.2.2 _ _ hj).2 ⟨by omega, by omega⟩⟩
  · rintro ⟨hi, hK⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hi
    have := (h.2.2 _ _ hj).1 hK
    refine List.mem_iff_getElem?.2 ⟨j - p, ?_⟩
    rw [List.getElem?_take, List.getElem?_drop, show p + (j - p) = j by omega, hj]
    simp only [show j - p < m by omega, ↓reduceIte]

theorem card_segment {mk : ι → TV ι} {l : List ι} (hl : l.Nodup) {p m : ℕ}
    (h : OneRun mk l K p m) : ((l.drop p).take m).toFinset.card = m := by
  rw [List.toFinset_card_of_nodup (hl.sublist
    ((List.take_sublist _ _).trans (List.drop_sublist _ _))), List.length_take, List.length_drop]
  have := h.2.1
  omega

/-- The runs on `A` and on `G` (`E` or `F`) form a common block. -/
theorem commonBlock_of_runs {S : Finset (TV ι)} (hV : Θ.Valid) (hK : K ⊆ Θ.verts)
    (hS : ∀ x ∈ K, x ∉ S) (hd : ∀ x ∈ K, 2 ≤ Θ.degIn K x) (hz : TV.z ∉ K)
    (hs : Θ.spokeCut K = 0) {G : List ι} (hG : G = Θ.E ∨ G = Θ.F) (hGn : G.Nodup)
    (hGv : ∀ i, TV.v i ∈ K → i ∈ G) (hGA : ∀ i ∈ G, i ∈ Θ.A) {p ℓ q m : ℕ}
    (hA : OneRun .u Θ.A K p ℓ) (hB : OneRun .v G K q m) : Θ.CommonBlock S := by
  have hset : ((Θ.A.drop p).take ℓ).toFinset = ((G.drop q).take m).toFinset := by
    ext i
    rw [List.mem_toFinset, List.mem_toFinset, mem_segment hA, mem_segment hB]
    constructor
    · rintro ⟨hi, h⟩
      have := (full_of_spokeCut Θ hs hi).1 h
      exact ⟨hGv i this, this⟩
    · rintro ⟨hi, h⟩
      exact ⟨hGA i hi, (full_of_spokeCut Θ hs (hGA i hi)).2 h⟩
  have hc := card_segment hV.nodup hA
  have hm : m = ℓ := by rw [← card_segment hGn hB, ← hset, hc]
  subst hm
  refine ⟨G, p, q, m, hG, ?_, hA.2.1, hB.2.1, hset, fun i hi ↦ ?_⟩
  · by_contra hlt
    have h1 : m = 1 := by have := hA.1; omega
    rw [h1] at hc
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
    have hu : ∀ i, TV.u i ∈ K → i = a := fun i hi ↦ by
      have : i ∈ ((Θ.A.drop p).take m).toFinset :=
        List.mem_toFinset.2 ((mem_segment hA).2 ⟨mem_u hK hi, hi⟩)
      rw [h1, ha] at this
      exact Finset.mem_singleton.1 this
    have haK : TV.u a ∈ K := by
      have : a ∈ ((Θ.A.drop p).take m).toFinset := by rw [h1, ha]; simp
      exact ((mem_segment hA).1 (List.mem_toFinset.1 this)).2
    refine (both_of_degIn (a := if Θ.t a = true then TV.w a else TV.v a)
      (b := if Θ.t a = true then TV.w a else TV.v a) (hd _ haK) fun y hy h ↦ ?_).2.2 rfl
    left
    rcases adj_u h with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, -⟩ | ⟨i', rfl, h | h⟩
    · simp [ht]
    · simp [ht]
    · exact absurd hy hz
    · obtain rfl := hu i' hy
      obtain ⟨j, h1, h2⟩ := h
      have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 hV.nodup).1
        (h1.trans h2.symm)
      omega
    · obtain rfl := hu i' hy
      obtain ⟨j, h1, h2⟩ := h
      have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 hV.nodup).1
        (h1.trans h2.symm)
      omega
  · have h := (mem_segment hA).1 hi
    exact ⟨hS _ h.2, hS _ ((full_of_spokeCut Θ hs h.1).1 h.2)⟩

theorem commonBlock (hC : S9CostStatement) {S : Finset (TV ι)} (hV : Θ.Valid)
    (hK : K ⊆ Θ.verts) (hS : ∀ x ∈ K, x ∉ S) (hd : ∀ x ∈ K, 2 ≤ Θ.degIn K x)
    (hu : ∃ i, TV.u i ∈ K) (hv : ∃ i, TV.v i ∈ K) (hcost : Θ.cost K = 4) (hz : TV.z ∉ K) :
    Θ.CommonBlock S := by
  obtain ⟨hE, hF, -⟩ := nodup_EF hV
  obtain ⟨i, hi⟩ := hu
  obtain ⟨i', hi'⟩ := hv
  rw [hC ι Θ hV K hK, numRunsA_eq Θ hz] at hcost
  have h1 := numRuns_pos (mem_u hK hi) hi
  have h2 := runsB_pos hV hK hi'
  have hs : Θ.spokeCut K = 0 := by omega
  obtain ⟨p, ℓ, hA⟩ := oneRun_of_numRuns (show numRuns TV.u Θ.A K = 1 by omega)
  rcases Nat.eq_zero_or_pos (numRuns TV.v Θ.F K) with h0 | h0
  · obtain ⟨q, m, hB⟩ := oneRun_of_numRuns (show numRuns TV.v Θ.E K = 1 by omega)
    refine commonBlock_of_runs hV hK hS hd hz hs (Or.inl rfl) hE (fun j hj ↦ ?_)
      (fun j hj ↦ (mem_EF hV).2 (Or.inl hj)) hA hB
    refine ((mem_EF hV).1 (mem_v hK hj)).resolve_right fun h ↦ ?_
    have := numRuns_pos h hj
    omega
  · obtain ⟨q, m, hB⟩ := oneRun_of_numRuns (show numRuns TV.v Θ.F K = 1 by omega)
    refine commonBlock_of_runs hV hK hS hd hz hs (Or.inr rfl) hF (fun j hj ↦ ?_)
      (fun j hj ↦ (mem_EF hV).2 (Or.inr hj)) hA hB
    refine ((mem_EF hV).1 (mem_v hK hj)).resolve_left fun h ↦ ?_
    have := numRuns_pos h hj
    omega

end

/-! ## The statements -/

/-- *The cost of a component* (proof of Lemma 9.11): the lower bounds. -/
theorem s9CostBoundStatement (hCost : S9CostStatement) : S9CostBoundStatement := by
  intro ι _ Θ hG K hK hne hz
  refine ⟨?_, six_le_cost hCost hG hK⟩
  by_cases hZ : Θ.ContainsZ K
  · exact four_le_cost_of_containsZ hCost hG.toValid hK hZ
  · exact four_le_cost_of_not_containsZ hCost hG.toValid hK hne hz hZ

/-- *No leaves* (second part) and *Components of cost 4* (first part) in the proof of
Lemma 9.11. -/
theorem s9BigCompStatement (hCost : S9CostStatement) : S9BigCompStatement := by
  intro ι _ Θ hV S K hcomp _ hd hZ
  have hK : K ⊆ Θ.verts := fun x hx ↦ (Finset.mem_sdiff.1 (hcomp.2.1 hx)).1
  have hS : ∀ x ∈ K, x ∉ S := fun x hx ↦ (Finset.mem_sdiff.1 (hcomp.2.1 hx)).2
  have hu := hasU hV hK hcomp.1 hd
  have hv := hasV hV hK hcomp.1 hd hZ
  exact ⟨hu, hv, commonBlock hCost hV hK hS hd hu hv⟩

end S9Bnd
end SignedPermutationSnarks
end GraphPuzzles
