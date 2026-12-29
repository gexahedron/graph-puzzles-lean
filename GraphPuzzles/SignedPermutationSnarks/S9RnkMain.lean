module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Lemma 9.13: the ranks of the labels in `S`

* `exists_comp`: every vertex of `Θ - S` lies in a component.
* `alternate`: in a stretch of the `A`-path outside `K` the vertices alternate between `S` and
  its complement.
* `s9RankStatement`: Lemma 9.13.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Rnk

variable {ι : Type} [DecidableEq ι]

theorem adj_symm {Θ : TestGraph ι} {x y : TV ι} (h : Θ.Adj x y) : Θ.Adj y x := Or.symm h

/-- Every vertex of `Θ - S` lies in a component of `Θ - S`. -/
theorem exists_comp (Θ : TestGraph ι) (S : Finset (TV ι)) {x : TV ι} (hx : x ∈ Θ.verts \ S) :
    ∃ L, Θ.IsComp S L ∧ x ∈ L := by
  classical
  let C := (Θ.verts \ S).powerset.filter fun K ↦
    x ∈ K ∧ ∀ a ∈ K, ∀ b ∈ Θ.verts \ S, Θ.Adj a b → b ∈ K
  have hC : C.Nonempty := ⟨Θ.verts \ S, by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.refl _, hx, fun _ _ b hb _ ↦ hb⟩⟩
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image C Finset.card hC
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hK hmin
  obtain ⟨hsub, hxK, hcl⟩ := hK
  have key : ∀ L ⊆ K, x ∈ L → (∀ a ∈ L, ∀ b ∈ K, Θ.Adj a b → b ∈ L) → L = K := by
    intro L hL hxL hLc
    refine Finset.eq_of_subset_of_card_le hL (hmin L ⟨hL.trans hsub, hxL, ?_⟩)
    intro a ha b hb hab
    exact hLc a ha b (hcl a (hL ha) b hb hab) hab
  refine ⟨K, ⟨⟨x, hxK⟩, hsub, hcl, ?_⟩, hxK⟩
  intro L hL hne hLc
  by_cases hxL : x ∈ L
  · exact key L hL hxL hLc
  · exfalso
    have h := key (K \ L) Finset.sdiff_subset (Finset.mem_sdiff.2 ⟨hxK, hxL⟩) (by
      intro a ha b hb hab
      rw [Finset.mem_sdiff] at ha ⊢
      exact ⟨hb, fun hbL ↦ ha.2 (hLc b hbL a ha.1 (adj_symm hab))⟩)
    obtain ⟨y, hy⟩ := hne
    have hy' : y ∈ K \ L := by rw [h]; exact hL hy
    exact (Finset.mem_sdiff.1 hy').2 hy

theorem adj_u (Θ : TestGraph ι) {j : ℕ} {i i' : ι} (h : Θ.A[j]? = some i)
    (h' : Θ.A[j + 1]? = some i') : Θ.Adj (.u i) (.u i') := by
  left
  have : TestGraph.Consec Θ.A i i' := ⟨j, h, h'⟩
  simp [TestGraph.arcW, this]

theorem u_mem_verts (Θ : TestGraph ι) {j : ℕ} {i : ι} (h : Θ.A[j]? = some i) :
    TV.u i ∈ Θ.verts := by
  have := List.mem_of_getElem? h
  simp [TestGraph.verts, this]

theorem notMem_S {Θ : TestGraph ι} {S K : Finset (TV ι)} (hB : Θ.Barrier S K) {x : TV ι}
    (hx : x ∈ K) : x ∉ S := (Finset.mem_sdiff.1 (hB.comp.2.1 hx)).2

/-- Two consecutive vertices of the `A`-path that do not both lie in `K`: exactly one of them lies
in `S`. -/
theorem step {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    {j : ℕ} {i i' : ι} (h : Θ.A[j]? = some i) (h' : Θ.A[j + 1]? = some i')
    (hK : ¬ (TV.u i ∈ K ∧ TV.u i' ∈ K)) : TV.u i ∈ S ↔ TV.u i' ∉ S := by
  have hadj := adj_u Θ h h'
  constructor
  · exact fun h1 h2 ↦ hB.inner _ h1 _ h2 hadj
  · intro h2
    by_contra h1
    have hx : TV.u i ∈ Θ.verts \ S := Finset.mem_sdiff.2 ⟨u_mem_verts Θ h, h1⟩
    have hy : TV.u i' ∈ Θ.verts \ S := Finset.mem_sdiff.2 ⟨u_mem_verts Θ h', h2⟩
    obtain ⟨L, hL, hxL⟩ := exists_comp Θ S hx
    have hyL := hL.2.2.1 _ hxL _ hy hadj
    by_cases hLK : L = K
    · subst hLK; exact hK ⟨hxL, hyL⟩
    · have hc := hB.single L hL hLK
      have he : TV.u i = TV.u i' := Finset.card_le_one.1 hc.le _ hxL _ hyL
      injection he with he
      subst he
      have hj := (List.getElem?_eq_some_iff.1 h).1
      have := (List.Nodup.getElem?_inj hj hG.nodup).1 (h.trans h'.symm)
      omega

/-- A vertex outside `K` next to a vertex of `K` lies in `S`; `K` on the right. -/
theorem left_mem {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    {j : ℕ} {i i' : ι} (h : Θ.A[j]? = some i) (h' : Θ.A[j + 1]? = some i')
    (h1 : TV.u i ∉ K) (h2 : TV.u i' ∈ K) : TV.u i ∈ S :=
  (step hG hB h h' fun h ↦ h1 h.1).2 (notMem_S hB h2)

/-- The same with `K` on the left. -/
theorem right_mem {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    {j : ℕ} {i i' : ι} (h : Θ.A[j]? = some i) (h' : Θ.A[j + 1]? = some i')
    (h1 : TV.u i ∈ K) (h2 : TV.u i' ∉ K) : TV.u i' ∈ S := by
  by_contra h3
  exact notMem_S hB h1 ((step hG hB h h' fun h ↦ h2 h.2).2 h3)

/-- In a stretch of the `A`-path outside `K` that begins at the position `s` with a vertex of `S`,
the vertices of `S` are those at even distance from the beginning. -/
theorem alternate {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    {s : ℕ} (hs : ∀ i, Θ.A[s]? = some i → TV.u i ∈ S) (d : ℕ)
    (hK : ∀ j i, s ≤ j → j ≤ s + d → Θ.A[j]? = some i → TV.u i ∉ K) :
    ∀ i, Θ.A[s + d]? = some i → (TV.u i ∈ S ↔ Even d) := by
  induction d with
  | zero => intro i hi; simpa using hs i hi
  | succ d ih =>
    intro i hi
    have hlt : s + d < Θ.A.length := by
      have := (List.getElem?_eq_some_iff.1 hi).1
      omega
    have h0 : Θ.A[s + d]? = some Θ.A[s + d] := List.getElem?_eq_getElem hlt
    have h1 := ih (fun j i a b ↦ hK j i a (by omega)) _ h0
    have h2 := step hG hB h0 hi fun h ↦ hK _ _ (by omega) (by omega) h0 h.1
    rw [Nat.even_add_one, ← h1, h2, not_not]

/-- The rank rule in a stretch outside `K` that begins at `s` with a vertex of `S`. -/
theorem alternate' {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    {s j : ℕ} (hs : ∀ i, Θ.A[s]? = some i → TV.u i ∈ S) (hsj : s ≤ j)
    (hK : ∀ k i, s ≤ k → k ≤ j → Θ.A[k]? = some i → TV.u i ∉ K) :
    ∀ i, Θ.A[j]? = some i → (TV.u i ∈ S ↔ Even (j - s)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsj
  have := alternate hG hB hs d hK
  simpa using this

/-- If `K` begins at `q` after a stretch outside `K` that begins at `s` with a vertex of `S`, then
the stretch has odd length. -/
theorem stretch_odd {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    {s q : ℕ} (hs : ∀ i, Θ.A[s]? = some i → TV.u i ∈ S) (hsq : s < q) (hq : q < Θ.A.length)
    (hK : ∀ k i, s ≤ k → k < q → Θ.A[k]? = some i → TV.u i ∉ K)
    (hqK : ∀ i, Θ.A[q]? = some i → TV.u i ∈ K) : Odd (q - s) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have h0 : Θ.A[m]? = some Θ.A[m] := List.getElem?_eq_getElem (by omega)
  have h1 : Θ.A[m + 1]? = some Θ.A[m + 1] := List.getElem?_eq_getElem hq
  have h2 := left_mem hG hB h0 h1 (hK _ _ (by omega) (by omega) h0) (hqK _ h1)
  have h3 := (alternate' hG hB hs (by omega) (fun k i a b ↦ hK k i a (by omega)) _ h0).1 h2
  have : m + 1 - s = (m - s) + 1 := by omega
  rw [this]
  exact h3.add_one

/-- The position after a run of `K` carries a vertex of `S`. -/
theorem after_run {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    {q : ℕ} (hq : 1 ≤ q) (h1 : ∀ i, Θ.A[q - 1]? = some i → TV.u i ∈ K)
    (h2 : ∀ i, Θ.A[q]? = some i → TV.u i ∉ K) : ∀ i, Θ.A[q]? = some i → TV.u i ∈ S := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  intro i hi
  have hlt := (List.getElem?_eq_some_iff.1 hi).1
  have h0 : Θ.A[m]? = some Θ.A[m] := List.getElem?_eq_getElem (by omega)
  exact right_mem hG hB h0 hi (h1 _ h0) (h2 _ hi)

theorem parity_iff {P : Prop} {a b : ℕ} (h : P ↔ Even a) (hab : a % 2 = 0 ↔ b % 2 = 1) :
    P ↔ Odd b := by
  rw [h, Nat.even_iff, Nat.odd_iff, hab]

theorem shapeZ {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    {p q k ℓ : ℕ} (h : Θ.ShapeZ K p q k ℓ) : Odd (q - p) ∧
      ∀ j i, Θ.A[j]? = some i → TV.u i ∉ K → (TV.u i ∈ S ↔ Odd (j + 1 + p)) := by
  obtain ⟨h1, h2, h3, hA, -⟩ := h
  have hs := after_run hG hB h1 (fun i hi ↦ (hA _ i hi).2 (by omega))
    (fun i hi hK ↦ by have := (hA _ i hi).1 hK; omega)
  refine ⟨stretch_odd hG hB hs h2 h3 (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega)
    (fun i hi ↦ (hA _ i hi).2 (by omega)), ?_⟩
  intro j i hi hK
  have hj : p ≤ j ∧ j < q := by
    by_contra hc
    exact hK ((hA _ i hi).2 (by omega))
  refine parity_iff (alternate' hG hB hs hj.1
    (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega) i hi) (by omega)

theorem head_mem {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    (hz : TV.z ∉ K) : ∀ i, Θ.A[0]? = some i → TV.u i ∈ S := by
  intro i hi
  rw [← List.head?_eq_getElem?] at hi
  exact ((hB.altA hz).2.1 i hi).2 hG.a_true

theorem oneRun {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    (hz : TV.z ∉ K) {p ℓ : ℕ} (h : TestGraph.OneRun .u Θ.A K p ℓ) (hℓ : Odd ℓ) :
    ∀ j i, Θ.A[j]? = some i → TV.u i ∉ K → (TV.u i ∈ S ↔ Odd (j + 1)) := by
  obtain ⟨h1, h2, hA⟩ := h
  have h0 := head_mem hG hB hz
  have hp : 0 < p := by
    by_contra hc
    have hi : Θ.A[0]? = some Θ.A[0] := List.getElem?_eq_getElem (by omega)
    exact notMem_S hB ((hA _ _ hi).2 (by omega)) (h0 _ hi)
  have hodd := stretch_odd hG hB h0 hp (by omega)
    (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega)
    (fun i hi ↦ (hA _ i hi).2 (by omega))
  have hs := after_run hG hB (q := p + ℓ) (by omega) (fun i hi ↦ (hA _ i hi).2 (by omega))
    (fun i hi hK ↦ by have := (hA _ i hi).1 hK; omega)
  rw [Nat.odd_iff] at hodd hℓ
  intro j i hi hK
  rcases Nat.lt_or_ge j p with hj | hj
  · exact parity_iff (alternate' hG hB h0 (Nat.zero_le j)
      (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega) i hi) (by omega)
  · have hj' : p + ℓ ≤ j := by
      by_contra hc
      exact hK ((hA _ i hi).2 (by omega))
    exact parity_iff (alternate' hG hB hs hj'
      (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega) i hi) (by omega)

/-- Two runs: the general rule, from which both parity cases follow. -/
theorem twoRuns {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hB : Θ.Barrier S K)
    (hz : TV.z ∉ K) {p ℓ p' ℓ' : ℕ} (h : TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ') :
    p % 2 = 1 ∧ (p' + p + ℓ) % 2 = 1 ∧ ∀ j i, Θ.A[j]? = some i → TV.u i ∉ K →
      (j < p ∧ (TV.u i ∈ S ↔ Even j)) ∨
      (p + ℓ ≤ j ∧ j < p' ∧ (TV.u i ∈ S ↔ Even (j - (p + ℓ)))) ∨
      (p' + ℓ' ≤ j ∧ (TV.u i ∈ S ↔ Even (j - (p' + ℓ')))) := by
  obtain ⟨h1, h2, h3, h4, hA⟩ := h
  have h0 := head_mem hG hB hz
  have hp : 0 < p := by
    by_contra hc
    have hi : Θ.A[0]? = some Θ.A[0] := List.getElem?_eq_getElem (by omega)
    exact notMem_S hB ((hA _ _ hi).2 (by omega)) (h0 _ hi)
  have hodd := stretch_odd hG hB h0 hp (by omega)
    (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega)
    (fun i hi ↦ (hA _ i hi).2 (by omega))
  have hs := after_run hG hB (q := p + ℓ) (by omega) (fun i hi ↦ (hA _ i hi).2 (by omega))
    (fun i hi hK ↦ by have := (hA _ i hi).1 hK; omega)
  have hodd' := stretch_odd hG hB hs h2 (by omega)
    (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega)
    (fun i hi ↦ (hA _ i hi).2 (by omega))
  have hs' := after_run hG hB (q := p' + ℓ') (by omega) (fun i hi ↦ (hA _ i hi).2 (by omega))
    (fun i hi hK ↦ by have := (hA _ i hi).1 hK; omega)
  rw [Nat.odd_iff] at hodd hodd'
  refine ⟨by omega, by omega, ?_⟩
  intro j i hi hK
  have hout : ¬ ((p ≤ j ∧ j < p + ℓ) ∨ (p' ≤ j ∧ j < p' + ℓ')) := fun hc ↦ hK ((hA _ i hi).2 hc)
  rcases Nat.lt_or_ge j p with hj | hj
  · exact Or.inl ⟨hj, alternate' hG hB h0 (Nat.zero_le j)
      (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega) i hi⟩
  · rcases Nat.lt_or_ge j p' with hj' | hj'
    · exact Or.inr (Or.inl ⟨by omega, hj', alternate' hG hB hs (by omega)
        (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega) i hi⟩)
    · exact Or.inr (Or.inr ⟨by omega, alternate' hG hB hs' (by omega)
        (fun k i a b hi hK ↦ by have := (hA _ i hi).1 hK; omega) i hi⟩)

/-- **Lemma 9.13.** -/
theorem s9RankStatement : S9RankStatement := by
  intro ι _ Θ S K hG hB
  refine ⟨fun p q k ℓ h ↦ shapeZ hG hB h, fun hz ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    exact head_mem hG hB hz i (by rwa [← List.head?_eq_getElem?])
  · exact fun p ℓ h hℓ ↦ oneRun hG hB hz h hℓ
  · intro p ℓ p' ℓ' h hℓ hℓ' j i hi hK
    rw [Nat.odd_iff] at hℓ hℓ'
    obtain ⟨h1, h2, h3⟩ := twoRuns hG hB hz h
    rcases h3 j i hi hK with ⟨a, b⟩ | ⟨a, a', b⟩ | ⟨a, b⟩ <;>
      exact parity_iff b (by omega)
  · intro p ℓ p' ℓ' h hℓ hℓ' j i hi hK
    rw [Nat.even_iff] at hℓ hℓ'
    have hlt := h.2.1
    obtain ⟨h1, h2, h3⟩ := twoRuns hG hB hz h
    rcases h3 j i hi hK with ⟨a, b⟩ | ⟨a, a', b⟩ | ⟨a, b⟩
    · have hc : ¬ (p + ℓ ≤ j ∧ j < p') := by omega
      simp only [hc, ↓reduceIte]
      exact parity_iff b (by omega)
    · simp only [a, a', and_self, ↓reduceIte]
      rw [b, Nat.even_iff, Nat.even_iff]
      omega
    · have hc : ¬ (p + ℓ ≤ j ∧ j < p') := by omega
      simp only [hc, ↓reduceIte]
      exact parity_iff b (by omega)

end S9Rnk
end SignedPermutationSnarks
end GraphPuzzles
