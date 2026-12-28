module

public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.RemovableCircuits.BridgeModel

@[expose] public section

/-!
# From a successful trial to the cover

The contract theorems of the lane `Cover`. The two matchings of `2 - m` and the four of `m` form
a Berge–Fulkerson cover; parity and, for four labels, the rim edge between the two middle
labels of the block determine the spokes of the first two. The theorem for displays follows
from the model by `RemovableCircuits.Bridge.bridgeStatement`. (`modelEvenStatement` is in
`CoverDegree.lean`.)
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Cover

open LoopMultigraph RemovableCircuits

universe u v

variable {n : ℕ}

/-- Two matchings for `2 - m` and four for `m` form a cover. -/
theorem modelCover_of_matchings {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} (hm : ∀ e, m e ≤ 2)
    (h4 : IsMatchingSum (permGraph π) 4 m) {P Q : Finset (PEdge n)}
    (hP : (permGraph π).IsPerfectMatching P) (hQ : (permGraph π).IsPerfectMatching Q)
    (hPQ : ∀ e, ind P e + ind Q e = 2 - m e) (hS : SpokeForm n P Q) : ModelCover π := by
  obtain ⟨N, hN, hNm⟩ := h4
  refine ⟨![P, Q, N 0, N 1, N 2, N 3], ?_, ?_, hS⟩
  · intro k
    fin_cases k
    · exact hP
    · exact hQ
    · exact hN 0
    · exact hN 1
    · exact hN 2
    · exact hN 3
  · intro e
    have h1 : ind (N 0) e + ind (N 1) e + ind (N 2) e + ind (N 3) e = m e := by
      rw [← hNm e, Finset.card_filter, Fin.sum_univ_four]
      rfl
    have h2 := hPQ e
    have h3 := hm e
    refine (card_filter_six _ e).trans ?_
    change ind P e + ind Q e + ind (N 0) e + ind (N 1) e + ind (N 2) e + ind (N 3) e = 2
    omega

/-- The two matchings of a sum of two. -/
theorem exists_pair {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ}
    (h : IsMatchingSum (permGraph π) 2 m) : ∃ P Q : Finset (PEdge n),
      (permGraph π).IsPerfectMatching P ∧ (permGraph π).IsPerfectMatching Q ∧
        ∀ e, ind P e + ind Q e = m e := by
  obtain ⟨M, hM, hMm⟩ := h
  refine ⟨M 0, M 1, hM 0, hM 1, fun e ↦ ?_⟩
  rw [← hMm e, Finset.card_filter, Fin.sum_univ_two]
  rfl

theorem arcMult_le (s : Fin n) (len : ℕ) (p : Fin n) : arcMult s len p ≤ 2 := by
  unfold arcMult; split_ifs <;> omega

theorem twoMult_le (π : Equiv.Perm (Fin n)) (i : Fin n) (ℓ : ℕ) (e : PEdge n) :
    twoMult π i ℓ e ≤ 2 := by
  rcases e with ⟨_ | _, p⟩ | j
  · exact arcMult_le _ _ _
  · exact arcMult_le _ _ _
  · simp only [twoMult]; split_ifs <;> omega

theorem fourMult_le (i s₁ : Fin n) (l₁ : ℕ) (s₂ : Fin n) (l₂ : ℕ) (e : PEdge n) :
    fourMult i s₁ l₁ s₂ l₂ e ≤ 2 := by
  rcases e with ⟨_ | _, p⟩ | j <;> simp only [fourMult] <;> split_ifs <;> omega

/-- A set with an odd number of elements among two given ones is a singleton. -/
theorem eq_singleton_of_odd {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (hS : ∀ j ∈ S, j = a ∨ j = b) (hodd : S.card % 2 = 1) :
    (S = {a} ∧ b ∉ S) ∨ (S = {b} ∧ a ∉ S) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have h : S = {a, b} := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hS j, by rintro (rfl | rfl) <;> assumption⟩
    rw [h, Finset.card_pair hab] at hodd
    omega
  · refine .inl ⟨?_, hb⟩
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj ↦ (hS j hj).resolve_right fun h ↦ hb (h ▸ hj), fun h ↦ h ▸ ha⟩
  · refine .inr ⟨?_, ha⟩
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj ↦ (hS j hj).resolve_left fun h ↦ ha (h ▸ hj), fun h ↦ h ▸ hb⟩
  · have h : S = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      rcases hS j hj with rfl | rfl <;> contradiction
    simp [h] at hodd

/-- A successful two-label trial. -/
theorem cover_of_two {π : Equiv.Perm (Fin n)} (hn : n % 2 = 1) {i : Fin n} {ℓ : ℕ}
    (hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) (hℓn : ℓ < n) (h : Succeeds π (twoMult π i ℓ)) :
    ModelCover π := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_pair h.2
  have hne : i ≠ sh i ℓ := fun hi ↦ by
    have := (sh_inj i (by omega) hℓn).mp ((sh_zero i).trans hi)
    omega
  have hj (j : Fin n) : (j ∈ spokes P → j ∉ spokes Q) ∧
      ((j ∈ spokes P ∨ j ∈ spokes Q) ↔ (j = i ∨ j = sh i ℓ)) := by
    have := hPQ (.inr j)
    simp only [ind, twoMult] at this
    simp only [mem_spokes]
    split_ifs at this <;> simp_all
  have key (A B : Finset (PEdge n)) (hA : spokes A = {i}) (hB : (spokes B).card % 2 = 1)
      (hAB : ∀ j, (j ∈ spokes A → j ∉ spokes B) ∧
        ((j ∈ spokes A ∨ j ∈ spokes B) ↔ (j = i ∨ j = sh i ℓ))) : SpokeForm n A B := by
    refine .inl ⟨i, ℓ, hℓ, hℓn, hA, ?_⟩
    rcases eq_singleton_of_odd hne (fun j hj ↦ (hAB j).2.mp (.inr hj)) hB with h | h
    · exact absurd (h.1 ▸ Finset.mem_singleton_self i) ((hAB i).1 (by simp [hA]))
    · exact h.1
  have hjs (j : Fin n) : (j ∈ spokes Q → j ∉ spokes P) ∧
      ((j ∈ spokes Q ∨ j ∈ spokes P) ↔ (j = i ∨ j = sh i ℓ)) :=
    ⟨fun h1 h2 ↦ (hj j).1 h2 h1, or_comm.trans (hj j).2⟩
  rcases eq_singleton_of_odd hne (fun j h ↦ (hj j).2.mp (.inl h)) (spokes_odd hP hn) with h' | h'
  · exact modelCover_of_matchings (twoMult_le π i ℓ) h.1 hP hQ hPQ
      (key P Q h'.1 (spokes_odd hQ hn) hj)
  · have hiQ : i ∈ spokes Q := ((hj i).2.mpr (.inl rfl)).resolve_left h'.2
    rcases eq_singleton_of_odd hne (fun j h ↦ (hj j).2.mp (.inr h)) (spokes_odd hQ hn)
      with h'' | h''
    · exact modelCover_of_matchings (twoMult_le π i ℓ) h.1 hQ hP
        (fun e ↦ (Nat.add_comm _ _).trans (hPQ e)) (key Q P h''.1 (spokes_odd hP hn) hjs)
    · exact absurd hiQ h''.2

/-- The spokes of the two matchings of a four-label trial; `P` contains the rim edge between the
two middle labels. -/
theorem spokeForm_four {π : Equiv.Perm (Fin n)} (hn : n % 2 = 1) (h5 : 5 ≤ n) {i s₁ s₂ : Fin n}
    {l₁ l₂ : ℕ} {P Q : Finset (PEdge n)}
    (hP : (permGraph π).IsPerfectMatching P) (hQ : (permGraph π).IsPerfectMatching Q)
    (hPQ : ∀ e, ind P e + ind Q e = 2 - fourMult i s₁ l₁ s₂ l₂ e)
    (hmid : ind P (.inl (false, sh i 1)) = 1) : SpokeForm n P Q := by
  have r0 := hPQ (.inl (false, sh i 0))
  have r1 := hPQ (.inl (false, sh i 1))
  have r2 := hPQ (.inl (false, sh i 2))
  simp only [fourMult, off_sh i (show 0 < n by omega), off_sh i (show 1 < n by omega),
    off_sh i (show 2 < n by omega)] at r0 r1 r2
  norm_num at r0 r1 r2
  have p1 := hP (false, sh i 1)
  have p2 := hP (false, sh i 2)
  have q1 := hQ (false, sh i 1)
  have q2 := hQ (false, sh i 2)
  rw [degreeIn_perm, rot_symm_sh i 0] at p1 q1
  rw [degreeIn_perm, rot_symm_sh i 1] at p2 q2
  simp only [spokeAt] at p1 p2 q1 q2
  have hact (j : Fin n) : off i j ≤ 3 ↔ j = i ∨ j = sh i 1 ∨ j = sh i 2 ∨ j = sh i 3 := by
    constructor
    · intro h
      have hj := sh_off i j
      have h0 := sh_zero i
      generalize off i j = k at h hj
      interval_cases k
      · exact .inl (hj.symm.trans h0)
      · exact .inr (.inl hj.symm)
      · exact .inr (.inr (.inl hj.symm))
      · exact .inr (.inr (.inr hj.symm))
    · rintro (h | h | h | h)
      · rw [h, show off i i = 0 by simpa [sh_zero] using off_sh i (show 0 < n by omega)]
        omega
      all_goals rw [h, off_sh i (by omega)]
      all_goals omega
  have hj (j : Fin n) : (j ∈ spokes P → j ∉ spokes Q) ∧
      ((j ∈ spokes P ∨ j ∈ spokes Q) ↔ (j = i ∨ j = sh i 1 ∨ j = sh i 2 ∨ j = sh i 3)) := by
    have := hPQ (.inr j)
    rw [← hact]
    simp only [ind, fourMult] at this
    simp only [mem_spokes]
    split_ifs at this <;> simp_all
  have n1 : sh i 1 ∉ spokes P := by
    rw [mem_spokes, ← ind_eq_one]; omega
  have n2 : sh i 2 ∉ spokes P := by
    rw [mem_spokes, ← ind_eq_one]; omega
  have hne : i ≠ sh i 3 := fun hi ↦ by
    have := (sh_inj i (show 0 < n by omega) (show 3 < n by omega)).mp ((sh_zero i).trans hi)
    omega
  have hsub (j) (h : j ∈ spokes P) : j = i ∨ j = sh i 3 := by
    rcases (hj j).2.mp (.inl h) with h' | h' | h' | h'
    · exact .inl h'
    · exact absurd (h' ▸ h) n1
    · exact absurd (h' ▸ h) n2
    · exact .inr h'
  have hQe (j) : j ∈ spokes Q ↔
      (j = i ∨ j = sh i 1 ∨ j = sh i 2 ∨ j = sh i 3) ∧ j ∉ spokes P := by
    have := hj j
    tauto
  have d (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) : sh i a ≠ sh i b :=
    fun h ↦ hab ((sh_inj i ha hb).mp h)
  have d01 := d 0 1 (by omega) (by omega) (by omega)
  have d02 := d 0 2 (by omega) (by omega) (by omega)
  have d13 := d 1 3 (by omega) (by omega) (by omega)
  have d23 := d 2 3 (by omega) (by omega) (by omega)
  rw [sh_zero] at d01 d02
  rcases eq_singleton_of_odd hne hsub (spokes_odd hP hn) with ⟨h, -⟩ | ⟨h, -⟩
  · refine .inr (.inl ⟨i, h5, h, ?_⟩)
    ext j
    rw [hQe, h]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨by tauto, d01.symm⟩
      · exact ⟨by tauto, d02.symm⟩
      · exact ⟨by tauto, hne.symm⟩
  · refine .inr (.inr ⟨i, h5, h, ?_⟩)
    ext j
    rw [hQe, h]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (h' | h' | h')
      · exact ⟨by tauto, h' ▸ hne⟩
      · exact ⟨by tauto, h' ▸ d13⟩
      · exact ⟨by tauto, h' ▸ d23⟩

/-- A successful four-label trial. -/
theorem cover_of_four {π : Equiv.Perm (Fin n)} (hn : n % 2 = 1) (h5 : 5 ≤ n) {i s₁ s₂ : Fin n}
    {l₁ l₂ : ℕ} (h : Succeeds π (fourMult i s₁ l₁ s₂ l₂)) : ModelCover π := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_pair h.2
  have r1 := hPQ (.inl (false, sh i 1))
  simp only [fourMult, off_sh i (show 1 < n by omega)] at r1
  norm_num at r1
  have hQP (e) : ind Q e + ind P e = 2 - fourMult i s₁ l₁ s₂ l₂ e :=
    (Nat.add_comm _ _).trans (hPQ e)
  rcases Nat.eq_zero_or_pos (ind P (.inl (false, sh i 1))) with h0 | h0
  · exact modelCover_of_matchings (fourMult_le i s₁ l₁ s₂ l₂) h.1 hQ hP hQP
      (spokeForm_four hn h5 hQ hP hQP (by omega))
  · exact modelCover_of_matchings (fourMult_le i s₁ l₁ s₂ l₂) h.1 hP hQ hPQ
      (spokeForm_four hn h5 hP hQ hPQ (by omega))

/-- **Lemma 2.1**: a successful trial gives the cover with the two distinguished matchings. -/
theorem trialCoverStatement : TrialCoverStatement := by
  intro n π hn _ h
  by_contra hc
  exact h ⟨fun _ _ hℓ hℓn hs ↦ hc (cover_of_two hn hℓ hℓn hs),
    fun _ _ _ _ _ h5 _ hs ↦ hc (cover_of_four hn h5 hs)⟩

/-- Some trial succeeds. -/
theorem noAllFailStatement (hE : EndStatement) : NoAllFailStatement := fun n π hn h3 hA ↦
  hE n ⟨π, ⟨0, by omega⟩, true, true⟩ ⟨hn, h3, hA⟩

/-- **Theorem 1.2 for the model**, rims of odd length. -/
theorem modelOddStatement (hE : EndStatement) : ModelOddStatement := fun n π hn h3 ↦
  trialCoverStatement n π hn h3 (noAllFailStatement hE n π hn h3)

/-- Transport of a Berge–Fulkerson cover along an isomorphism. -/
theorem hasCover_of_iso {V₁ : Type*} {E₁ : Type*} {V₂ : Type*} {E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂} (f : EndpointIso G₁ G₂)
    (h : HasBergeFulkersonCover G₁) : HasBergeFulkersonCover G₂ := by
  obtain ⟨M, hM, hc⟩ := h
  refine ⟨fun k ↦ f.mapEdges (M k), fun k w ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := f.vertexEquiv.surjective w
    rw [f.degreeIn_mapEdges]
    exact hM k v
  · obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e
    simp only [f.mem_mapEdges]
    exact hc e

/-- **Theorem 1.1.** A loopless cubic graph with a 2-factor of two induced circuits has a
Berge–Fulkerson cover. -/
theorem displayStatement (hE : EndStatement) : DisplayStatement.{u, v} := by
  intro V E _ _ _ _ G D hCubic hl
  obtain ⟨n, π, f, hn, -⟩ := Bridge.bridgeStatement G D hCubic hl
  refine hasCover_of_iso f.symm ?_
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact modelEvenStatement n π h hn
  · obtain ⟨M, hM, hc, -⟩ := modelOddStatement hE n π h (by omega)
    exact ⟨M, hM, hc⟩

end Cover
end BergeFulkersonPermutation
end GraphPuzzles
