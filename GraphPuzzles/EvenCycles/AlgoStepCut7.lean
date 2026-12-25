module

public import GraphPuzzles.EvenCycles.AlgoStepCut6

@[expose] public section

/-!
# Lemma 3.1 step, part 7: pieces and the ring

* `Track.extend`: the paths `P_{i,1}, P_{i,2}` through `H_i` followed by the two tracks of the
  mark on the cut edge at `b_i` (paths `Q_{i,1}, Q_{i,2}`; `piece_twoTrack`);
* `flipFirst`: exchanging the two signs of the first digon of a chain (exchanges the parities
  of the two tracks when the digon is odd; `exists_orient`);
* `ring_track`: the concatenations `L₁`, `L₂` of the first and of the second paths of all
  pieces, with the remaining cycles, form an even-cycle decomposition (`hasECD_ring`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles

open scoped BigOperators

/-! ### Extending the two paths by a chain -/

theorem chainEnd_getLast (x : ℕ) :
    ∀ L : List (F₂ × F₂ × ℕ), chainEnd x L = (x :: chainTail L).getLast (List.cons_ne_nil _ _)
  | [] => rfl
  | (s, t, w) :: L => by
    rw [chainEnd, chainEnd_getLast w L]
    simp only [chainTail, List.map_cons]
    exact (List.getLast_cons (List.cons_ne_nil _ _)).symm

theorem Track.extend {R : SGraph ℕ} {A B : ℕ} {P₁ P₂ : List (ℕ × F₂)}
    {rest : List (List (ℕ × F₂))} (h : Track R A B P₁ P₂ rest) (L : List (F₂ × F₂ × ℕ))
    (hnd : (B :: chainTail L).Nodup) (hdis₁ : ∀ v ∈ chainTail L, v ∉ P₁.map Prod.fst)
    (hdis₂ : ∀ v ∈ chainTail L, v ∉ P₂.map Prod.fst) :
    Track (R + chainFrom B L) A (chainEnd B L) (P₁ ++ chainSteps B L)
      (P₂ ++ chainSteps B (chainSwap L)) rest := by
  obtain ⟨n1, n2, h1, h2, d1, d2, rs, hrs, hz, hR⟩ := h
  have hnd' : ∀ P : List (ℕ × F₂), (B :: P.map Prod.fst).Nodup →
      (∀ v ∈ chainTail L, v ∉ P.map Prod.fst) →
      (chainEnd B L :: (P ++ chainSteps B L).map Prod.fst).Nodup := by
    intro P hP hd
    rw [List.map_append, chainSteps_fst, chainEnd_getLast]
    have hN := List.dropLast_append_getLast (List.cons_ne_nil B (chainTail L))
    have hperm : ((B :: chainTail L).getLast (List.cons_ne_nil _ _) ::
        (P.map Prod.fst ++ (B :: chainTail L).dropLast)).Perm (P.map Prod.fst ++ (B :: chainTail L)) := by
      have e : P.map Prod.fst ++ (B :: chainTail L) = P.map Prod.fst ++ ((B :: chainTail L).dropLast ++
          [(B :: chainTail L).getLast (List.cons_ne_nil _ _)]) := by rw [hN]
      rw [e, ← List.append_assoc]
      exact (List.perm_append_singleton _ _).symm
    refine hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨(List.nodup_cons.mp hP).2, hnd, ?_⟩)
    intro v hv v' hv' e
    subst e
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact (List.nodup_cons.mp hP).1 hv
    · exact hd v hv' hv
  refine ⟨by simp [n1], by simp [n2], ?_, ?_, ?_, ?_, rs, hrs, hz, ?_⟩
  · rw [firstOr_append, firstOr_of_ne_nil n1 _ B, h1]
  · rw [firstOr_append, firstOr_of_ne_nil n2 _ B, h2]
  · exact hnd' P₁ d1 hdis₁
  · have := hnd' P₂ d2 hdis₂
    rw [List.map_append, chainSteps_fst] at this ⊢
    rwa [chainTail_chainSwap]
  · have e1 : pathEdges (P₁ ++ chainSteps B L) (chainEnd B L) =
        pathEdges P₁ B ++ pathEdges (chainSteps B L) (chainEnd B L) := by
      rw [pathEdges_append, firstOr_chainSteps]
    have e2 : pathEdges (P₂ ++ chainSteps B (chainSwap L)) (chainEnd B L) =
        pathEdges P₂ B ++ pathEdges (chainSteps B (chainSwap L)) (chainEnd B L) := by
      rw [pathEdges_append]
      have := firstOr_chainSteps B (chainSwap L)
      rw [chainEnd_chainSwap] at this
      rw [this]
    rw [e1, e2, hR, ← chainSteps_edges B L]
    simp only [← Multiset.coe_add]
    abel

/-- Exchange the two signs of the first digon. -/
def flipFirst : List (F₂ × F₂ × ℕ) → List (F₂ × F₂ × ℕ)
  | [] => []
  | (s, t, w) :: L => (t, s, w) :: L

theorem chainFrom_flipFirst (x : ℕ) (L : List (F₂ × F₂ × ℕ)) :
    chainFrom x (flipFirst L) = chainFrom x L := by
  cases L with
  | nil => rfl
  | cons d L => obtain ⟨s, t, w⟩ := d; simp [flipFirst, digon_comm]

theorem chainTail_flipFirst (L : List (F₂ × F₂ × ℕ)) : chainTail (flipFirst L) = chainTail L := by
  cases L with
  | nil => rfl
  | cons d L => obtain ⟨s, t, w⟩ := d; rfl

theorem chainEnd_flipFirst (x : ℕ) (L : List (F₂ × F₂ × ℕ)) :
    chainEnd x (flipFirst L) = chainEnd x L := by
  cases L with
  | nil => rfl
  | cons d L => obtain ⟨s, t, w⟩ := d; rfl

theorem chainFirst_flipFirst {s t : F₂} {w : ℕ} {L : List (F₂ × F₂ × ℕ)} :
    chainFirst (flipFirst ((s, t, w) :: L)) = chainFirst ((s, t, w) :: L) + (s + t) := by
  simp only [flipFirst, chainFirst, List.map_cons, List.sum_cons]
  ring_nf
  have : (2 : F₂) = 0 := rfl
  rw [this]; ring

/-! ### The ring -/

section Ring

variable {m : ℕ} {A : ℕ → ℕ} {P : ℕ → List (ℕ × F₂)}

theorem pathEdges_flat (hd : ∀ k < m, P k ≠ [] ∧ firstOr (P k) (A (k + 1)) = A k) :
    ∀ j ≤ m, ((pathEdges ((List.range j).flatMap P) (A j) : List (SEdge ℕ)) : SGraph ℕ) =
      ∑ k ∈ Finset.range j, (pathEdges (P k) (A (k + 1)) : SGraph ℕ)
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.range_succ, List.flatMap_append, pathEdges_append, Finset.sum_range_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [(hd j (by omega)).2, ← Multiset.coe_add, pathEdges_flat hd j (by omega)]

theorem sum_snd_flat (j : ℕ) : (((List.range j).flatMap P).map Prod.snd).sum =
    ∑ k ∈ Finset.range j, ((P k).map Prod.snd).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

theorem length_flat (hne : ∀ k < m, P k ≠ []) : ∀ j ≤ m, j ≤ ((List.range j).flatMap P).length
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have := length_flat hne j (by omega)
    have h2 : 0 < (P j).length := List.length_pos_iff.mpr (hne j (by omega))
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

theorem firstOr_flat (hm : 1 ≤ m) (hd : ∀ k < m, P k ≠ [] ∧ firstOr (P k) (A (k + 1)) = A k)
    (z : ℕ) : firstOr ((List.range m).flatMap P) z = A 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  rw [List.range_succ_eq_map, List.flatMap_cons, firstOr_append]
  rw [firstOr_of_ne_nil (hd 0 (by omega)).1 _ (A 1), (hd 0 (by omega)).2]

end Ring

/-- **The ring** (`hasECD_ring`, explicit form). -/
theorem ring_track {m : ℕ} (hm : 2 ≤ m) (A : ℕ → ℕ) (R : ℕ → SGraph ℕ)
    (P₁ P₂ : ℕ → List (ℕ × F₂)) (rest : ℕ → List (List (ℕ × F₂)))
    (hT : ∀ k < m, Track (R k) (A k) (A (k + 1)) (P₁ k) (P₂ k) (rest k))
    (hA : ∀ i < m, ∀ j < m, A i = A j → i = j) (hwrap : A m = A 0)
    (hsite : ∀ j < m, ∀ v, VMem v (R j) → v = A j ∨ v = A (j + 1) ∨
      ((∀ l < m, l ≠ j → ¬ VMem v (R l)) ∧ ∀ i < m, v ≠ A i))
    (ht : ∑ k ∈ Finset.range m, ((P₁ k).map Prod.snd).sum = 0)
    (ht' : ∑ k ∈ Finset.range m, ((P₂ k).map Prod.snd).sum = 0) :
    ∃ cs : List (SCycle ℕ), cs.map SCycle.steps =
      ((List.range m).flatMap P₁) :: ((List.range m).flatMap P₂) :: (List.range m).flatMap rest ∧
      IsECD (∑ k ∈ Finset.range m, R k) cs := by
  -- one cycle from the paths `P k`
  have key : ∀ P : ℕ → List (ℕ × F₂),
      (∀ k < m, P k ≠ [] ∧ firstOr (P k) (A (k + 1)) = A k ∧ (A (k + 1) :: (P k).map Prod.fst).Nodup ∧
        ∀ v ∈ (P k).map Prod.fst, VMem v (R k)) →
      2 ≤ ((List.range m).flatMap P).length ∧ (((List.range m).flatMap P).map Prod.fst).Nodup ∧
        (cycEdges ((List.range m).flatMap P) : SGraph ℕ) =
          ∑ k ∈ Finset.range m, (pathEdges (P k) (A (k + 1)) : SGraph ℕ) := by
    intro P hP
    have hd : ∀ k < m, P k ≠ [] ∧ firstOr (P k) (A (k + 1)) = A k :=
      fun k hk => ⟨(hP k hk).1, (hP k hk).2.1⟩
    refine ⟨(length_flat (fun k hk => (hP k hk).1) m le_rfl).trans' hm, ?_, ?_⟩
    · rw [List.map_flatMap]
      refine List.nodup_flatMap.mpr ⟨fun k hk => ?_, ?_⟩
      · exact (List.nodup_cons.mp (hP k (List.mem_range.mp hk)).2.2.1).2
      · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
        intro k l hk hl hkl v hvk hvl
        have hk' := List.mem_range.mp hk
        have hl' := List.mem_range.mp hl
        have hRk := (hP k hk').2.2.2 v hvk
        have hRl := (hP l hl').2.2.2 v hvl
        have hvk1 : v ≠ A (k + 1) := fun e => (List.nodup_cons.mp (hP k hk').2.2.1).1 (e ▸ hvk)
        have hvl1 : v ≠ A (l + 1) := fun e => (List.nodup_cons.mp (hP l hl').2.2.1).1 (e ▸ hvl)
        rcases hsite k hk' v hRk with e | e | ⟨hx, -⟩
        · rcases hsite l hl' v hRl with e' | e' | ⟨-, hy⟩
          · exact hkl (hA k hk' l hl' (e.symm.trans e'))
          · exact hvl1 e'
          · exact hy k hk' e
        · exact hvk1 e
        · exact hx l hl' (Ne.symm hkl) hRl
    · rw [cycEdges_eq _ (A m), firstOr_flat (by omega) hd, ← hwrap]
      exact pathEdges_flat hd m le_rfl
  have hk₁ := key P₁ fun k hk => ⟨(hT k hk).ne₁, (hT k hk).hd₁, (hT k hk).nd₁,
    fun v hv => (hT k hk).verts₁ hv⟩
  have hk₂ := key P₂ fun k hk => ⟨(hT k hk).ne₂, (hT k hk).hd₂, (hT k hk).nd₂,
    fun v hv => (hT k hk).verts₂ hv⟩
  let c₁ : SCycle ℕ := ⟨_, hk₁.1, hk₁.2.1⟩
  let c₂ : SCycle ℕ := ⟨_, hk₂.1, hk₂.2.1⟩
  have hrs : ∀ k, ∃ rs : List (SCycle ℕ), k < m → (rs.map SCycle.steps = rest k ∧
      (∀ c ∈ rs, c.parity = 0) ∧ R k = (pathEdges (P₁ k) (A (k + 1)) : SGraph ℕ) +
        pathEdges (P₂ k) (A (k + 1)) + (rs.map SCycle.edges).sum) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨rs, h1, h2, h3⟩ := (hT k hk).cyc
      exact ⟨rs, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h => absurd h hk⟩
  choose rs hrs using hrs
  refine ⟨c₁ :: c₂ :: (List.range m).flatMap rs, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_flatMap, c₁, c₂]
    congr 2
    exact List.flatMap_congr fun k hk => (hrs k (List.mem_range.mp hk)).1
  · simp only [IsDecomp, List.map_cons, List.sum_cons]
    have hE₁ : c₁.edges = ∑ k ∈ Finset.range m, (pathEdges (P₁ k) (A (k + 1)) : SGraph ℕ) :=
      hk₁.2.2
    have hE₂ : c₂.edges = ∑ k ∈ Finset.range m, (pathEdges (P₂ k) (A (k + 1)) : SGraph ℕ) :=
      hk₂.2.2
    have hflat : ∀ j ≤ m, (((List.range j).flatMap rs).map SCycle.edges).sum =
        ∑ k ∈ Finset.range j, ((rs k).map SCycle.edges).sum := by
      intro j _
      induction j with
      | zero => simp
      | succ j ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
          ih (by omega), Finset.sum_range_succ]
        simp
    rw [hE₁, hE₂, hflat m le_rfl, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hrs k (Finset.mem_range.mp hk)).2.2, add_assoc]
  · intro c hc
    simp only [List.mem_cons, List.mem_flatMap, List.mem_range] at hc
    rcases hc with rfl | rfl | ⟨k, hk, hc⟩
    · show (((List.range m).flatMap P₁).map Prod.snd).sum = 0
      rw [sum_snd_flat]; exact ht
    · show (((List.range m).flatMap P₂).map Prod.snd).sum = 0
      rw [sum_snd_flat]; exact ht'
    · exact (hrs k hk).2.1 c hc

end GraphPuzzles.EvenCycles.Algo.StepCut
