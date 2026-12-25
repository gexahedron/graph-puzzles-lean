module

public import GraphPuzzles.EvenCycles.Bridge1
public import GraphPuzzles.EvenCycles.Chains
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Subdividing an even-cycle decomposition

If `(K, σ)` has an even-cycle decomposition with `σ x = ℓ x mod 2`, then the subdivision of
`K` in which `x` becomes a path of length `ℓ x` has an even-cycle decomposition with all signs
`1`: each edge is replaced by a path through new vertices (paper, §2, the subdivision `H'`
with `σ_{H'}`), using `HasECD.subdivide` once for every new vertex.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open GraphPuzzles LoopMultigraph

open scoped BigOperators

section Path

variable {α : Type*} [DecidableEq α]

/-- **Subdividing an edge into a path** of edges of sign `1` through new vertices. -/
theorem HasECD.subdivPath : ∀ (ps : List α) (a b : α) (H : SGraph α), ps.Nodup →
    (∀ p ∈ ps, ¬ VMem p H ∧ p ≠ a ∧ p ≠ b) →
    HasECD ((s(a, b), ((ps.length : F₂) + 1)) ::ₘ H) →
    HasECD ((pathEdges ((a, 1) :: ps.map fun p ↦ (p, 1)) b : SGraph α) + H)
  | [], a, b, H, _, _, h => by simpa using h
  | p :: ps, a, b, H, hnd, hfr, h => by
    obtain ⟨hpH, hpa, hpb⟩ := hfr p List.mem_cons_self
    have h' : HasECD ((s(a, b), (1 : F₂) + ((ps.length : F₂) + 1)) ::ₘ H) := by
      convert h using 3
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      abel
    have h2 := HasECD.subdivide h' hpH hpa hpb
    rw [Multiset.cons_swap] at h2
    have hIH := HasECD.subdivPath ps p b ((s(a, p), 1) ::ₘ H) (List.nodup_cons.mp hnd).2
      (fun q hq ↦ by
        obtain ⟨hqH, hqa, hqb⟩ := hfr q (List.mem_cons_of_mem _ hq)
        have hqp : q ≠ p := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hq)
        refine ⟨?_, hqp, hqb⟩
        rw [vmem_cons]
        rintro (h | h)
        · rcases Sym2.mem_iff.mp h with h | h
          · exact hqa h
          · exact hqp h
        · exact hqH h) h2
    convert hIH using 1
    simp only [List.map_cons, pathEdges_cons, firstOr_cons, ← Multiset.cons_coe]
    rw [Multiset.cons_add, Multiset.add_cons]

end Path

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]
variable (K : LoopMultigraph W X) (ℓ : X → ℕ)

theorem subVert_zero (x : X) : subVert K ℓ x 0 = Sum.inl (K.endAt x 0) := by
  simp [subVert]

theorem subVert_top (x : X) (h : 1 ≤ ℓ x) : subVert K ℓ x (ℓ x) = Sum.inl (K.endAt x 1) := by
  simp [subVert, show ℓ x ≠ 0 by omega]

theorem subVert_mid (x : X) {k : ℕ} (h0 : k ≠ 0) (h : k < ℓ x) :
    subVert K ℓ x k = Sum.inr ⟨x, ⟨k - 1, by omega⟩⟩ := by
  simp [subVert, h0, h]

theorem subVert_cases (x : X) (k : ℕ) :
    (∃ w, subVert K ℓ x k = Sum.inl w) ∨ ∃ j, subVert K ℓ x k = Sum.inr ⟨x, j⟩ := by
  unfold subVert
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- The edges of the path that replaces `x`. -/
def pathMS (x : X) : SGraph (SubVert W ℓ) :=
  (Multiset.range (ℓ x)).map fun k ↦ (s(subVert K ℓ x k, subVert K ℓ x (k + 1)), (1 : F₂))

theorem Multiset.map_eq_sum_singleton {α β : Type*} (s : Multiset α) (f : α → β) :
    s.map f = (s.map fun a ↦ ({f a} : Multiset β)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]; rfl

theorem sgOf_subdivide :
    sgOf (subdivide K ℓ) (fun _ ↦ 1) = ∑ x, pathMS K ℓ x := by
  unfold sgOf
  rw [Multiset.map_eq_sum_singleton, ← Finset.sum_eq_multiset_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  show ∑ i : Fin (ℓ x), ({(s(subVert K ℓ x i, subVert K ℓ x (i + 1)), (1 : F₂))} : SGraph _) = _
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ({(s(subVert K ℓ x k, subVert K ℓ x (k + 1)), (1 : F₂))} :
    SGraph _)) (ℓ x)]
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, pathMS]
  exact (Multiset.map_eq_sum_singleton _ _).symm

theorem pathEdges_range' (f : ℕ → SubVert W ℓ) :
    ∀ (m n : ℕ), pathEdges ((List.range' m n).map fun k ↦ (f k, (1 : F₂))) (f (m + n)) =
      (List.range' m n).map fun k ↦ (s(f k, f (k + 1)), (1 : F₂))
  | _, 0 => rfl
  | m, n + 1 => by
    rw [List.range'_succ, List.map_cons, List.map_cons, pathEdges_cons,
      show m + (n + 1) = (m + 1) + n by omega, pathEdges_range' f (m + 1) n]
    congr 2
    cases n with
    | zero => rfl
    | succ n => rfl

theorem pathMS_eq (x : X) (h : 1 ≤ ℓ x) :
    pathMS K ℓ x = (pathEdges ((Sum.inl (K.endAt x 0), 1) ::
      ((List.range' 1 (ℓ x - 1)).map (subVert K ℓ x)).map fun p ↦ (p, 1))
      (Sum.inl (K.endAt x 1)) : SGraph _) := by
  have e1 := pathEdges_range' ℓ (subVert K ℓ x) 0 (ℓ x)
  rw [zero_add, subVert_top K ℓ x h] at e1
  have e2 : (List.range' 0 (ℓ x)).map (fun k ↦ (subVert K ℓ x k, (1 : F₂))) =
      (Sum.inl (K.endAt x 0), 1) ::
        ((List.range' 1 (ℓ x - 1)).map (subVert K ℓ x)).map fun p ↦ (p, 1) := by
    obtain ⟨m, hm⟩ : ∃ m, ℓ x = m + 1 := ⟨ℓ x - 1, by omega⟩
    rw [hm, List.range'_succ, List.map_cons, subVert_zero, List.map_map]
    simp
  rw [← e2, e1, pathMS, ← List.range_eq_range', Multiset.range]
  rfl

/-- The graph in which the edges of `S` are subdivided. -/
def partSub (σ : X → F₂) (S : Finset X) : SGraph (SubVert W ℓ) :=
  ∑ x ∈ S, pathMS K ℓ x + ∑ x ∈ Sᶜ, {(s(Sum.inl (K.endAt x 0), Sum.inl (K.endAt x 1)), σ x)}

theorem vmem_pathMS {y : X} {v : SubVert W ℓ} (h : VMem v (pathMS K ℓ y)) :
    (∃ w, v = Sum.inl w) ∨ ∃ j, v = Sum.inr ⟨y, j⟩ := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp he
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · rcases subVert_cases K ℓ y k with ⟨w, hw⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr ⟨j, hj⟩
  · rcases subVert_cases K ℓ y (k + 1) with ⟨w, hw⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr ⟨j, hj⟩

/-- The rest of the graph when the edge `x` is the next one to be subdivided. -/
def restSub (σ : X → F₂) (x : X) (S : Finset X) : SGraph (SubVert W ℓ) :=
  ∑ y ∈ S, pathMS K ℓ y +
    ∑ y ∈ (insert x S)ᶜ, {(s(Sum.inl (K.endAt y 0), Sum.inl (K.endAt y 1)), σ y)}

theorem partSub_eq_cons (σ : X → F₂) {x : X} {S : Finset X} (hx : x ∉ S) :
    partSub K ℓ σ S =
      (s(Sum.inl (K.endAt x 0), Sum.inl (K.endAt x 1)), σ x) ::ₘ restSub K ℓ σ x S := by
  have hc : (insert x S)ᶜ = Sᶜ.erase x := by
    ext y; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [partSub, restSub, hc, ← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hx)]
  simp only [← Multiset.singleton_add]
  abel

theorem partSub_insert (σ : X → F₂) {x : X} {S : Finset X} (hx : x ∉ S) :
    partSub K ℓ σ (insert x S) = pathMS K ℓ x + restSub K ℓ σ x S := by
  rw [partSub, restSub, Finset.sum_insert hx]
  abel

/-- The new vertices on `x` do not occur in the rest of the graph. -/
theorem not_vmem_restSub (σ : X → F₂) {x : X} {S : Finset X} (hx : x ∉ S)
    (j : Fin (ℓ x - 1)) : ¬ VMem (Sum.inr ⟨x, j⟩) (restSub K ℓ σ x S) := by
  rw [restSub, vmem_add]
  rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
  · obtain ⟨y, hy, hey⟩ := Multiset.mem_sum.mp he
    rcases vmem_pathMS K ℓ ⟨e, hey, hv⟩ with ⟨w, hw⟩ | ⟨j', hj⟩
    · simp at hw
    · simp only [Sum.inr.injEq, Sigma.mk.injEq] at hj
      exact hx (hj.1 ▸ hy)
  · obtain ⟨y, -, hey⟩ := Multiset.mem_sum.mp he
    rw [Multiset.mem_singleton] at hey
    subst hey
    rcases Sym2.mem_iff.mp hv with h | h <;> simp at h

theorem hasECD_partSub (hℓ : ∀ x, 1 ≤ ℓ x)
    (h : HasECD (partSub K ℓ (fun x ↦ (ℓ x : F₂)) ∅)) :
    ∀ S, HasECD (partSub K ℓ (fun x ↦ (ℓ x : F₂)) S) := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact h
  | insert x S hx ih =>
    rw [partSub_eq_cons K ℓ _ hx] at ih
    rw [partSub_insert K ℓ _ hx, pathMS_eq K ℓ x (hℓ x)]
    refine HasECD.subdivPath _ _ _ _ ?_ ?_ ?_
    · refine List.Nodup.map_on ?_ List.nodup_range'
      intro i hi j hj hij
      simp only [List.mem_range'] at hi hj
      rw [subVert_mid K ℓ x (by omega) (by omega), subVert_mid K ℓ x (by omega) (by omega)] at hij
      simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq, true_and] at hij
      omega
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      simp only [List.mem_range'] at hk
      rw [subVert_mid K ℓ x (by omega) (by omega)]
      exact ⟨not_vmem_restSub K ℓ _ hx _, by simp, by simp⟩
    · convert ih using 3
      simp only [List.length_map, List.length_range']
      obtain ⟨m, hm⟩ : ∃ m, ℓ x = m + 1 := ⟨ℓ x - 1, by have := hℓ x; omega⟩
      rw [hm, Nat.add_sub_cancel]
      push_cast
      rfl

/-- **Subdividing an even-cycle decomposition.** -/
theorem hasECD_subdivide (hℓ : ∀ x, 1 ≤ ℓ x) (h : HasECD (sgOf K fun x ↦ (ℓ x : F₂))) :
    HasECD (sgOf (subdivide K ℓ) fun _ ↦ 1) := by
  obtain ⟨cs, hcs⟩ := h
  have h0 := hcs.map (Sum.inl : W → SubVert W ℓ) (fun _ _ ↦ Sum.inl_injective.injOn)
  have e0 : (sgOf K fun x ↦ (ℓ x : F₂)).map (emap Sum.inl) =
      partSub K ℓ (fun x ↦ (ℓ x : F₂)) ∅ := by
    rw [partSub, Finset.sum_empty, zero_add, Finset.compl_empty, sgOf,
      Multiset.map_map, Finset.sum_eq_multiset_sum, Multiset.map_eq_sum_singleton]
    rfl
  rw [e0] at h0
  have := hasECD_partSub K ℓ hℓ h0 Finset.univ
  rw [partSub, Finset.compl_univ, Finset.sum_empty, add_zero, ← sgOf_subdivide] at this
  exact this

/-- The subdivision of a loopless multigraph is loopless. -/
theorem subdivide_loopless (hloop : ∀ x, K.endAt x 0 ≠ K.endAt x 1) (hℓ : ∀ x, 1 ≤ ℓ x)
    (e : Σ x : X, Fin (ℓ x)) : (subdivide K ℓ).endAt e 0 ≠ (subdivide K ℓ).endAt e 1 := by
  obtain ⟨x, j, hj⟩ := e
  show subVert K ℓ x j ≠ subVert K ℓ x (j + 1)
  by_cases h0 : j = 0
  · subst h0
    rw [subVert_zero]
    by_cases h1 : 1 < ℓ x
    · rw [subVert_mid K ℓ x (by omega) h1]; simp
    · rw [show (0 : ℕ) + 1 = ℓ x by omega, subVert_top K ℓ x (hℓ x)]
      simpa using hloop x
  · rw [subVert_mid K ℓ x h0 hj]
    by_cases h1 : j + 1 < ℓ x
    · rw [subVert_mid K ℓ x (by omega) h1]
      simp only [ne_eq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq, true_and]
      omega
    · rw [show j + 1 = ℓ x by omega, subVert_top K ℓ x (hℓ x)]; simp

end GraphPuzzles.EvenCycles
