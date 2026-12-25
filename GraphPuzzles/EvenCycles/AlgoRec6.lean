module

public import GraphPuzzles.EvenCycles.AlgoRec5

@[expose] public section

/-!
# Theorem 1.3: from cycles of the signed multigraph to cycles of `L(G)`

The solver returns cycles as step lists over the names of the vertices of `L(G)` (the edges of
`G`). Parallel edges of `L(G)` with the same sign are not distinguished there, so the output
is labelled: the edges of `L(G)` form a *pool* of entries `(3v + i, a, b, s)` (the code of the
edge `lEdgeC v i`, the names of its ends, its sign), and every edge of every cycle takes the
first unused entry with the same ends and sign (`labelAll`). Because the cycles decompose the
signed multigraph, which is the multiset of the pool entries, every edge finds an entry, and
every entry is used exactly once (`labelAll_spec`). The codes decode to edges of `L(G)` by
`codeL`, and the decoded sets are the circuits of a partition of `E(L(G))` into circuits of
`σ`-parity `0` (`labelled_decomposition`, with `exists_circuit` of `Bridge1`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles GraphPuzzles.EvenCycles LoopMultigraph Pres Timed

open scoped BigOperators

/-! ### The pool and the greedy labelling -/

/-- A pool entry: the code of an edge of `L(G)`, the names of its two ends, its sign. -/
abbrev PEnt := ℕ × ℕ × ℕ × F₂

/-- The signed edge of a pool entry. -/
def poolEdge (p : PEnt) : SEdge ℕ := (s(p.2.1, p.2.2.1), p.2.2.2)

/-- The three entries of the triangle of a record (in the order of `Pres.tri`). -/
def VR.pool (r : VR) : List PEnt :=
  [(3 * r.v, r.d1.nu, r.d2.nu, r.t0), (3 * r.v + 1, r.d0.nu, r.d2.nu, r.t1),
    (3 * r.v + 2, r.d0.nu, r.d1.nu, r.t2)]

/-- The pool of an instance. -/
def poolOf (I : Inst) : List PEnt := I.flatMap VR.pool

/-- Greedy labelling of a list of edges by entries of the pool; returns the entries used and
the rest of the pool. -/
def labelEdges : List PEnt → List (SEdge ℕ) → List PEnt × List PEnt
  | pool, [] => ([], pool)
  | pool, e :: es =>
    match pool.find? (fun p => decide (poolEdge p = e)) with
    | some p => ((p :: (labelEdges (pool.erase p) es).1), (labelEdges (pool.erase p) es).2)
    | none => labelEdges pool es

/-- Greedy labelling of all cycles. -/
def labelAll : List PEnt → List (List (ℕ × F₂)) → List (List PEnt) × List PEnt
  | pool, [] => ([], pool)
  | pool, l :: ls =>
    ((labelEdges pool (cycEdges l)).1 :: (labelAll (labelEdges pool (cycEdges l)).2 ls).1,
      (labelAll (labelEdges pool (cycEdges l)).2 ls).2)

theorem labelEdges_spec : ∀ (es : List (SEdge ℕ)) (pool : List PEnt),
    (es : Multiset (SEdge ℕ)) ≤ (pool.map poolEdge : Multiset (SEdge ℕ)) →
      (labelEdges pool es).1.map poolEdge = es ∧
        pool.Perm ((labelEdges pool es).1 ++ (labelEdges pool es).2)
  | [], pool, _ => by simp [labelEdges]
  | e :: es, pool, h => by
    have he : e ∈ pool.map poolEdge := by
      have := Multiset.mem_of_le h (a := e) (by simp)
      simpa using this
    obtain ⟨p₀, hp₀, hp₀e⟩ := List.mem_map.mp he
    cases hf : pool.find? (fun p => decide (poolEdge p = e)) with
    | none =>
      have := List.find?_eq_none.mp hf p₀ hp₀
      simp [hp₀e] at this
    | some p =>
      have hpe : poolEdge p = e := by simpa using List.find?_some hf
      have hp : p ∈ pool := List.mem_of_find?_eq_some hf
      have hperm : pool.Perm (p :: pool.erase p) := List.perm_cons_erase hp
      have hle : (es : Multiset (SEdge ℕ)) ≤ ((pool.erase p).map poolEdge : Multiset (SEdge ℕ)) := by
        have h1 : ((pool.map poolEdge : List (SEdge ℕ)) : Multiset (SEdge ℕ)) =
            e ::ₘ (((pool.erase p).map poolEdge : List (SEdge ℕ)) : Multiset (SEdge ℕ)) := by
          rw [← hpe, Multiset.cons_coe, ← List.map_cons]
          exact Multiset.coe_eq_coe.mpr (hperm.map poolEdge)
        rw [h1, ← Multiset.cons_coe] at h
        exact (Multiset.cons_le_cons_iff e).mp h
      obtain ⟨ih1, ih2⟩ := labelEdges_spec es (pool.erase p) hle
      simp only [labelEdges, hf, List.map_cons, hpe, ih1, List.cons_append, true_and]
      exact hperm.trans (List.Perm.cons p ih2)

theorem labelAll_spec : ∀ (ls : List (List (ℕ × F₂))) (pool : List PEnt),
    ((ls.map fun l => (cycEdges l : Multiset (SEdge ℕ))).sum) ≤
      (pool.map poolEdge : Multiset (SEdge ℕ)) →
      List.Forall₂ (fun ps l => ps.map poolEdge = cycEdges l) (labelAll pool ls).1 ls ∧
        pool.Perm ((labelAll pool ls).1.flatten ++ (labelAll pool ls).2)
  | [], pool, _ => by simp [labelAll]
  | l :: ls, pool, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have h1 : (cycEdges l : Multiset (SEdge ℕ)) ≤ (pool.map poolEdge : Multiset (SEdge ℕ)) :=
      le_trans (Multiset.le_add_right _ _) h
    obtain ⟨e1, p1⟩ := labelEdges_spec (cycEdges l) pool h1
    set r := labelEdges pool (cycEdges l)
    have h2 : (ls.map fun l => (cycEdges l : Multiset (SEdge ℕ))).sum ≤
        (r.2.map poolEdge : Multiset (SEdge ℕ)) := by
      have hc : (pool.map poolEdge : Multiset (SEdge ℕ)) =
          (cycEdges l : Multiset (SEdge ℕ)) + (r.2.map poolEdge : Multiset (SEdge ℕ)) := by
        rw [← e1, Multiset.coe_add, ← List.map_append]
        exact Multiset.coe_eq_coe.mpr (p1.map poolEdge)
      rw [hc] at h
      exact (add_le_add_iff_left _).mp h
    obtain ⟨f2, p2⟩ := labelAll_spec ls r.2 h2
    refine ⟨List.Forall₂.cons e1 f2, ?_⟩
    simp only [labelAll, List.flatten_cons, List.append_assoc]
    exact p1.trans (List.Perm.append_left _ p2)

/-! ### The pool of an instance without marks is its signed graph -/

theorem coe_pool_map (r : VR) :
    ((r.pool.map poolEdge : List (SEdge ℕ)) : Multiset (SEdge ℕ)) =
      (s(r.d1.nu, r.d2.nu), r.t0) ::ₘ (s(r.d0.nu, r.d2.nu), r.t1) ::ₘ
        (s(r.d0.nu, r.d1.nu), r.t2) ::ₘ 0 := rfl

/-- **The pool of an instance without marks is its signed graph.** -/
theorem pool_eq_HHI {I : Inst} (h : FrameOK I) (hmk : ∀ d, mkI I d = false) :
    (((poolOf I).map poolEdge : List (SEdge ℕ)) : Multiset (SEdge ℕ)) = HHI I := by
  unfold HHI HH
  rw [frameI_vs h, vsI, List.sum_toFinset _ h.nodup, List.map_map]
  unfold poolOf
  rw [List.map_flatMap]
  have : ∀ L : List VR, (∀ r ∈ L, r ∈ I) →
      (((L.flatMap fun r => r.pool.map poolEdge) : List (SEdge ℕ)) : Multiset (SEdge ℕ)) =
        (L.map (block (frameI I) (presI I) ∘ VR.v)).sum := by
    intro L hL
    induction L with
    | nil => rfl
    | cons r L ih =>
      have hr := hL r (by simp)
      rw [List.flatMap_cons, ← Multiset.coe_add, ih (fun r' hr' => hL r' (by simp [hr'])),
        List.map_cons, List.sum_cons, coe_pool_map]
      congr 1
      have hm0 : ∀ i : Fin 3, hm (frameI I) (presI I) (r.v, i) = 0 := fun i =>
        hm_of_not_mk _ (by rw [frameI_mkd h]; exact hmk _)
      rw [Function.comp_apply, block, hm0, hm0, hm0, add_zero, add_zero, add_zero, tri]
      simp only [presI, nuI_of_mem h.nodup hr, tauI_of_mem h.nodup hr, VR.dr_zero, VR.dr_one,
        VR.dr_two, VR.tau_zero, VR.tau_one, VR.tau_two]
  exact this I fun r hr => hr

/-! ### Decoding the codes -/

variable {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)

/-- **The edge of `L(G)` with code `c`**: `3v + i` is the edge at `v` opposite to slot `i`. -/
def codeL (c : ℕ) : Option (LEdge G) :=
  if h : c / 3 < n then some (lEdgeC G hcub ⟨c / 3, h⟩ ⟨c % 3, Nat.mod_lt _ (by decide)⟩) else none

/-- **Decoding an output cycle** (a list of codes) to a set of edges of `L(G)`. -/
noncomputable def decodeL (cs : List ℕ) : Finset (LEdge G) :=
  (cs.filterMap (codeL G hcub)).toFinset

theorem codeL_code (v : Fin n) (i : Fin 3) : codeL G hcub (3 * v + i) = some (lEdgeC G hcub v i) := by
  have h1 : (3 * (v : ℕ) + i) / 3 = v := by have := i.2; omega
  have h2 : (3 * (v : ℕ) + i) % 3 = i := by have := i.2; omega
  unfold codeL
  rw [dite_eq_left (by rw [h1]; exact v.2)]
  congr 2
  · exact Fin.ext h1
  · exact Fin.ext h2

/-- The entry of the initial instance for the edge `lEdgeC v i`. -/
def entC (sl : List F₂) (v : Fin n) (i : Fin 3) : PEnt :=
  (recC G hcub sl v).pool[i.1]'(by simp [VR.pool])

theorem poolOf_instC_eq (sl : List F₂) : poolOf (instC G hcub sl) =
    (List.finRange n).flatMap fun v => (List.finRange 3).map (entC G hcub sl v) := by
  simp only [poolOf, instC, List.flatMap_map]
  rfl

theorem entC_fst (sl : List F₂) (v : Fin n) (i : Fin 3) :
    (entC G hcub sl v i).1 = 3 * v + i := by
  fin_cases i <;> rfl

theorem entC_injective (sl : List F₂) {v w : Fin n} {i j : Fin 3}
    (h : entC G hcub sl v i = entC G hcub sl w j) : v = w ∧ i = j := by
  have h1 := congrArg Prod.fst h
  rw [entC_fst, entC_fst] at h1
  have := i.2; have := j.2
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem mem_poolOf_instC (sl : List F₂) {p : PEnt} (hp : p ∈ poolOf (instC G hcub sl)) :
    ∃ v i, p = entC G hcub sl v i := by
  rw [poolOf_instC_eq] at hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨v, i, rfl⟩ := hp
  exact ⟨v, i, rfl⟩

theorem entC_mem (sl : List F₂) (v : Fin n) (i : Fin 3) :
    entC G hcub sl v i ∈ poolOf (instC G hcub sl) := by
  rw [poolOf_instC_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨v, i, rfl⟩

theorem poolOf_instC_nodup (sl : List F₂) : (poolOf (instC G hcub sl)).Nodup := by
  rw [poolOf_instC_eq, List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange 3).map fun i j h => (entC_injective G hcub sl h).2, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
  intro a b _ _ hab
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_finRange, true_and]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact hab (entC_injective G hcub sl hj).1.symm

theorem emap_sEdgeOf_entC (σ : LEdge G → F₂) (v : Fin n) (i : Fin 3) :
    emap Fin.val (sEdgeOf (lineGraph G) σ (lEdgeC G hcub v i)) =
      poolEdge (entC G hcub (signList G hcub σ) v i) := by
  rw [emap_sEdgeOf_lEdgeC, ← getD_signList G hcub σ v i]
  fin_cases i
  · rfl
  · show (s(_, _), _) = (s(_, _), _)
    rw [Sym2.eq_swap]; rfl
  · rfl

end GraphPuzzles.EvenCycles.Algo
