module

public import GraphPuzzles.EvenCycles.AlgoRec3

@[expose] public section

/-!
# Step `cap` of Theorem 1.3: replacing one edge of a decomposition by a path

In §6 the graph is simplified by suppressing paths through vertices of degree two; once the
simplified graph is decomposed, every suppressed path is put back. In the existential proof
this restoration is `SCycle.replaceEdge` (Surgery.lean), applied to the cycle of the
decomposition that contains the new edge, exactly as in `HasECD.subdivide` (Transfer.lean, the
case of a path of length two). Here the restoration is written as a program on outputs
(`Out`, lists of step lists of cycles) and proved to agree with that surgery:

* `replWalk a b t P z l`: in the walk `l` ending at `z`, replace the first step whose edge is
  `(s(a, b), t)` by the `a`–`b` path `P`, or by the reversed path `revPath P b` if that step goes
  from `b` to `a`;
* `replCyc`: the same on a closed walk (the steps of a cycle);
* `replOut`: the same in the first cycle of an output that contains the edge.

`replWalk_spec` records the four invariants of one replacement (edges, first vertex, vertices,
parity), `replWalk_ne_none` that a walk through the edge is always changed. The main results are
`replOut_spec`: if the output comes from an even-cycle decomposition of
`(s(a, b), t) ::ₘ R` and `P` is an `a`–`b` path of sign `t` through new distinct vertices, then
`replOut` gives an even-cycle decomposition of `P + R`; and `replOut_size`: the output grows by
at most the length of `P`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles

open scoped BigOperators

/-! ### The programs -/

/-- Replace the first step of the walk `l` (which ends at `z`) whose edge is `(s(a,b), t)` by the
path `P` (from `a`, ending at `b`), or by `revPath P b` if that step goes from `b` to `a`. -/
def replWalk (a b : ℕ) (t : F₂) (P : List (ℕ × F₂)) (z : ℕ) :
    List (ℕ × F₂) → Option (List (ℕ × F₂))
  | [] => none
  | p :: rest =>
    if ((p.1 == a && firstOr rest z == b) || (p.1 == b && firstOr rest z == a)) && p.2 == t then
      some ((if p.1 == a then P else revPath P b) ++ rest)
    else (replWalk a b t P z rest).map (p :: ·)

/-- The same on a closed walk (a cycle given by its steps). -/
def replCyc (a b : ℕ) (t : F₂) (P : List (ℕ × F₂)) : List (ℕ × F₂) → Option (List (ℕ × F₂))
  | [] => none
  | p :: rest => replWalk a b t P p.1 (p :: rest)

/-- Replace the edge in the first cycle of `o` that contains it. -/
def replOut (a b : ℕ) (t : F₂) (P : List (ℕ × F₂)) : Out → Out
  | [] => []
  | l :: o => match replCyc a b t P l with
    | some l' => l' :: o
    | none => l :: replOut a b t P o

/-! ### One replacement in a walk -/

variable {a b : ℕ} {t : F₂} {P : List (ℕ × F₂)} {z : ℕ}

/-- The invariants of the replacement of the walk `l` by `l'` (both ending at `z`). -/
structure Repl (a b : ℕ) (t : F₂) (P : List (ℕ × F₂)) (z : ℕ) (l l' : List (ℕ × F₂)) :
    Prop where
  edges : (s(a, b), t) ::ₘ (pathEdges l' z : Multiset (SEdge ℕ)) =
    (pathEdges P b : Multiset (SEdge ℕ)) + (pathEdges l z : Multiset (SEdge ℕ))
  first : firstOr l' z = firstOr l z
  verts : (l'.map Prod.fst).Perm (l.map Prod.fst ++ (P.map Prod.fst).tail)
  par : (l'.map Prod.snd).sum + t = (P.map Prod.snd).sum + (l.map Prod.snd).sum

theorem firstOr_ne_nil {l : List (ℕ × F₂)} (hl : l ≠ []) (w w' : ℕ) :
    firstOr l w = firstOr l w' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons p l => rfl

/-- The found step goes from `a` to `b`: it is replaced by `P`. -/
theorem repl_fwd (hP : P ≠ []) (ha : firstOr P b = a) {p : ℕ × F₂} {rest : List (ℕ × F₂)}
    (h1 : p.1 = a) (h2 : firstOr rest z = b) (ht : p.2 = t) :
    Repl a b t P z (p :: rest) (P ++ rest) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pathEdges_append, pathEdges_cons p rest z, h1, h2, ht, ← Multiset.coe_add,
      ← Multiset.cons_coe, Multiset.add_cons]
  · rw [firstOr_append, firstOr_ne_nil hP _ b, ha, firstOr_cons, h1]
  · obtain ⟨p₀, P', rfl⟩ := List.exists_cons_of_ne_nil hP
    simp only [firstOr_cons] at ha
    simp only [List.map_append, List.map_cons, List.cons_append, List.tail_cons, ha, h1]
    exact List.Perm.cons _ List.perm_append_comm
  · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, ht]
    abel

/-- The found step goes from `b` to `a`: it is replaced by the reversed path. -/
theorem repl_bwd (hP : P ≠ []) (ha : firstOr P b = a) {p : ℕ × F₂} {rest : List (ℕ × F₂)}
    (h1 : p.1 = b) (h2 : firstOr rest z = a) (ht : p.2 = t) :
    Repl a b t P z (p :: rest) (revPath P b ++ rest) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pathEdges_append, pathEdges_cons, h1, h2, ht, Sym2.eq_swap]
    have hp := pathEdges_revPath_perm P b
    rw [ha] at hp
    rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons, Multiset.coe_eq_coe.mpr hp]
  · rw [firstOr_append, firstOr_revPath P b hP, firstOr_cons, h1]
  · have hv := revPath_verts_perm P b hP
    rw [List.map_append, List.map_cons, h1]
    refine (hv.append_right _).trans ?_
    simp only [List.cons_append]
    exact List.Perm.cons _ List.perm_append_comm
  · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, ht,
      map_snd_revPath_sum]
    abel

theorem replWalk_spec (hP : P ≠ []) (ha : firstOr P b = a) :
    ∀ {l l' : List (ℕ × F₂)}, replWalk a b t P z l = some l' → Repl a b t P z l l'
  | [], l', h => by simp [replWalk] at h
  | p :: rest, l', h => by
    simp only [replWalk] at h
    split_ifs at h with hc hpa
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc hpa
      obtain ⟨hc, ht⟩ := hc
      cases h
      have h2 : firstOr rest z = b := by
        rcases hc with ⟨-, h⟩ | ⟨h1, h⟩
        · exact h
        · rw [h, ← h1, hpa]
      exact repl_fwd hP ha hpa h2 ht
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc hpa
      obtain ⟨hc, ht⟩ := hc
      cases h
      have hc' : p.1 = b ∧ firstOr rest z = a := hc.resolve_left (fun h ↦ hpa h.1)
      exact repl_bwd hP ha hc'.1 hc'.2 ht
    · obtain ⟨l'', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := replWalk_spec hP ha h'
      refine ⟨?_, rfl, ?_, ?_⟩
      · rw [pathEdges_cons, pathEdges_cons, ih.first, ← Multiset.cons_coe,
          ← Multiset.cons_coe, Multiset.cons_swap, ih.edges, Multiset.add_cons]
      · simp only [List.map_cons, List.cons_append]
        exact List.Perm.cons _ ih.verts
      · simp only [List.map_cons, List.sum_cons]
        rw [add_assoc, ih.par]
        abel

theorem replWalk_length :
    ∀ {l l' : List (ℕ × F₂)}, replWalk a b t P z l = some l' →
      l'.length + 1 = l.length + P.length
  | [], l', h => by simp [replWalk] at h
  | p :: rest, l', h => by
    simp only [replWalk] at h
    split_ifs at h with hc hpa
    · cases h; simp; omega
    · cases h; simp [length_revPath]; omega
    · obtain ⟨l'', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := replWalk_length h'
      simp; omega

/-- A walk through the edge `(s(a, b), t)` is always changed. -/
theorem replWalk_ne_none :
    ∀ {l : List (ℕ × F₂)}, (s(a, b), t) ∈ pathEdges l z → replWalk a b t P z l ≠ none
  | [], h => by simp at h
  | p :: rest, h => by
    simp only [replWalk]
    split_ifs with hc hpa
    · simp
    · simp
    · rw [pathEdges_cons, List.mem_cons] at h
      rcases h with h | h
      · exfalso
        apply hc
        obtain ⟨hs, ht⟩ := Prod.mk.inj h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        refine ⟨?_, ht.symm⟩
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
      · intro hn
        exact replWalk_ne_none h (Option.map_eq_none_iff.mp hn)

/-! ### One replacement in a cycle -/

theorem replCyc_length {l l' : List (ℕ × F₂)} (h : replCyc a b t P l = some l') :
    l'.length ≤ l.length + P.length := by
  cases l with
  | nil => simp [replCyc] at h
  | cons p rest =>
    have := replWalk_length (show replWalk a b t P p.1 (p :: rest) = some l' from h)
    omega

theorem replCyc_ne_none {c : SCycle ℕ} (hx : (s(a, b), t) ∈ c.edges) :
    replCyc a b t P c.steps ≠ none := by
  obtain ⟨l, h2, hnd⟩ := c
  cases l with
  | nil => simp at h2
  | cons p rest =>
    rw [SCycle.mem_edges_iff] at hx
    exact replWalk_ne_none (z := p.1) hx

/-- The new cycle of a replacement in the cycle `c`. -/
theorem replCyc_cycle (hP : P ≠ []) (ha : firstOr P b = a)
    (hnd : (P.map Prod.fst).tail.Nodup) {c : SCycle ℕ}
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, v ∉ c.verts) {l' : List (ℕ × F₂)}
    (h : replCyc a b t P c.steps = some l') :
    ∃ c' : SCycle ℕ, c'.steps = l' ∧
      (s(a, b), t) ::ₘ c'.edges = (pathEdges P b : Multiset (SEdge ℕ)) + c.edges ∧
      c'.parity + t = (P.map Prod.snd).sum + c.parity := by
  obtain ⟨l, h2, hndc⟩ := c
  cases l with
  | nil => simp at h2
  | cons p rest =>
    have hR := replWalk_spec hP ha (show replWalk a b t P p.1 (p :: rest) = some l' from h)
    have hlen := hR.verts.length_eq
    simp only [List.length_map, List.length_append] at hlen
    have hnd' : (l'.map Prod.fst).Nodup := by
      refine hR.verts.nodup_iff.mpr (List.nodup_append.mpr ⟨hndc, hnd, ?_⟩)
      intro u hu w hw huw
      subst huw
      exact hfresh u hw hu
    refine ⟨⟨l', by simp at h2 ⊢; omega, hnd'⟩, rfl, ?_, ?_⟩
    · simp only [SCycle.edges]
      rw [cycEdges_eq l' p.1, hR.first, firstOr_cons]
      exact hR.edges
    · exact hR.par

/-! ### One replacement in an output -/

theorem replOut_cycles (hP : P ≠ []) (ha : firstOr P b = a) (hnd : (P.map Prod.fst).tail.Nodup)
    (hsum : (P.map Prod.snd).sum = t) :
    ∀ {cs : List (SCycle ℕ)}, (s(a, b), t) ∈ (cs.map SCycle.edges).sum →
      (∀ v ∈ (P.map Prod.fst).tail, ∀ c ∈ cs, v ∉ c.verts) →
      (∀ c ∈ cs, c.parity = 0) →
      ∃ cs' : List (SCycle ℕ), cs'.map SCycle.steps = replOut a b t P (cs.map SCycle.steps) ∧
        (s(a, b), t) ::ₘ (cs'.map SCycle.edges).sum =
          (pathEdges P b : Multiset (SEdge ℕ)) + (cs.map SCycle.edges).sum ∧
        ∀ c ∈ cs', c.parity = 0
  | [], hx, _, _ => by simp at hx
  | c :: cs, hx, hfresh, hpar => by
    simp only [List.map_cons, replOut]
    cases h : replCyc a b t P c.steps with
    | some l' =>
      obtain ⟨c', hst, he, hp⟩ :=
        replCyc_cycle hP ha hnd (fun v hv ↦ hfresh v hv c List.mem_cons_self) h
      refine ⟨c' :: cs, by simp [hst], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [← Multiset.cons_add, he, add_assoc]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · rw [hpar c List.mem_cons_self, add_zero, hsum] at hp
          exact add_right_cancel (hp.trans (zero_add t).symm)
        · exact hpar d (List.mem_cons_of_mem _ hd)
    | none =>
      have hxc : (s(a, b), t) ∉ c.edges := fun hm ↦ replCyc_ne_none hm h
      simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hx
      have hx' := hx.resolve_left hxc
      obtain ⟨cs', hst, he, hp⟩ := replOut_cycles hP ha hnd hsum hx'
        (fun v hv d hd ↦ hfresh v hv d (List.mem_cons_of_mem _ hd))
        (fun d hd ↦ hpar d (List.mem_cons_of_mem _ hd))
      refine ⟨c :: cs', by simp [hst], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [← Multiset.add_cons, he]
        abel
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hpar d List.mem_cons_self
        · exact hp d hd

/-! ### Main results -/

theorem replOut_spec {a b : ℕ} {t : F₂} {P : List (ℕ × F₂)} {R : SGraph ℕ}
    {cs : List (SCycle ℕ)} (h : IsECD ((s(a, b), t) ::ₘ R) cs) (hP : P ≠ [])
    (ha : firstOr P b = a) (hnd : (P.map Prod.fst).tail.Nodup)
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, ¬ VMem v ((s(a, b), t) ::ₘ R))
    (hpar : (P.map Prod.snd).sum = t) :
    ∃ cs' : List (SCycle ℕ), cs'.map SCycle.steps = replOut a b t P (cs.map SCycle.steps) ∧
      IsECD ((pathEdges P b : Multiset (SEdge ℕ)) + R) cs' := by
  have hx : (s(a, b), t) ∈ (cs.map SCycle.edges).sum := by
    rw [h.1]; exact Multiset.mem_cons_self _ _
  obtain ⟨cs', hst, he, hp⟩ := replOut_cycles hP ha hnd hpar hx
    (fun v hv c hc ↦ not_vmem_cycle h.1 hc (hfresh v hv)) h.2
  refine ⟨cs', hst, ?_, hp⟩
  have he' : (s(a, b), t) ::ₘ (cs'.map SCycle.edges).sum =
      (s(a, b), t) ::ₘ ((pathEdges P b : Multiset (SEdge ℕ)) + R) := by
    rw [he, h.1, Multiset.add_cons]
  exact Multiset.cons_inj_right _ |>.mp he'

theorem replOut_size (a b : ℕ) (t : F₂) (P : List (ℕ × F₂)) (o : Out) :
    ((replOut a b t P o).map List.length).sum ≤ (o.map List.length).sum + P.length := by
  induction o with
  | nil => simp [replOut]
  | cons l o ih =>
    simp only [replOut]
    cases h : replCyc a b t P l with
    | some l' =>
      have := replCyc_length h
      simp only [List.map_cons, List.sum_cons]
      omega
    | none =>
      simp only [List.map_cons, List.sum_cons]
      omega

end GraphPuzzles.EvenCycles.Algo.StepCap
