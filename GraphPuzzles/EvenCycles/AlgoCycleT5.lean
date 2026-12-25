module

public import GraphPuzzles.EvenCycles.AlgoCycleT4

@[expose] public section

/-!
# Lemma 7.1, timed layer 5: the two input encodings

* `tindCycNamesT vl` — frames with named vertices (records `(v, u₀, u₁, u₂)`), for the
  recursion of Theorem 1.3: `indCycNamesT_spec`.
* `tindCycEdgesT n es` — multigraphs `K : LoopMultigraph (Fin n) (Fin m)` given by
  `es = encode K`: `indCycEdgesT_spec`, with the hypotheses of the paper stated on `K`
  (no parallel edges, `(toFG K hloop).IsThreeEdgeConnected` as in Lemma 7.2).
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed GraphPuzzles.EvenCycles Frame GraphPuzzles.LoopMultigraph

/-! ### Named vertices -/

/-- `namesOf`, timed. -/
def tnamesOf (vl : List (ℕ × ℕ × ℕ × ℕ)) : Timed (List ℕ) := tmap (fun r => pure r.1) vl

/-- `recAdj`, timed. -/
def trecAdj (nm : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Timed ℕ := do
  let i0 ← tidxOf nm r.2.1
  let i1 ← tidxOf nm r.2.2.1
  let i2 ← tidxOf nm r.2.2.2
  let x0 ← tsingle i0
  let x1 ← tsingle i1
  let x2 ← tsingle i2
  let y ← tor x0 x1
  tor y x2

/-- **The algorithm of Lemma 7.1 on a frame with named vertices**, timed. -/
def tindCycNamesT (vl : List (ℕ × ℕ × ℕ × ℕ)) : Timed (List ℕ) := do
  let nm ← tnamesOf vl
  let adj ← tmap (trecAdj nm) vl
  let L ← tlength vl
  let c ← tindCycT L adj
  tmap (fun k => tget nm k 0) c

@[simp] theorem val_tnamesOf (vl : List (ℕ × ℕ × ℕ × ℕ)) : (tnamesOf vl).val = namesOf vl := by
  simp [tnamesOf, namesOf]

@[simp] theorem val_trecAdj (nm : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) : (trecAdj nm r).val = recAdj nm r :=
  rfl

@[simp] theorem val_tindCycNamesT (vl : List (ℕ × ℕ × ℕ × ℕ)) :
    (tindCycNamesT vl).val = indCycNamesV vl := by
  simp only [tindCycNamesT, val_bind, val_tnamesOf, val_tmap, val_trecAdj, val_tlength,
    val_tindCycT, val_tget, indCycNamesV, namesAdj]

theorem cost_tnamesOf (vl : List (ℕ × ℕ × ℕ × ℕ)) : (tnamesOf vl).cost ≤ vl.length := by
  have := cost_tmap_le (fun r : ℕ × ℕ × ℕ × ℕ => (pure r.1 : Timed ℕ)) 0 vl (fun _ _ => le_rfl)
  simpa [tnamesOf] using this

theorem cost_trecAdj (nm : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) :
    (trecAdj nm r).cost ≤ 10 * (nm.length + 1) := by
  have i0 := List.idxOf_le_length (a := r.2.1) (l := nm)
  have i1 := List.idxOf_le_length (a := r.2.2.1) (l := nm)
  have i2 := List.idxOf_le_length (a := r.2.2.2) (l := nm)
  have b0 := bitLen_le (single_up i0)
  have b1 := bitLen_le (single_up i1)
  have b2 := bitLen_le (single_up i2)
  have b3 := bitLen_le (or_up (single_up i0) (single_up i1))
  simp only [trecAdj, cost_bind, cost_tidxOf, val_tidxOf, cost_tsingle, val_tsingle, cost_tor,
    val_tor]
  omega

/-- **Lemma 7.1 for a frame with named vertices.** If `vl` lists the vertices of a simple
`3`-edge-connected cubic frame `F` on `ℕ` with at least two vertices, each with the names of
its three neighbours (`NamesEnc F vl`), then `tindCycNamesT vl` outputs the names of the
vertices of an induced cycle `C` (without repetitions) such that `G - V(C)` is connected
and has no three pairwise disjoint sides, in at most `900 (|V(G)| + 1)⁶` steps. -/
theorem indCycNamesT_spec {F : Frame ℕ} {vl : List (ℕ × ℕ × ℕ × ℕ)} (he : NamesEnc F vl)
    (hcub : F.Cubic) (hs : F.Simple) (h3 : F.ThreeEC) (hn : 2 ≤ F.vs.card) :
    F.Concl51 (tindCycNamesT vl).val.toFinset ∧ (tindCycNamesT vl).val.Nodup ∧
      (tindCycNamesT vl).cost ≤ 900 * (vl.length + 1) ^ 6 := by
  classical
  have hlen : (namesOf vl).length = vl.length := List.length_map _
  have hcard : F.vs.card = vl.length := by
    rw [← hlen, ← List.toFinset_card_of_nodup he.nodup]
    congr 1; ext v; rw [List.mem_toFinset, he.vs]
  obtain ⟨F', hI, hA⟩ := names_push he hcub
  obtain ⟨-, hnd, hlt, hcost⟩ := indCycT_spec hA (hI.simple hs) (hI.threeEC hcub h3) (by omega)
  rw [val_tindCycT] at hnd hlt
  refine ⟨by rw [val_tindCycNamesT]; exact indCycNamesV_spec he hcub hs h3 hn, ?_, ?_⟩
  · rw [val_tindCycNamesT]
    unfold indCycNamesV
    refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hxy
    have hx' := hlt x hx
    have hy' := hlt y hy
    rw [getD_of_lt (by rw [hlen]; exact hx'), getD_of_lt (by rw [hlen]; exact hy')] at hxy
    exact (List.Nodup.getElem_inj_iff he.nodup).mp hxy
  · have hcl : (indCycV vl.length (namesAdj vl)).length ≤ vl.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      calc _ ≤ (Finset.range vl.length).card :=
            Finset.card_le_card fun y hy => Finset.mem_range.mpr (hlt y (List.mem_toFinset.mp hy))
        _ = vl.length := Finset.card_range _
    simp only [tindCycNamesT, cost_bind, val_tnamesOf, cost_tlength, val_tlength, val_tmap,
      val_trecAdj]
    have c1 := cost_tnamesOf vl
    have c2 := cost_tmap_le (trecAdj (namesOf vl)) (10 * (vl.length + 1)) vl
      (fun r _ => by have := cost_trecAdj (namesOf vl) r; rwa [hlen] at this)
    have c3 : (tindCycT vl.length (List.map (fun a => recAdj (namesOf vl) a) vl)).cost ≤
        860 * (vl.length + 1) ^ 6 := hcost
    have hcl' : (tindCycT vl.length (List.map (fun a => recAdj (namesOf vl) a) vl)).val.length ≤
        vl.length := by rw [val_tindCycT]; exact hcl
    have c4 := cost_tmap_le (fun k => tget (namesOf vl) k 0) (vl.length + 1)
      (tindCycT vl.length (List.map (fun a => recAdj (namesOf vl) a) vl)).val
      (fun k _ => by simp [hlen])
    have d1 : vl.length * (10 * (vl.length + 1) + 1) ≤ 11 * (vl.length + 1) ^ 2 := by nlinarith
    have d2 : (tindCycT vl.length (List.map (fun a => recAdj (namesOf vl) a) vl)).val.length *
        (vl.length + 1 + 1) ≤ 2 * (vl.length + 1) ^ 2 := by nlinarith
    have d3 : (vl.length + 1) ^ 2 ≤ (vl.length + 1) ^ 6 := pw_le (by omega) (by omega)
    have d4 : vl.length + 1 ≤ (vl.length + 1) ^ 2 := by nlinarith
    omega

/-! ### Multigraphs -/

/-- `edgeStep`, timed. -/
def tedgeStep (k acc : ℕ) (e : ℕ × ℕ) : Timed ℕ :=
  if e.1 = k then do
    let x ← tsingle e.2
    tor acc x
  else if e.2 = k then do
    let x ← tsingle e.1
    tor acc x
  else pure acc

/-- One adjacency vector. -/
def tedgeRow (es : List (ℕ × ℕ)) (k : ℕ) : Timed ℕ := tfold (tedgeStep k) 0 es

/-- `edgesAdj`, timed. -/
def tedgesAdj (n : ℕ) (es : List (ℕ × ℕ)) : Timed (List ℕ) := do
  let ks ← trange n
  tmap (tedgeRow es) ks

/-- **The algorithm of Lemma 7.1 on an encoded multigraph**, timed. -/
def tindCycEdgesT (n : ℕ) (es : List (ℕ × ℕ)) : Timed (List ℕ) := do
  let adj ← tedgesAdj n es
  tindCycT n adj

@[simp] theorem val_tedgeStep (k acc : ℕ) (e : ℕ × ℕ) : (tedgeStep k acc e).val = edgeStep k acc e := by
  unfold tedgeStep edgeStep; split_ifs <;> rfl

@[simp] theorem val_tedgesAdj (n : ℕ) (es : List (ℕ × ℕ)) : (tedgesAdj n es).val = edgesAdj n es := by
  simp only [tedgesAdj, tedgeRow, val_bind, val_trange, val_tmap, val_tfold, val_tedgeStep,
    edgesAdj]

@[simp] theorem val_tindCycEdgesT (n : ℕ) (es : List (ℕ × ℕ)) :
    (tindCycEdgesT n es).val = indCycEdgesV n es := by
  simp only [tindCycEdgesT, val_bind, val_tedgesAdj, val_tindCycT, indCycEdgesV]

theorem cost_tedgesAdj {n : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (tedgesAdj n es).cost ≤ 6 * (n + es.length + 1) ^ 3 := by
  set N := n + es.length + 1
  have hrow : ∀ k, (tedgeRow es k).cost ≤ es.length * (3 * (n + 1) + 1) := fun k =>
    cost_tfold_le (tedgeStep k) (fun acc => acc < 2 ^ (n + 1)) (3 * (n + 1)) es
      (fun acc h e he => by
        rw [val_tedgeStep]; unfold edgeStep
        split_ifs
        · exact or_up h (single_up (hes e he).2.le)
        · exact or_up h (single_up (hes e he).1.le)
        · exact h)
      (fun acc h e he => by
        have := hes e he
        unfold tedgeStep
        split_ifs
        · simp only [cost_bind, cost_tsingle, val_tsingle, cost_tor]
          have := bitLen_le h; have := bitLen_le (single_up (hes e he).2.le); omega
        · simp only [cost_bind, cost_tsingle, val_tsingle, cost_tor]
          have := bitLen_le h; have := bitLen_le (single_up (hes e he).1.le); omega
        · simp)
      0 (by positivity)
  unfold tedgesAdj
  simp only [cost_bind, cost_trange, val_trange]
  have c1 := cost_tmap_le (tedgeRow es) (es.length * (3 * (n + 1) + 1)) (List.range n)
    (fun k _ => hrow k)
  rw [List.length_range] at c1
  have h1 : es.length * (3 * (n + 1) + 1) ≤ 4 * N ^ 2 := by
    have : es.length ≤ N := by omega
    have : 3 * (n + 1) + 1 ≤ 4 * N := by omega
    nlinarith
  have h2 : n * (es.length * (3 * (n + 1) + 1) + 1) ≤ 5 * N ^ 3 := by
    have : n ≤ N := by omega
    have : 1 ≤ N ^ 2 := one_le_pw (by omega)
    have e : N ^ 3 = N * N ^ 2 := by ring
    nlinarith
  have h3 : n + 1 ≤ N ^ 3 := by
    have : n + 1 ≤ N := by omega
    have : 1 ≤ N ^ 2 := one_le_pw (by omega)
    have e : N ^ 3 = N * N ^ 2 := by ring
    nlinarith
  omega

/-- No two edges of `K` have the same ends. -/
def NoParallel {V E : Type*} [Fintype V] [Fintype E] (K : LoopMultigraph V E) : Prop :=
  ∀ e e', e ≠ e' → ¬ (K.endAt e 0 = K.endAt e' 0 ∧ K.endAt e 1 = K.endAt e' 1) ∧
    ¬ (K.endAt e 0 = K.endAt e' 1 ∧ K.endAt e 1 = K.endAt e' 0)

section Multi

variable {n m : ℕ} (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3)
  (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)

include hloop in
theorem frameOf_simple (hp : NoParallel K) : (frameOf K hcub hloop).Simple := by
  intro v _ i j hij heq
  simp only [frameOf_mate, dartOf_fst] at heq
  have hv1 := vertex_halfOf K hcub (v, i)
  have hv2 := vertex_halfOf K hcub (v, j)
  have hne : halfOf K hcub (v, i) ≠ halfOf K hcub (v, j) := fun h =>
    hij (congrArg Prod.snd (halfOf_injective K hcub h))
  generalize halfOf K hcub (v, i) = h1 at hv1 heq hne
  generalize halfOf K hcub (v, j) = h2 at hv2 heq hne
  obtain ⟨e, a⟩ := h1
  obtain ⟨e', b⟩ := h2
  simp only [vertex, flipH] at hv1 hv2 heq
  by_cases hee : e = e'
  · subst hee
    have hab : a ≠ b := fun h => hne (by rw [h])
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · exact hloop e (hv1.trans hv2.symm)
    · exact hloop e (hv2.trans hv1.symm)
    · exact hab rfl
  · obtain ⟨p1, p2⟩ := hp e e' hee
    fin_cases a <;> fin_cases b
    · exact p1 ⟨hv1.trans hv2.symm, heq⟩
    · exact p2 ⟨hv1.trans hv2.symm, heq⟩
    · exact p2 ⟨heq, hv1.trans hv2.symm⟩
    · exact p1 ⟨heq, hv1.trans hv2.symm⟩

theorem frameOf_threeEC (h3 : (toFG K hloop).IsThreeEdgeConnected) :
    (frameOf K hcub hloop).ThreeEC := by
  classical
  intro X _ hne hXv
  have hXu : X ≠ Finset.univ := hXv
  have hc := h3 X hne hXu
  let φ : Fin m → Dart (Fin n) := fun e =>
    dartOf K hcub (e, if K.endAt e 0 ∈ X then 0 else 1)
  refine hc.trans (Finset.card_le_card_of_injOn φ ?_ ?_)
  · intro e he
    have he' : (K.endAt e 0 ∈ X) ≠ (K.endAt e 1 ∈ X) := by
      rw [Finset.mem_coe, CDCLean.FiniteGraph.cut, Finset.mem_filter_univ] at he
      exact he
    by_cases h0 : K.endAt e 0 ∈ X
    · have h1 : K.endAt e 1 ∉ X := fun h1 => he' (by simp [h0, h1])
      simp only [φ, ite_eq_left h0]
      exact dartOf_mem_cut K hcub hloop h0 h1
    · have h1 : K.endAt e 1 ∈ X := by
        by_contra h1; exact he' (by simp [h0, h1])
      simp only [φ, ite_eq_right h0]
      exact dartOf_mem_cut K hcub hloop h1 h0
  · intro e _ e' _ h
    have := congrArg (halfOf K hcub) h
    simp only [φ, halfOf_dartOf] at this
    exact congrArg Prod.fst this

include hloop in
/-- **Lemma 7.1 for an encoded multigraph**, with the hypotheses on the frame of `K`. -/
theorem indCycEdgesT_spec' (hs : (frameOf K hcub hloop).Simple)
    (h3 : (frameOf K hcub hloop).ThreeEC) (hn : 2 ≤ n) :
    (frameOf K hcub hloop).Concl51 (decodeCyc n (tindCycEdgesT n (encode K)).val) ∧
      (tindCycEdgesT n (encode K)).cost ≤ 866 * (n + m + 1) ^ 6 := by
  refine ⟨by rw [val_tindCycEdgesT]; exact indCycEdgesV_spec K hcub hloop hs h3 hn, ?_⟩
  obtain ⟨F', hI, hA⟩ := edges_push K hcub hloop
  obtain ⟨-, -, -, hcost⟩ :=
    indCycT_spec hA (hI.simple hs) (hI.threeEC (frameOf_cubic K hcub hloop) h3) hn
  unfold tindCycEdgesT
  simp only [cost_bind, val_tedgesAdj]
  have c1 := cost_tedgesAdj (n := n) (es := encode K) (encode_lt K)
  rw [length_encode] at c1
  have e1 : (n + 1) ^ 6 ≤ (n + m + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have e2 : (n + m + 1) ^ 3 ≤ (n + m + 1) ^ 6 := pw_le (by omega) (by omega)
  omega

/-- **Lemma 7.1 for an encoded multigraph.** -/
theorem indCycEdgesT_spec (hp : NoParallel K) (h3 : (toFG K hloop).IsThreeEdgeConnected)
    (hn : 2 ≤ n) :
    (frameOf K hcub hloop).Concl51 (decodeCyc n (tindCycEdgesT n (encode K)).val) ∧
      (tindCycEdgesT n (encode K)).cost ≤ 866 * (n + m + 1) ^ 6 :=
  indCycEdgesT_spec' K hcub hloop (frameOf_simple K hcub hloop hp) (frameOf_threeEC K hcub hloop h3) hn

end Multi

end GraphPuzzles.EvenCycles.Algo
