module

public import GraphPuzzles.EvenCycles.AlgoRec6
public import GraphPuzzles.EvenCycles.Main

@[expose] public section

/-!
# Theorem 1.3 (a) from the case steps

* `circuit_of_qs`: the labelled edges of an output cycle form an ordinary circuit of `L(G)` of
  `σ`-parity `0` (`exists_circuit` of `Bridge1`, after renaming the vertices back to `Fin m`);
* `labelled_decomposition`: the labelled output of a correct solver run on the initial instance
  is an ordinary circuit decomposition of `L(G)` into `σ`-even circuits;
* `signingT`: the program of Theorem 1.3 (a) (initial instance, solver, labelling);
* `signing_of_steps`: its correctness and its polynomial cost, for every set of case steps
  satisfying `StepsOK`.
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles GraphPuzzles.EvenCycles LoopMultigraph Pres Timed

open scoped BigOperators

/-! ### List lemmas -/

theorem exists_map_of_forall {α β : Type*} (f : α → β) :
    ∀ l : List β, (∀ b ∈ l, ∃ a, b = f a) → ∃ as : List α, l = as.map f
  | [], _ => ⟨[], rfl⟩
  | b :: l, h => by
    obtain ⟨a, rfl⟩ := h b (by simp)
    obtain ⟨as, rfl⟩ := exists_map_of_forall f l (fun b hb => h b (by simp [hb]))
    exact ⟨a :: as, rfl⟩

theorem length_filter_mem_eq_count {α : Type*} [BEq α] [LawfulBEq α] (a : α) :
    ∀ Ps : List (List α), Ps.flatten.Nodup →
      (Ps.filter fun ps => decide (a ∈ ps)).length = Ps.flatten.count a
  | [], _ => rfl
  | P :: Ps, h => by
    rw [List.flatten_cons] at h
    have hP : P.Nodup := h.of_append_left
    have ih := length_filter_mem_eq_count a Ps h.of_append_right
    rw [List.filter_cons, List.flatten_cons, List.count_append, ← ih]
    by_cases ha : a ∈ P
    · rw [ite_eq_left (by simpa using ha), List.length_cons, List.count_eq_one_of_mem hP ha]; omega
    · rw [ite_eq_right (by simpa using ha), List.count_eq_zero_of_not_mem ha]; omega

theorem coe_flatten_map {α β : Type*} (f : α → β) (Ps : List (List α)) :
    (((Ps.flatten).map f : List β) : Multiset β) = (Ps.map fun ps => ((ps.map f : List β) :
      Multiset β)).sum := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    rw [List.flatten_cons, List.map_append, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]

theorem sum_of_forall₂ {f : PEnt → SEdge ℕ} : ∀ {Ps : List (List PEnt)} {cs : List (SCycle ℕ)},
    List.Forall₂ (fun ps c => ((ps.map f : List _) : Multiset (SEdge ℕ)) = c.edges) Ps cs →
      (Ps.map fun ps => ((ps.map f : List _) : Multiset (SEdge ℕ))).sum = (cs.map SCycle.edges).sum
  | [], [], _ => rfl
  | _ :: _, _ :: _, List.Forall₂.cons h hF => by
    rw [List.map_cons, List.sum_cons, h, sum_of_forall₂ hF, List.map_cons, List.sum_cons]

variable {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)
  (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)

/-- The code `3v + i` of the edge `lEdgeC v i`. -/
theorem decodeL_map (sl : List F₂) (qs : List (Fin n × Fin 3)) :
    decodeL G hcub ((qs.map fun q => entC G hcub sl q.1 q.2).map Prod.fst) =
      (qs.map fun q => lEdgeC G hcub q.1 q.2).toFinset := by
  unfold decodeL
  congr 1
  rw [List.map_map, List.filterMap_map]
  have : (codeL G hcub ∘ Prod.fst ∘ fun q : Fin n × Fin 3 => entC G hcub sl q.1 q.2) =
      fun q => some (lEdgeC G hcub q.1 q.2) :=
    funext fun q => by simp only [Function.comp_apply, entC_fst, codeL_code]
  rw [this]
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.filterMap_cons, ih, List.map_cons]

theorem lE_injective : Function.Injective fun q : Fin n × Fin 3 => lEdgeC G hcub q.1 q.2 :=
  (lEdgeC_bijective G hcub).1

include hloop in
/-- **An output cycle with labelled edges is an ordinary circuit of `L(G)` of parity `0`.** -/
theorem circuit_of_qs (σ : LEdge G → F₂) (c : SCycle ℕ) (qs : List (Fin n × Fin 3))
    (hnd : qs.Nodup)
    (hc : ((qs.map fun q => poolEdge (entC G hcub (signList G hcub σ) q.1 q.2) : List _) :
      Multiset (SEdge ℕ)) = c.edges)
    (hpar : c.parity = 0) :
    ∃ C : (lineGraph G).OrdinaryCircuit,
      C.edges = (qs.map fun q => lEdgeC G hcub q.1 q.2).toFinset ∧ ∑ x ∈ C.edges, σ x = 0 := by
  set T := (qs.map fun q => lEdgeC G hcub q.1 q.2).toFinset with hTdef
  have hTval : T.val = ((qs.map fun q => lEdgeC G hcub q.1 q.2 : List _) : Multiset _) := by
    rw [hTdef, List.toFinset_val, List.dedup_eq_self.mpr (hnd.map (lE_injective G hcub))]
  have hTmap : T.val.map (emap Fin.val ∘ sEdgeOf (lineGraph G) σ) = c.edges := by
    rw [hTval, Multiset.map_coe, List.map_map, ← hc]
    congr 1
    apply List.map_congr_left
    intro q _
    exact emap_sEdgeOf_entC G hcub σ q.1 q.2
  obtain ⟨q₀, -⟩ : ∃ q, q ∈ qs := by
    cases qs with
    | nil =>
      have h2 := c.two_le
      have : Multiset.card c.edges = c.steps.length := by
        rw [SCycle.edges, Multiset.coe_card, length_cycEdges]
      rw [← hc] at this
      simp at this; omega
    | cons q _ => exact ⟨q, by simp⟩
  have : Nonempty (Fin m) := ⟨(halfC G hcub q₀).1⟩
  set g := Function.invFun (Fin.val : Fin m → ℕ)
  have hgf : ∀ a : Fin m, g a.val = a := Function.leftInverse_invFun Fin.val_injective
  have hinj : Set.InjOn g {v | v ∈ c.verts} := by
    have hrange : ∀ v ∈ c.verts, ∃ a : Fin m, a.val = v := by
      intro v hv
      obtain ⟨e, he, hve⟩ := c.exists_edge_of_mem_verts hv
      rw [← hTmap] at he
      obtain ⟨e', -, rfl⟩ := Multiset.mem_map.mp he
      simp only [Function.comp_apply, emap] at hve
      obtain ⟨a, -, rfl⟩ := Sym2.mem_map.mp hve
      exact ⟨a, rfl⟩
    intro v hv w hw hvw
    obtain ⟨a, rfl⟩ := hrange v hv
    obtain ⟨b, rfl⟩ := hrange w hw
    rw [hgf, hgf] at hvw
    rw [hvw]
  have hc' : T.val.map (sEdgeOf (lineGraph G) σ) = (c.map g hinj).edges := by
    rw [SCycle.map_edges, ← hTmap, Multiset.map_map]
    congr 1
    funext e
    simp [emap, Sym2.map_map, Function.comp_def, hgf]
  obtain ⟨C, hC⟩ := exists_circuit (lineGraph G) σ (lineGraph_loopless G hloop) (c.map g hinj) T hc'
  refine ⟨C, hC, ?_⟩
  rw [hC, ← sgn_map_sEdgeOf (lineGraph G) σ T, hc', SCycle.sgn_edges, SCycle.map_parity, hpar]

include hloop in
theorem circuits_of_labels (σ : LEdge G → F₂) :
    ∀ (Ps : List (List PEnt)) (cs : List (SCycle ℕ)),
      List.Forall₂ (fun ps c => ((ps.map poolEdge : List _) : Multiset (SEdge ℕ)) = c.edges) Ps cs →
      (∀ c ∈ cs, c.parity = 0) →
      (∀ ps ∈ Ps, ps.Nodup ∧ ∀ p ∈ ps, p ∈ poolOf (instC G hcub (signList G hcub σ))) →
      ∃ L : List (lineGraph G).OrdinaryCircuit,
        L.map (·.edges) = Ps.map (fun ps => decodeL G hcub (ps.map Prod.fst)) ∧
          ∀ C ∈ L, ∑ x ∈ C.edges, σ x = 0
  | [], [], _, _, _ => ⟨[], rfl, by simp⟩
  | ps :: Ps, c :: cs, List.Forall₂.cons h hF, hpar, hps => by
    obtain ⟨L, hL1, hL2⟩ := circuits_of_labels σ Ps cs hF
      (fun c hc => hpar c (List.mem_cons_of_mem _ hc)) (fun ps hp => hps ps (by simp [hp]))
    obtain ⟨hnd, hmem⟩ := hps ps (by simp)
    obtain ⟨qs, rfl⟩ := exists_map_of_forall (fun q : Fin n × Fin 3 =>
      entC G hcub (signList G hcub σ) q.1 q.2) ps fun p hp => by
        obtain ⟨v, i, h⟩ := mem_poolOf_instC G hcub _ (hmem p hp)
        exact ⟨(v, i), h⟩
    have hqs : qs.Nodup := hnd.of_map _
    rw [List.map_map] at h
    obtain ⟨C, hC1, hC2⟩ := circuit_of_qs G hcub hloop σ c qs hqs h (hpar c (by simp))
    refine ⟨C :: L, ?_, ?_⟩
    · rw [List.map_cons, hL1, hC1, List.map_cons, decodeL_map]
    · intro C' hC'
      rcases List.mem_cons.mp hC' with rfl | hC'
      · exact hC2
      · exact hL2 C' hC'

include hloop in
/-- **The labelled output of a correct solver run is an ordinary circuit decomposition of `L(G)`
into circuits of `σ`-parity `0`.** -/
theorem labelled_decomposition (σ : LEdge G → F₂) {o : Out}
    (hgood : GoodI (instC G hcub (signList G hcub σ)) o) :
    ∃ D : (lineGraph G).OrdinaryCircuitDecomposition,
      D.circuits.map (·.edges) =
        ((labelAll (poolOf (instC G hcub (signList G hcub σ))) o).1.map
          (List.map Prod.fst)).map (decodeL G hcub) ∧
      ∀ C ∈ D.circuits, ∑ x ∈ C.edges, σ x = 0 := by
  set I := instC G hcub (signList G hcub σ)
  obtain ⟨cs, rfl, hdec, hpar⟩ := hgood
  have hpool : (((poolOf I).map poolEdge : List _) : Multiset (SEdge ℕ)) = HHI I :=
    pool_eq_HHI (frameOK_instC G hcub hloop _) (mkI_instC G hcub _)
  have hsum : ((cs.map SCycle.steps).map fun l => (cycEdges l : Multiset (SEdge ℕ))).sum =
      HHI I := by
    rw [List.map_map]; exact hdec
  obtain ⟨hF, hperm⟩ := labelAll_spec (cs.map SCycle.steps) (poolOf I) (by rw [hsum, hpool])
  set R := labelAll (poolOf I) (cs.map SCycle.steps)
  have hF' : List.Forall₂ (fun ps c => ((ps.map poolEdge : List _) : Multiset (SEdge ℕ)) = c.edges)
      R.1 cs := by
    rw [List.forall₂_map_right_iff] at hF
    exact hF.imp fun ps c h => by rw [h]; rfl
  have hflatE : ((R.1.flatten.map poolEdge : List _) : Multiset (SEdge ℕ)) = HHI I := by
    rw [coe_flatten_map, ← hdec]
    exact sum_of_forall₂ hF'
  have hrest : R.2 = [] := by
    have h1 := Multiset.coe_eq_coe.mpr (hperm.map poolEdge)
    rw [List.map_append, ← Multiset.coe_add, hpool, hflatE] at h1
    have h2 : ((R.2.map poolEdge : List _) : Multiset (SEdge ℕ)) = 0 := by
      have := congrArg (fun M => M - HHI I) h1
      simpa using this.symm
    simpa using h2
  rw [hrest, List.append_nil] at hperm
  have hfnd : R.1.flatten.Nodup := hperm.nodup_iff.mp (poolOf_instC_nodup G hcub _)
  have hps : ∀ ps ∈ R.1, ps.Nodup ∧ ∀ p ∈ ps, p ∈ poolOf I := by
    intro ps hp
    refine ⟨(List.nodup_flatten.mp hfnd).1 ps hp, fun p hpp => ?_⟩
    exact hperm.symm.subset (List.mem_flatten.mpr ⟨ps, hp, hpp⟩)
  obtain ⟨L, hL1, hL2⟩ := circuits_of_labels G hcub hloop σ R.1 cs hF' hpar hps
  refine ⟨⟨L, fun x => ?_⟩, by rw [hL1, List.map_map]; rfl, hL2⟩
  -- every edge of `L(G)` lies in exactly one circuit
  show (L.filter fun C => decide (x ∈ C.edges)).length = 1
  have e1 : (L.filter fun C => decide (x ∈ C.edges)).length =
      ((L.map (·.edges)).filter fun T => decide (x ∈ T)).length := by
    rw [List.filter_map, List.length_map]; rfl
  obtain ⟨q, rfl⟩ := (lEdgeC_bijective G hcub).2 x
  have hiff : ∀ ps ∈ R.1, (decide (lEdgeC G hcub q.1 q.2 ∈ decodeL G hcub (ps.map Prod.fst))) =
      decide (entC G hcub (signList G hcub σ) q.1 q.2 ∈ ps) := by
    intro ps hp
    obtain ⟨qs, rfl⟩ := exists_map_of_forall (fun q : Fin n × Fin 3 =>
      entC G hcub (signList G hcub σ) q.1 q.2) ps fun p hpp => by
        obtain ⟨v, i, h⟩ := mem_poolOf_instC G hcub _ ((hps _ hp).2 p hpp)
        exact ⟨(v, i), h⟩
    rw [decodeL_map]
    simp only [List.mem_toFinset, List.mem_map, decide_eq_decide]
    constructor
    · rintro ⟨q', hq', he⟩
      exact ⟨q', hq', by rw [lE_injective G hcub he]⟩
    · rintro ⟨q', hq', he⟩
      obtain ⟨h1, h2⟩ := entC_injective G hcub _ he
      exact ⟨q', hq', by rw [h1, h2]⟩
  rw [e1, hL1, List.filter_map, List.length_map, Function.comp_def, List.filter_congr hiff]
  refine (length_filter_mem_eq_count _ _ hfnd).trans ?_
  rw [← hperm.count_eq]
  exact List.count_eq_one_of_mem (poolOf_instC_nodup G hcub _) (entC_mem G hcub _ q.1 q.2)

/-! ### The program -/

/-- **Labelling the output.** The pool has `3` entries per record; the greedy labelling scans
the pool (at most `3|I|` entries, `find?` and `erase`) once for every edge of every cycle, and
the output lists the codes of the labels. -/
def labelRecT (I : Inst) (o : Out) : Timed (List (List ℕ)) :=
  charge (((o.map List.length).sum + 1) * (6 * I.length + 2) + 3 * I.length + 1)
    ((labelAll (poolOf I) o).1.map (List.map Prod.fst))

/-- **The program of Theorem 1.3 (a).** Input: `es = encode G`, the number `n` of vertices,
and the signs `sl`, the sign of the edge with code `3v + i` at position `3v + i`. Output: the
cycles, each as the list of the codes of its edges. -/
def signingT (S : Steps) (es : List (ℕ × ℕ)) (n : ℕ) (sl : List F₂) :
    Timed (List (List ℕ)) :=
  if n = 0 then pure [] else do
    let I ← initT es n sl
    let o ← solveI S I
    labelRecT I o

/-! ### Sizes of the initial instance -/

include hcub in
theorem two_mul_m : 2 * m = 3 * n := by
  have := sum_degree G
  simp only [hcub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

theorem nmI_le_of {I : Inst} {B : ℕ} (h : ∀ r ∈ I, r.recMax ≤ B) : nmI I ≤ B := by
  induction I with
  | nil => exact Nat.zero_le _
  | cons r I ih =>
    simp only [nmI, List.foldr_cons] at ih ⊢
    exact max_le (h r (by simp)) (ih fun r' hr' => h r' (by simp [hr']))

theorem nmI_instC (sl : List F₂) (hn : 0 < n) : nmI (instC G hcub sl) ≤ n + m := by
  apply nmI_le_of
  intro r hr
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
  have hd : ∀ i : Fin 3, VR.drMax (drC G hcub (v, i)) ≤ n + m := by
    intro i
    have h1 := (mateC G hcub (v, i)).1.2
    have h2 := (halfC G hcub (v, i)).1.2
    simp only [VR.drMax, drC]
    omega
  have := v.2
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  simp only [VR.recMax, recC]
  omega

include hloop in
theorem μI_instC (sl : List F₂) : μI (instC G hcub sl) ≤ 2 * n := by
  have := μI_le (I := instC G hcub sl)
  rwa [frameI_instC_vs G hcub hloop, Finset.card_range] at this

/-- The arithmetic of the final bound. -/
theorem final_arith (C k N a b c : ℕ) (hN : 1 ≤ N) (ha : a ≤ 43 * N ^ 3)
    (hb : b ≤ ((2 * C + 4) * (13 * N) ^ (k + 1) + 1) * (4 * N ^ 2) + N)
    (hc : c ≤ 111 * N ^ 2) : a + b + c ≤ (2 * C + 5) * (20 * N) ^ (k + 3) := by
  have hX1 : (13 * N) ^ (k + 1) ≤ (20 * N) ^ (k + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have hX2 : 4 * N ^ 2 ≤ (20 * N) ^ 2 := by rw [mul_pow]; omega
  have hX3 : (20 * N) ^ 3 ≤ (20 * N) ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (20 * N) ^ (k + 3) = (20 * N) ^ (k + 1) * (20 * N) ^ 2 := by
    rw [← pow_add]
  have hb' : b ≤ (2 * C + 4) * (20 * N) ^ (k + 3) + (20 * N) ^ 2 + N := by
    calc b ≤ ((2 * C + 4) * (13 * N) ^ (k + 1) + 1) * (4 * N ^ 2) + N := hb
      _ ≤ ((2 * C + 4) * (20 * N) ^ (k + 1) + 1) * (20 * N) ^ 2 + N := by
          gcongr
      _ = (2 * C + 4) * (20 * N) ^ (k + 3) + (20 * N) ^ 2 + N := by rw [hsplit]; ring
  have hN2 : N ≤ N ^ 2 := by nlinarith
  have hN3 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hrest : 43 * N ^ 3 + (20 * N) ^ 2 + N + 111 * N ^ 2 ≤ (20 * N) ^ 3 := by
    rw [mul_pow, mul_pow]; omega
  have : (2 * C + 5) * (20 * N) ^ (k + 3) = (2 * C + 4) * (20 * N) ^ (k + 3) + (20 * N) ^ (k + 3) := by
    ring
  omega

include hloop in
/-- **Theorem 1.3 (a) from the case steps.** For every set of case steps satisfying `StepsOK`,
the program `signingT` outputs the circuits (as lists of edge codes, decoded by `decodeL`) of a
partition of `E(L(G))` into circuits of `σ`-parity `0`, in at most
`(2C + 5) (20 (n + 1))^(k+3)` steps. -/
theorem signing_of_steps {S : Steps} {C k : ℕ} (hS : StepsOK S C k)
    (hcon : G.IsConnected) (hbr : G.IsBridgeless) (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) :
    (∃ D : (lineGraph G).OrdinaryCircuitDecomposition,
        D.circuits.map (·.edges) =
          (signingT S (encode G) n (signList G hcub σ)).val.map (decodeL G hcub) ∧
        ∀ C ∈ D.circuits, ∑ x ∈ C.edges, σ x = 0) ∧
      (signingT S (encode G) n (signList G hcub σ)).cost ≤
        (2 * C + 5) * (20 * (n + 1)) ^ (k + 3) := by
  by_cases hn : n = 0
  · subst hn
    have hE : IsEmpty (LEdge G) := by
      constructor
      intro q
      obtain ⟨q, -, -⟩ := q
      induction q using Sym2.ind with
      | _ h _ => exact (G.vertex h).elim0
    refine ⟨⟨⟨[], fun x => hE.elim x⟩, ?_, by simp⟩, ?_⟩
    · simp [signingT]
    · simp [signingT]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hI := val_initT G hcub (n := n) (signList G hcub σ)
  have hvalid := validI_instC G hcub hloop hn' hcon hbr σ hσ
  obtain ⟨hgood, hcost⟩ := solveI_spec hS _ hvalid
  have htot := hgood.total_le
  set sl := signList G hcub σ
  have hval : (signingT S (encode G) n sl).val =
      (labelAll (poolOf (instC G hcub sl)) (solveI S (instC G hcub sl)).val).1.map
        (List.map Prod.fst) := by
    simp only [signingT, ite_eq_right hn, val_bind, hI, labelRecT, val_charge]
  refine ⟨?_, ?_⟩
  · rw [hval]
    exact labelled_decomposition G hcub hloop σ hgood
  · have hcostE : (signingT S (encode G) n sl).cost = (initT (encode G) n sl).cost +
        ((solveI S (instC G hcub sl)).cost +
          ((((solveI S (instC G hcub sl)).val.map List.length).sum + 1) *
            (6 * (instC G hcub sl).length + 2) + 3 * (instC G hcub sl).length + 1)) := by
      simp only [signingT, ite_eq_right hn, cost_bind, hI, labelRecT, cost_charge]
    have hm : 2 * m = 3 * n := two_mul_m G hcub
    have hlen : (instC G hcub sl).length = n := length_instC G hcub sl
    have hsl : sl.length = 3 * n := by simp [sl, signList]; ring
    have hnm := nmI_instC G hcub sl hn'
    have hμ := μI_instC G hcub hloop sl
    have ha := cost_initT_le (encode G) n sl
    rw [length_encode, hsl] at ha
    rw [hcostE, ← add_assoc]
    apply final_arith C k (n + 1) _ _ _ (by omega)
    · -- the initial instance
      calc _ ≤ n + 1 + n * (8 * (m + 1) ^ 2 + 3 * (3 * n + 1) + 1) := ha
        _ ≤ n + 1 + n * (8 * (4 * (n + 1) ^ 2) + 3 * (3 * n + 1) + 1) := by
          have : m + 1 ≤ 2 * (n + 1) := by omega
          have : (m + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
            calc _ ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left this _
              _ = 4 * (n + 1) ^ 2 := by ring
          gcongr
        _ ≤ 43 * (n + 1) ^ 3 := by
          ring_nf; nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2), Nat.zero_le n]
    · calc _ ≤ ((2 * C + 4) * (nmI (instC G hcub sl) + 5 * μI (instC G hcub sl) + 1) ^ (k + 1)
            + 1) * (μI (instC G hcub sl) + 1) ^ 2 + (instC G hcub sl).length + 1 := hcost
        _ ≤ ((2 * C + 4) * (13 * (n + 1)) ^ (k + 1) + 1) * (4 * (n + 1) ^ 2) + (n + 1) := by
          rw [hlen]
          have e1 : nmI (instC G hcub sl) + 5 * μI (instC G hcub sl) + 1 ≤ 13 * (n + 1) := by
            omega
          have e2 : (μI (instC G hcub sl) + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
            have : μI (instC G hcub sl) + 1 ≤ 2 * (n + 1) := by omega
            calc _ ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left this _
              _ = 4 * (n + 1) ^ 2 := by ring
          have e3 := Nat.pow_le_pow_left e1 (k + 1)
          have e4 := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * C + 4) e3) 1) e2
          omega
    · rw [hlen]
      have : ((solveI S (instC G hcub sl)).val.map List.length).sum ≤ 18 * n := by
        have := μI_instC G hcub hloop sl; omega
      nlinarith

end GraphPuzzles.EvenCycles.Algo
