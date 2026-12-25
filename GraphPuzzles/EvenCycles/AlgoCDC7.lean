module

public import GraphPuzzles.EvenCycles.AlgoCDC6
public import GraphPuzzles.CycleCovers.General.Statement

@[expose] public section

/-!
# Lemma 7.2, steps (ii)–(iv) assembled: a cycle double cover from three spanning trees

`cdcFromTreesT es n Y₀ Y₁ Y₂` takes a loopless cubic graph (its edge list `es = encode K`) and
three spanning trees `Y₀, Y₁, Y₂` (bit vectors) such that every edge lies outside one of them,
and returns a list of edge sets (bit vectors). By `cdcFromTrees_spec` the list is the list of
circuits of an ordinary cycle double cover of `K`, and by `cost_cdcFromTreesT_le` the cost is
`O((n + m + 8)⁴)`.

Step (i) computes the three trees by Kaiser's exchange argument (`AlgoClaims.lemma_7_2_trees`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean GraphPuzzles

open scoped BigOperators

variable {n m : ℕ}

/-! ### Counting and circuits -/

theorem foldl_filter_length (g : ℕ → List ℕ) (p : ℕ → Bool) (l : List ℕ) :
    ∀ acc : List ℕ, ((l.foldl (fun acc s => g s ++ acc) acc).filter p).length =
      (acc.filter p).length + (l.map fun s => ((g s).filter p).length).sum := by
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.filter_append, List.length_append, List.map_cons, List.sum_cons]
    omega

theorem mem_foldl_append (g : ℕ → List ℕ) (l : List ℕ) (C : ℕ) :
    ∀ acc : List ℕ, C ∈ l.foldl (fun acc s => g s ++ acc) acc → C ∈ acc ∨ ∃ s ∈ l, C ∈ g s := by
  induction l with
  | nil => intro acc h; exact Or.inl h
  | cons a l ih =>
    intro acc h
    rw [List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨s, hs, h2⟩
    · rw [List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact Or.inr ⟨a, by simp, h1⟩
      · exact Or.inl h1
    · exact Or.inr ⟨s, by simp [hs], h2⟩

/-- **Every edge lies in exactly two of the listed circuits.** -/
theorem cyclesV_count (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (F : Fin 3 → ℕ) (hC : ∀ e : Fin m, ∃ i, (F i).testBit e) (ps : List ℕ)
    (hps : ∀ x ∈ ps, x < 8) (e : Fin m) :
    ((cyclesV (encode K) n ps (phisOf m (F 0) (F 1) (F 2))).filter fun C => C.testBit e).length
      = 2 := by
  unfold cyclesV
  rw [foldl_filter_length, List.filter_nil, List.length_nil, zero_add, length_encode]
  have hterm : ∀ s ∈ List.range 8,
      ((emitV (encode K) n (layerV ps (phisOf m (F 0) (F 1) (F 2)) m s)).filter
        fun C => C.testBit e).length =
      if inLayer (ps.getD e 0) ((phisOf m (F 0) (F 1) (F 2)).getD e 0) s then 1 else 0 := by
    intro s _
    rw [emitV_count K hloop, testBit_layerV]
    simp [e.2]
  rw [List.map_congr_left hterm, sum_map_ite_eq_length]
  apply inLayer_count _ (getD_lt_of_forall ps 8 e (by norm_num) hps)
  · unfold phisOf; rw [getD_map_range _ _ _ e.2]; exact phiV_lt _ _ _ _
  · unfold phisOf; rw [getD_map_range _ _ _ e.2]; exact phiV_ne_zero F e (hC e)

/-- The circuit property of an edge set given as a bit vector. -/
def IsCircMask (K : LoopMultigraph (Fin n) (Fin m)) (C : ℕ) : Prop :=
  (edgeSetOf m C).Nonempty ∧ K.EdgeConnected (edgeSetOf m C) ∧
    ∀ v : Fin n, v ∈ K.edgeSupport (edgeSetOf m C) → K.degreeIn (edgeSetOf m C) v = 2

/-- **Every listed edge set is an ordinary circuit.** -/
theorem cyclesV_circuit (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC (ps : List ℕ)
    (hps : ∀ x ∈ ps, x < 8) (hpar : LabelParity K hloop hcub (flowOf K hloop hcub F hE hC) ps) :
    ∀ C ∈ cyclesV (encode K) n ps (phisOf m (F 0) (F 1) (F 2)), IsCircMask K C := by
  intro C hCm
  rcases mem_foldl_append _ _ C [] hCm with h | ⟨s, hs, hC'⟩
  · simp at h
  · have hs8 : s < 8 := List.mem_range.mp hs
    unfold emitV at hC'
    rw [List.mem_map] at hC'
    obtain ⟨x, hx, rfl⟩ := hC'
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true] at hx
    simp only [length_encode] at hx ⊢
    set e : Fin m := ⟨x, hx.1⟩
    have hev := layerV_even K hloop hcub F hE hC ps hps hpar s hs8
    have heS : e ∈ edgeSetOf m (layerV ps (phisOf m (F 0) (F 1) (F 2)) m s) := by
      simp only [edgeSetOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx.2.1
    have hmem : ∀ f, f ∈ edgeSetOf m (compV (encode K) n
        (layerV ps (phisOf m (F 0) (F 1) (F 2)) m s) e) ↔
        f ∈ edgeSetOf m (layerV ps (phisOf m (F 0) (F 1) (F 2)) m s) ∧
          (toFG K hloop).ReachableIn (edgeSetOf m (layerV ps (phisOf m (F 0) (F 1) (F 2)) m s))
            (K.endAt e 0) (K.endAt f 0) := by
      intro f
      simp only [edgeSetOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact testBit_compV K hloop _ e f
    exact circuit_of_component K hloop hcub _ _ hev e heS hmem

/-- The circuit given by a bit vector. -/
def circuitOfMask (K : LoopMultigraph (Fin n) (Fin m)) (C : ℕ) (hC : IsCircMask K C) :
    K.OrdinaryCircuit :=
  ⟨edgeSetOf m C, hC.1, hC.2.1, hC.2.2⟩

theorem filter_pmap_length (K : LoopMultigraph (Fin n) (Fin m)) (e : Fin m) :
    ∀ (l : List ℕ) (h : ∀ C ∈ l, IsCircMask K C),
      ((l.pmap (circuitOfMask K) h).filter fun C => decide (e ∈ C.edges)).length =
        (l.filter fun C => C.testBit e).length := by
  intro l
  induction l with
  | nil => intro h; rfl
  | cons a l ih =>
    intro h
    rw [List.pmap_cons, List.filter_cons, List.filter_cons]
    have hdec : decide (e ∈ (circuitOfMask K a (h a (by simp))).edges) = a.testBit e := by
      simp [circuitOfMask, edgeSetOf]
    rw [hdec]
    split
    · rw [List.length_cons, List.length_cons, ih]
    · exact ih _

/-- The cycle double cover described by a list of bit vectors. -/
def cdcOfMasks (K : LoopMultigraph (Fin n) (Fin m)) (l : List ℕ) (h : ∀ C ∈ l, IsCircMask K C)
    (hcount : ∀ e : Fin m, (l.filter fun C => C.testBit e).length = 2) :
    K.OrdinaryCycleDoubleCover where
  circuits := l.pmap (circuitOfMask K) h
  coveredTwice e := (filter_pmap_length K e l h).trans (hcount e)

theorem cdcOfMasks_edges (K : LoopMultigraph (Fin n) (Fin m)) (l : List ℕ) h hcount :
    (cdcOfMasks K l h hcount).circuits.map (·.edges) = l.map (edgeSetOf m) := by
  show (l.pmap (circuitOfMask K) h).map (·.edges) = l.map (edgeSetOf m)
  clear hcount
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.pmap_cons, List.map_cons, List.map_cons, ih]; rfl

/-! ### Steps (ii)–(iv) -/

/-- **Steps (ii)–(iv) of Lemma 7.2**: the circuits of a cycle double cover, from three spanning
trees `Y₀, Y₁, Y₂` (bit vectors). -/
def cdcFromTreesT (es : List (ℕ × ℕ)) (n : ℕ) (Y₀ Y₁ Y₂ : ℕ) : Timed (List ℕ) := do
  let s01 ← slot01T es n
  let F₀ ← evenSetT es Y₀
  let F₁ ← evenSetT es Y₁
  let F₂ ← evenSetT es Y₂
  let ps ← compatT es n s01 F₀ F₁ F₂
  let m ← tlength es
  let js ← trange m
  let ph ← tmap (phiT F₀ F₁ F₂) js
  cyclesT es n ps ph

theorem labels_lt (es : List (ℕ × ℕ)) (n : ℕ) (s01 : List (ℕ × ℕ)) (F₀ F₁ F₂ : ℕ) :
    ∀ x ∈ (compatT es n s01 F₀ F₁ F₂).val, x < 8 := by
  intro x hx
  rw [val_compatT, List.mem_map] at hx
  obtain ⟨e, -, rfl⟩ := hx
  exact labelV_lt _ _ _ (fun y hy => by
    unfold phisOf at hy; rw [List.mem_map] at hy; obtain ⟨j, -, rfl⟩ := hy; exact phiV_lt _ _ _ _) _ _

/-- **Specification of steps (ii)–(iv).** -/
theorem cdcFromTrees_spec (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hcub : ∀ v, K.degree v = 3) (hn : 0 < n)
    (T : Fin 3 → Finset (Fin m)) (hT : ∀ i, (toFG K hloop).IsSpanningTree (T i))
    (hcov : ∀ e, ∃ i, e ∉ T i) :
    ∃ D : K.OrdinaryCycleDoubleCover, D.circuits.map (·.edges) =
      (cdcFromTreesT (encode K) n (treeMask (T 0)) (treeMask (T 1)) (treeMask (T 2))).val.map
        (edgeSetOf m) := by
  set F : Fin 3 → ℕ := fun i => (evenSetT (encode K) (treeMask (T i))).val with hF
  have hE : ∀ i, (toFG K hloop).IsEvenEdgeSet (edgeSetOf m (F i)) :=
    fun i => (evenSetT_spec K hloop (T i) (hT i) hn).1
  have hC : ∀ e : Fin m, ∃ i, (F i).testBit e := by
    intro e
    obtain ⟨i, hi⟩ := hcov e
    refine ⟨i, ?_⟩
    have := (evenSetT_spec K hloop (T i) (hT i) hn).2 e hi
    simpa [edgeSetOf] using this
  set ps := (compatT (encode K) n (s01Of K) (F 0) (F 1) (F 2)).val with hps
  have hps8 : ∀ x ∈ ps, x < 8 := labels_lt _ _ _ _ _ _
  have hpar : LabelParity K hloop hcub (flowOf K hloop hcub F hE hC) ps :=
    compatT_spec K hloop hcub F hE hC
  have hval : (cdcFromTreesT (encode K) n (treeMask (T 0)) (treeMask (T 1)) (treeMask (T 2))).val =
      cyclesV (encode K) n ps (phisOf m (F 0) (F 1) (F 2)) := by
    simp only [cdcFromTreesT, val_bind, val_slot01T, val_tlength, val_trange, val_tmap, val_phiT,
      val_cyclesT, length_encode]
    rfl
  rw [hval]
  exact ⟨cdcOfMasks K _ (cyclesV_circuit K hloop hcub F hE hC ps hps8 hpar)
    (cyclesV_count K hloop F hC ps hps8), cdcOfMasks_edges K _ _ _⟩

end GraphPuzzles.EvenCycles.Algo
