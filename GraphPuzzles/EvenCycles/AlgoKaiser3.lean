module

public import GraphPuzzles.EvenCycles.AlgoKaiser2

@[expose] public section

/-!
# Lemma 7.2, step (i): Kaiser's quantities, computed

For a colouring `cols` with `k + 1` colours (colours `0, …, k-1` the trees, colour `k` the
residual class) of an encoded graph:

* `treeV`/`prefixV` decide `IsSpanningTree` and `PrefixTrees`;
* `cycV` decides `IsCyclicEdge`;
* `rcV` computes `residualComponents` (`rcV_eq`), counting the vertices that are least in
  their component;
* `levelV` computes the finite level of an edge (`levelV_iff`), using the bound
  `level_bound` to search below `n`;
* `mslV` computes `minSuperfluousLevel` (`mslV_eq`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open CDCLean CDCLean.FiniteGraph

variable {n : ℕ} {E : Type*} [Fintype E] {G : FiniteGraph (Fin n) E}

theorem card_filter_fin (M : ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter fun j : Fin M => p j = true).card = ((List.range M).filter p).length := by
  have h1 : (Finset.univ.filter fun j : Fin M => p j = true).card =
      ((Finset.range M).filter fun j => p j = true).card := by
    apply Finset.card_bij (fun (j : Fin M) _ => (j : ℕ))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨j.2, hj⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  have h2 : (Finset.range M).filter (fun j => p j = true) = ((List.range M).filter p).toFinset := by
    ext j; simp
  rw [h1, h2, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

theorem card_eset (C : GEnc G) (S : ℕ) :
    (eset C S).card = ((List.range C.ds.length).filter fun j => S.testBit j).length := by
  rw [← card_filter_fin]
  unfold eset
  apply Finset.card_bij (fun x _ => C.idx x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro a _ b _ h; exact C.idx.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨C.idx.symm b, by simpa using hb, by simp⟩

/-! ### Spanning trees -/

/-- The number of edges of a bit vector. -/
def cardV (M S : ℕ) : ℕ := ((List.range M).filter fun j => S.testBit j).length

/-- Is `S` a spanning tree? -/
def treeV (ds : List (ℕ × ℕ)) (n S : ℕ) : Bool :=
  (connectsT (pairsOf ds S) n).val && (cardV ds.length S + 1 == n)

theorem treeV_iff (C : GEnc G) (S : ℕ) (hn : 0 < n) :
    treeV C.ds n S = true ↔ G.IsSpanningTree (eset C S) := by
  unfold treeV IsSpanningTree
  rw [Bool.and_eq_true, val_connectsT G _ _ (lists_pairsOf C S) hn, beq_iff_eq, card_eset,
    Fintype.card_fin]
  rfl

/-- The colouring with `k` tree colours and the residual colour `k`. -/
def chiK (C : GEnc G) (cols : List ℕ) (k : ℕ) : E → Fin (k + 1) := chi C cols (k + 1) k.succ_pos

/-- Do the colours `0, …, k-1` carry spanning trees? -/
def prefixV (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) : Bool :=
  (List.range k).all fun i => treeV ds n (classMask cols ds.length i)

theorem prefixV_iff (C : GEnc G) (cols : List ℕ) (k : ℕ) (hc : ColsOK cols (k + 1)) (hn : 0 < n) :
    prefixV C.ds n cols k = true ↔ G.PrefixTrees (chiK C cols k) := by
  unfold prefixV PrefixTrees
  rw [List.all_eq_true]
  constructor
  · intro h i
    have := h i (List.mem_range.mpr i.2)
    rw [treeV_iff C _ hn] at this
    rw [chiK, ← eset_classMask C cols (k + 1) _ hc]
    exact this
  · intro h i hi
    rw [List.mem_range] at hi
    have := h ⟨i, hi⟩
    rw [treeV_iff C _ hn]
    rw [chiK, ← eset_classMask C cols (k + 1) _ hc] at this
    exact this

theorem residual_eq (C : GEnc G) (cols : List ℕ) (k : ℕ) (hc : ColsOK cols (k + 1)) :
    residualClass (chiK C cols k) = eset C (classMask cols C.ds.length k) := by
  rw [residualClass, chiK, ← eset_classMask C cols (k + 1) _ hc (Fin.last k), Fin.val_last]

/-! ### Cyclic edges -/

/-- Is the edge `x` of `R` on a cycle of `R`? -/
def cycV (ds : List (ℕ × ℕ)) (n R x : ℕ) : Bool :=
  R.testBit x &&
    (closureV (pairsOf ds (R ^^^ 2 ^ x)) n (2 ^ (ds.getD x (0, 0)).1)).testBit (ds.getD x (0, 0)).2

theorem eset_xor [DecidableEq E] (C : GEnc G) (R : ℕ) (e : E) (h : R.testBit (C.idx e) = true) :
    eset C (R ^^^ 2 ^ (C.idx e : ℕ)) = (eset C R).erase e := by
  ext x
  rw [mem_eset, Finset.mem_erase, mem_eset, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hx : x = e
  · subst hx; simp [h]
  · have : ¬ ((C.idx e : ℕ) = C.idx x) := fun h' => hx (C.idx.injective (Fin.ext h')).symm
    simp [hx, this]

theorem cycV_iff [DecidableEq E] (C : GEnc G) (R : ℕ) (e : E) :
    cycV C.ds n R (C.idx e) = true ↔ G.IsCyclicEdge (eset C R) e := by
  unfold cycV IsCyclicEdge
  rw [ds_fst, ds_snd, Bool.and_eq_true]
  by_cases h : R.testBit (C.idx e) = true
  · have hs := (closureV_spec G _ _ (lists_pairsOf C (R ^^^ 2 ^ (C.idx e : ℕ)))
      (G.endAt e 0)).1 (G.endAt e 1)
    rw [hs, eset_xor C R e h, mem_eset]
  · simp [h, mem_eset]

/-! ### Components -/

open Classical in
theorem components_card (S : Finset E) :
    Nat.card (G.supportGraph S).ConnectedComponent =
      (Finset.univ.filter fun u : Fin n => ∀ v : Fin n, v < u → ¬ G.ReachableIn S u v).card := by
  set A := Finset.univ.filter fun u : Fin n => ∀ v : Fin n, v < u → ¬ G.ReachableIn S u v
  let f : A → (G.supportGraph S).ConnectedComponent :=
    fun u => (G.supportGraph S).connectedComponentMk u.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u, hu⟩ ⟨u', hu'⟩ h
      simp only [f, SimpleGraph.ConnectedComponent.eq] at h
      have hu := (Finset.mem_filter.mp hu).2
      have hu' := (Finset.mem_filter.mp hu').2
      apply Subtype.ext
      rcases lt_trichotomy u u' with hlt | heq | hgt
      · exact absurd h.symm (hu' u hlt)
      · exact heq
      · exact absurd h (hu u' hgt)
    · intro c
      refine SimpleGraph.ConnectedComponent.ind ?_ c
      intro v
      let B := Finset.univ.filter fun w : Fin n => G.ReachableIn S v w
      have hB : B.Nonempty :=
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
      have hmem := B.min'_mem hB
      refine ⟨⟨B.min' hB, ?_⟩, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun w hw hr => ?_⟩
        have hwB : w ∈ B := by
          have h2 := (Finset.mem_filter.mp hmem).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.trans h2 hr⟩
        exact absurd (B.min'_le w hwB) (not_le.mpr hw)
      · have h2 := (Finset.mem_filter.mp hmem).2
        exact (SimpleGraph.ConnectedComponent.eq.mpr h2).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Is `u` the least vertex of its component? -/
def isRootV (ds : List (ℕ × ℕ)) (n R u : ℕ) : Bool :=
  (List.range u).all fun v => !(closureV (pairsOf ds R) n (2 ^ u)).testBit v

/-- The number of components. -/
def rcV (ds : List (ℕ × ℕ)) (n R : ℕ) : ℕ := ((List.range n).filter (isRootV ds n R)).length

theorem isRootV_iff (C : GEnc G) (R : ℕ) (u : Fin n) :
    isRootV C.ds n R u = true ↔ ∀ v : Fin n, v < u → ¬ G.ReachableIn (eset C R) u v := by
  unfold isRootV
  rw [List.all_eq_true]
  have hs := closureV_spec G _ _ (lists_pairsOf C R) u
  constructor
  · intro h v hv hr
    have := h v (List.mem_range.mpr hv)
    rw [(hs.1 v).2 hr] at this
    simp at this
  · intro h v hv
    rw [List.mem_range] at hv
    have hvn : v < n := lt_trans hv u.2
    have := h ⟨v, hvn⟩ (show (⟨v, hvn⟩ : Fin n) < u from hv)
    rw [← hs.1 ⟨v, hvn⟩] at this
    simpa using this

theorem rcV_eq (C : GEnc G) (R : ℕ) :
    rcV C.ds n R = Nat.card (G.supportGraph (eset C R)).ConnectedComponent := by
  classical
  rw [components_card, rcV, ← card_filter_fin]
  congr 1
  apply Finset.filter_congr
  intro u _
  exact isRootV_iff C R u

/-! ### Levels -/

/-- Are the two ends of `p` in one class? -/
def sameV (lab : List ℕ) (p : ℕ × ℕ) : Bool := lab.getD p.1 0 == lab.getD p.2 0

/-- The finite level of the edge `x`. -/
def levelV (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k x : ℕ) : Option ℕ :=
  (List.range n).find? fun t => sameV (kpLab ds n cols (k + 1) t) (ds.getD x (0, 0)) &&
    !sameV (kpLab ds n cols (k + 1) (t + 1)) (ds.getD x (0, 0))

theorem sameV_iff (C : GEnc G) (cols : List ℕ) (k : ℕ) (hc : ColsOK cols (k + 1)) (t : ℕ)
    (e : E) :
    sameV (kpLab C.ds n cols (k + 1) t) (C.ds.getD (C.idx e) (0, 0)) = true ↔
      (G.kaiserPartition (chiK C cols k) t).r (G.endAt e 0) (G.endAt e 1) := by
  unfold sameV
  rw [ds_fst, ds_snd, beq_iff_eq]
  exact (rep_kpLab C cols (k + 1) _ hc t _ _).symm

theorem levelV_iff (C : GEnc G) (cols : List ℕ) (k : ℕ) (hc : ColsOK cols (k + 1)) (e : E)
    (t : ℕ) :
    levelV C.ds n cols k (C.idx e) = some t ↔ G.HasFiniteLevel (chiK C cols k) e t := by
  have hq : ∀ s, (sameV (kpLab C.ds n cols (k + 1) s) (C.ds.getD (C.idx e) (0, 0)) &&
      !sameV (kpLab C.ds n cols (k + 1) (s + 1)) (C.ds.getD (C.idx e) (0, 0))) = true ↔
      G.HasFiniteLevel (chiK C cols k) e s := by
    intro s
    rw [Bool.and_eq_true, Bool.not_eq_true', HasFiniteLevel, ← sameV_iff C cols k hc s e,
      ← sameV_iff C cols k hc (s + 1) e]
    simp
  unfold levelV
  rw [List.find?_range_eq_some]
  constructor
  · exact fun h => (hq t).1 h.1
  · intro h
    refine ⟨(hq t).2 h, List.mem_range.mpr ?_, fun j hj => ?_⟩
    · have := level_bound G _ e t h; rw [Fintype.card_fin] at this; omega
    · rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun hp => by
        have := G.finiteLevel_unique ((hq j).1 hp) h
        omega

/-! ### The minimal superfluous level -/

/-- Is `t` a superfluous level? -/
def supAtV (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k t : ℕ) : Bool :=
  (List.range ds.length).any fun x =>
    cycV ds n (classMask cols ds.length k) x && levelV ds n cols k x == some t

/-- The minimal superfluous level (`0` if there is none). -/
def mslV (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) : ℕ :=
  ((List.range n).find? (supAtV ds n cols k)).getD 0

theorem supAtV_iff [DecidableEq E] (C : GEnc G) (cols : List ℕ) (k : ℕ)
    (hc : ColsOK cols (k + 1)) (t : ℕ) :
    supAtV C.ds n cols k t = true ↔ G.HasSuperfluousLevel (chiK C cols k) t := by
  unfold supAtV HasSuperfluousLevel IsSuperfluousAt
  rw [List.any_eq_true, residual_eq C cols k hc]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [List.mem_range] at hx
    rw [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨C.idx.symm ⟨x, hx⟩, ?_, ?_⟩
    · rw [← cycV_iff]; simpa using h.1
    · rw [← levelV_iff C cols k hc]; simpa using h.2
  · rintro ⟨e, hcyc, hlev⟩
    refine ⟨C.idx e, List.mem_range.mpr (C.idx e).2, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq, cycV_iff, levelV_iff C cols k hc]
    exact ⟨hcyc, hlev⟩

theorem mslV_eq [DecidableEq E] (C : GEnc G) (cols : List ℕ) (k : ℕ) (hc : ColsOK cols (k + 1)) :
    mslV C.ds n cols k = G.minSuperfluousLevel (chiK C cols k) := by
  unfold mslV
  by_cases hex : ∃ m, G.HasSuperfluousLevel (chiK C cols k) m
  · have hedge : G.HasSuperfluousEdge (chiK C cols k) := by
      obtain ⟨m, e, h⟩ := hex; exact ⟨e, m, h⟩
    have hspec := G.minSuperfluousLevel_spec hedge
    have hfind : (List.range n).find? (supAtV C.ds n cols k) =
        some (G.minSuperfluousLevel (chiK C cols k)) := by
      rw [List.find?_range_eq_some]
      refine ⟨(supAtV_iff C cols k hc _).2 hspec, List.mem_range.mpr ?_, fun j hj => ?_⟩
      · obtain ⟨e, he⟩ := hspec
        have := level_bound G _ e _ he.2
        rw [Fintype.card_fin] at this
        omega
      · rw [Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr fun h => by
          have := G.minSuperfluousLevel_le ((supAtV_iff C cols k hc j).1 h)
          omega
    rw [hfind]; rfl
  · have hfind : (List.range n).find? (supAtV C.ds n cols k) = none := by
      rw [List.find?_range_eq_none]
      intro i _
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun h => hex ⟨i, (supAtV_iff C cols k hc i).1 h⟩
    rw [hfind]
    unfold minSuperfluousLevel
    rw [dite_eq_right hex]
    rfl

theorem rcV_residual (C : GEnc G) (cols : List ℕ) (k : ℕ) (hc : ColsOK cols (k + 1)) :
    rcV C.ds n (classMask cols C.ds.length k) = G.residualComponents (chiK C cols k) := by
  rw [residualComponents, residual_eq C cols k hc, rcV_eq]

end GraphPuzzles.EvenCycles.Algo
