module

public import GraphPuzzles.EvenCycles.AlgoRec4

@[expose] public section

/-!
# Theorem 1.3: the initial instance is valid, and its signed graph is `(L(G), σ)`

* `frameOK_instC`: the records of `instC G sl` form a frame (vertices `0, …, n-1`, the mate of
  a dart is the slot of the other half of its edge, no dangling darts, no marks);
* `connected_instC`, `bridgeless_instC`: from `G.IsConnected`, `G.IsBridgeless` (the
  arguments of `frameOf_connected`, `frameOf_bridgeless` of `Bridge3`, for the computed slots);
* `wf_instC`: the presentation is well formed (`ν` of a dart is its edge);
* `HHI_instC`: `HHI (instC G (signList G σ)) = (sgOf (lineGraph G) σ).map (emap Fin.val)`
  (the argument of `HH_presOf`);
* `validI_instC`: the initial instance is valid when `σ` sums to `0`.
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles GraphPuzzles.EvenCycles LoopMultigraph Pres Timed

open scoped BigOperators

variable {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)
  (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (sl : List F₂)

/-- A dart of `G` as a dart of the instance. -/
def liftD (d : Fin n × Fin 3) : Dart ℕ := ((d.1 : ℕ), d.2)

theorem liftD_injective : Function.Injective (liftD (n := n)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only [liftD, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

theorem instC_map_v : (instC G hcub sl).map VR.v = List.range n := by
  simp only [instC, List.map_map]
  rw [← List.map_coe_finRange_eq_range]
  rfl

theorem instC_nodup : ((instC G hcub sl).map VR.v).Nodup := by
  rw [instC_map_v]; exact List.nodup_range

theorem vsI_instC : vsI (instC G hcub sl) = Finset.range n := by
  ext v; simp [vsI, instC_map_v]

theorem recC_mem (v : Fin n) : recC G hcub sl v ∈ instC G hcub sl :=
  List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩

theorem recC_dr (v : Fin n) (i : Fin 3) : (recC G hcub sl v).dr i = drC G hcub (v, i) := by
  fin_cases i <;> rfl

theorem recC_tau (v : Fin n) (i : Fin 3) :
    (recC G hcub sl v).tau i = sl.getD (3 * v + i) 0 := by
  fin_cases i <;> rfl

theorem mateI_instC (d : Fin n × Fin 3) :
    mateI (instC G hcub sl) (liftD d) = liftD (mateC G hcub d) := by
  have := mateI_of_mem (instC_nodup G hcub sl) (recC_mem G hcub sl d.1) d.2
  rw [recC_dr] at this
  exact this

theorem mateI_instC_ge {v : ℕ} (hv : ¬ v < n) (i : Fin 3) :
    mateI (instC G hcub sl) (v, i) = (v, i) := by
  have : look (instC G hcub sl) v = none := by
    rw [look_eq_none, vsI_instC]; simpa using hv
  simp [mateI, this]

theorem mkI_instC (d : Dart ℕ) : mkI (instC G hcub sl) d = false := by
  unfold mkI
  cases h : look (instC G hcub sl) d.1 with
  | none => rfl
  | some r =>
    obtain ⟨hr, -⟩ := (look_eq_some (instC_nodup G hcub sl)).mp h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    show ((recC G hcub sl v).dr d.2).mark = false
    rw [recC_dr]; rfl

theorem nuI_instC (d : Fin n × Fin 3) :
    nuI (instC G hcub sl) (liftD d) = ((halfC G hcub d).1 : ℕ) := by
  have := nuI_of_mem (instC_nodup G hcub sl) (recC_mem G hcub sl d.1) d.2
  rw [recC_dr] at this
  exact this

theorem tauI_instC (v : Fin n) (i : Fin 3) :
    tauI (instC G hcub sl) v i = sl.getD (3 * v + i) 0 := by
  have := tauI_of_mem (instC_nodup G hcub sl) (recC_mem G hcub sl v) i
  rw [recC_tau] at this
  exact this

theorem active_eq_liftD {d : Dart ℕ} (hd : d.1 ∈ vsI (instC G hcub sl)) :
    ∃ a : Fin n × Fin 3, d = liftD a := by
  rw [vsI_instC, Finset.mem_range] at hd
  exact ⟨(⟨d.1, hd⟩, d.2), rfl⟩

include hloop in
/-- **The records of the initial instance form a frame.** -/
theorem frameOK_instC : FrameOK (instC G hcub sl) where
  nodup := instC_nodup G hcub sl
  mate_mate := by
    rintro ⟨v, i⟩
    by_cases hv : v < n
    · have e : ((v, i) : Dart ℕ) = liftD (⟨v, hv⟩, i) := rfl
      rw [e, mateI_instC, mateI_instC, mateC_mateC]
    · rw [mateI_instC_ge G hcub sl hv, mateI_instC_ge G hcub sl hv]
  mate_vs := by
    intro d hd
    obtain ⟨a, rfl⟩ := active_eq_liftD G hcub sl hd
    rw [mateI_instC, vsI_instC, Finset.mem_range]
    exact (mateC G hcub a).1.2
  loopless := by
    intro d hd _
    obtain ⟨a, rfl⟩ := active_eq_liftD G hcub sl hd
    rw [mateI_instC]
    intro h
    exact mateC_fst_ne G hcub hloop a (Fin.ext h)
  one_dangling := by
    intro v hv i j hi _
    obtain ⟨a, ha⟩ := active_eq_liftD G hcub sl (d := (v, i)) hv
    rw [ha, mateI_instC] at hi
    exact absurd (congrArg Fin.val (congrArg Prod.fst (liftD_injective hi)))
      (fun h => mateC_fst_ne G hcub hloop a (Fin.ext h))
  mkd_mate := by intro d; rw [mkI_instC, mkI_instC]
  mkd_dangling := by intro d h; rw [mkI_instC] at h; exact absurd h (by simp)

include hloop in
theorem frameI_instC_mate (d : Fin n × Fin 3) :
    (frameI (instC G hcub sl)).mate (liftD d) = liftD (mateC G hcub d) := by
  rw [frameI_mate (frameOK_instC G hcub hloop sl), mateI_instC]

include hloop in
theorem frameI_instC_vs : (frameI (instC G hcub sl)).vs = Finset.range n := by
  rw [frameI_vs (frameOK_instC G hcub hloop sl), vsI_instC]

include hloop in
theorem frameI_instC_mkd (d : Dart ℕ) : (frameI (instC G hcub sl)).mkd d = false := by
  rw [frameI_mkd (frameOK_instC G hcub hloop sl), mkI_instC]

theorem mateC_dartC (h : HalfEdge (Fin m)) : mateC G hcub (dartC G hcub h) = dartC G hcub (flipH h) := by
  rw [mateC, halfC_dartC]

include hloop in
/-- A half-edge from `X` to its complement gives a dart of the cut. -/
theorem liftD_mem_cut {X : Finset ℕ} {h : HalfEdge (Fin m)} (h1 : ((G.vertex h : Fin n) : ℕ) ∈ X)
    (h2 : ((G.vertex (flipH h) : Fin n) : ℕ) ∉ X) :
    liftD (dartC G hcub h) ∈ (frameI (instC G hcub sl)).cut X := by
  rw [Frame.mem_cut, frameI_instC_mate G hcub hloop, mateC_dartC]
  refine ⟨h1, ?_, h2⟩
  intro he
  have := congrArg Prod.fst (liftD_injective he)
  rw [dartC_fst, dartC_fst] at this
  exact vertex_flipH_ne G hloop h this

include hloop in
/-- **Connectivity** of the initial frame. -/
theorem connected_instC (hn : 0 < n) (hcon : G.IsConnected) :
    (frameI (instC G hcub sl)).Connected := by
  rw [Frame.Connected, frameI_instC_vs G hcub hloop]
  refine ⟨⟨0, by simpa using hn⟩, fun X hXs hX hXu => ?_⟩
  by_contra hcut
  rw [Finset.not_nonempty_iff_eq_empty] at hcut
  obtain ⟨u, hu⟩ := hX
  have hun : u < n := by simpa using hXs hu
  obtain ⟨w, hwn, hw⟩ : ∃ w, w < n ∧ w ∉ X := by
    by_contra h
    push Not at h
    exact hXu (Finset.Subset.antisymm hXs fun x hx => h x (by simpa using hx))
  have key := hcon (fun v : Fin n => decide ((v : ℕ) ∈ X)) (by
    intro e
    by_contra hne
    by_cases h0 : ((G.endAt e 0 : Fin n) : ℕ) ∈ X
    · have h1 : ((G.endAt e 1 : Fin n) : ℕ) ∉ X := fun h => hne (by simp [h0, h])
      have := liftD_mem_cut G hcub hloop sl (h := (e, 0)) h0 h1
      rw [hcut] at this; simp at this
    · have h1 : ((G.endAt e 1 : Fin n) : ℕ) ∈ X := by by_contra h; exact hne (by simp [h0, h])
      have := liftD_mem_cut G hcub hloop sl (h := (e, 1)) h1 h0
      rw [hcut] at this; simp at this) ⟨u, hun⟩ ⟨w, hwn⟩
  simp [hu, hw] at key

include hloop in
/-- **Bridgelessness** of the initial frame. -/
theorem bridgeless_instC (hbr : G.IsBridgeless) : (frameI (instC G hcub sl)).Bridgeless := by
  intro X hXs hX
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hX
  have hdX : d ∈ (frameI (instC G hcub sl)).cut X := by rw [hd]; exact Finset.mem_singleton_self d
  rw [Frame.mem_cut] at hdX
  obtain ⟨hd1, -, hd2⟩ := hdX
  have hdv : d.1 ∈ vsI (instC G hcub sl) := by
    rw [← frameI_vs (frameOK_instC G hcub hloop sl)]; exact hXs hd1
  obtain ⟨a, rfl⟩ := active_eq_liftD G hcub sl hdv
  rw [frameI_instC_mate G hcub hloop] at hd2
  have hcross : ∀ h : HalfEdge (Fin m), ((G.vertex h : Fin n) : ℕ) ∈ X →
      ((G.vertex (flipH h) : Fin n) : ℕ) ∉ X → h = halfC G hcub a := by
    intro h h1 h2
    have := liftD_mem_cut G hcub hloop sl h1 h2
    rw [hd, Finset.mem_singleton] at this
    rw [← liftD_injective this, halfC_dartC]
  have hv1 : ((G.vertex (halfC G hcub a) : Fin n) : ℕ) ∈ X := by rw [vertex_halfC]; exact hd1
  have hv2 : ((G.vertex (flipH (halfC G hcub a)) : Fin n) : ℕ) ∉ X := by
    rw [← halfC_mateC, vertex_halfC]; exact hd2
  generalize halfC G hcub a = h at hv1 hv2 hcross
  obtain ⟨e, i⟩ := h
  have key := hbr e (fun v : Fin n => decide ((v : ℕ) ∈ X)) (by
    intro f hf
    by_contra hne
    by_cases h0 : ((G.endAt f 0 : Fin n) : ℕ) ∈ X
    · have h1 : ((G.endAt f 1 : Fin n) : ℕ) ∉ X := fun h1 => hne (by simp [h0, h1])
      have := hcross (f, 0) h0 (by simpa [flipH, vertex, rev_zero2] using h1)
      exact hf (congrArg Prod.fst this)
    · have h1 : ((G.endAt f 1 : Fin n) : ℕ) ∈ X := by by_contra h1; exact hne (by simp [h0, h1])
      have := hcross (f, 1) h1 (by simpa [flipH, vertex, rev_one2] using h0)
      exact hf (congrArg Prod.fst this))
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · simp only [vertex, flipH, rev_zero2] at hv1 hv2
    simp [hv1, hv2] at key
  · simp only [vertex, flipH, rev_one2] at hv1 hv2
    simp [hv1, hv2] at key

include hloop in
/-- **The presentation of the initial instance is well formed.** -/
theorem wf_instC : WF (frameI (instC G hcub sl)) (presI (instC G hcub sl)) where
  ν_eq d d' hd hd' := by
    rw [frameI_vs (frameOK_instC G hcub hloop sl)] at hd hd'
    obtain ⟨a, rfl⟩ := active_eq_liftD G hcub sl hd
    obtain ⟨b, rfl⟩ := active_eq_liftD G hcub sl hd'
    simp only [presI, nuI_instC, frameI_instC_mate G hcub hloop, frameI_instC_mkd G hcub hloop,
      and_true]
    constructor
    · intro h
      have h' : (halfC G hcub a).1 = (halfC G hcub b).1 := Fin.ext h
      have hfl : halfC G hcub b = halfC G hcub a ∨ halfC G hcub b = flipH (halfC G hcub a) := by
        generalize halfC G hcub a = h₁ at h' ⊢
        generalize halfC G hcub b = h₂ at h' ⊢
        obtain ⟨e, i⟩ := h₁
        obtain ⟨e', i'⟩ := h₂
        simp only at h'
        subst h'
        simp only [flipH, Prod.mk.injEq, true_and]
        fin_cases i <;> fin_cases i' <;> simp
      rcases hfl with hfl | hfl
      · exact Or.inl (congrArg liftD (halfC_injective G hcub hfl).symm)
      · refine Or.inr ⟨?_, ?_⟩
        · rw [mateC, ← hfl, dartC_halfC]
        · intro he
          have := congrArg Prod.fst (liftD_injective he)
          exact mateC_fst_ne G hcub hloop a this
    · rintro (h | ⟨h, -⟩)
      · rw [liftD_injective h]
      · rw [liftD_injective h, halfC_mateC]; rfl
  kp_mate _ _ h := by rw [frameI_instC_mkd G hcub hloop] at h; exact absurd h (by simp)
  μ_mate _ _ h := by rw [frameI_instC_mkd G hcub hloop] at h; exact absurd h (by simp)
  μ_eq _ _ _ _ h := by rw [frameI_instC_mkd G hcub hloop] at h; exact absurd h (by simp)
  μ_ne_ν _ _ _ _ h := by rw [frameI_instC_mkd G hcub hloop] at h; exact absurd h (by simp)
  ε_mate _ _ h := by rw [frameI_instC_mkd G hcub hloop] at h; exact absurd h (by simp)

theorem emap_sEdgeOf_lEdgeC (σ : LEdge G → F₂) (v : Fin n) (i : Fin 3) :
    emap Fin.val (sEdgeOf (lineGraph G) σ (lEdgeC G hcub v i)) =
      (s(((halfC G hcub (v, i + 1)).1 : ℕ), ((halfC G hcub (v, i + 2)).1 : ℕ)),
        σ (lEdgeC G hcub v i)) := by
  simp only [emap, sEdgeOf, lineGraph]
  congr 1
  have : ∀ q : Sym2 (HalfEdge (Fin m)),
      s((Quot.out q).1.1, (Quot.out q).2.1) = q.map Prod.fst := by
    intro q
    conv_rhs => rw [← Quot.out_eq q]
    rfl
  simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False by decide, ite_false]
  rw [this, Sym2.map_map]
  rfl

include hloop in
/-- **The signed graph of the initial instance is `(L(G), σ)`**, the vertex `e` of `L(G)`
named `(e : ℕ)`. -/
theorem HHI_instC (σ : LEdge G → F₂) :
    HHI (instC G hcub (signList G hcub σ)) = (sgOf (lineGraph G) σ).map (emap Fin.val) := by
  set I := instC G hcub (signList G hcub σ)
  rw [sgOf, Multiset.map_map, Multiset.map_eq_sum_singleton, ← Finset.sum_eq_multiset_sum,
    ← Fintype.sum_bijective _ (lEdgeC_bijective G hcub) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  unfold HHI HH
  rw [frameI_instC_vs G hcub hloop, Finset.sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Function.comp_apply, emap_sEdgeOf_lEdgeC]
  have hm0 : ∀ i : Fin 3, hm (frameI I) (presI I) ((v : ℕ), i) = 0 := fun i =>
    hm_of_not_mk _ (frameI_instC_mkd G hcub hloop _ _)
  rw [block, hm0, hm0, hm0, tri, Fin.sum_univ_three]
  have hν : ∀ i : Fin 3, (presI I).ν ((v : ℕ), i) = ((halfC G hcub (v, i)).1 : ℕ) := fun i =>
    nuI_instC G hcub _ (v, i)
  have hτ : ∀ i : Fin 3, (presI I).τ (v : ℕ) i = σ (lEdgeC G hcub v i) := fun i => by
    show tauI I v i = _
    rw [tauI_instC, getD_signList]
  simp only [add_zero, hν, hτ]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    Sym2.eq_swap (a := ((halfC G hcub (v, 2)).1 : ℕ))]
  simp only [← Multiset.singleton_add]
  abel

include hloop in
/-- **The initial instance is valid.** -/
theorem validI_instC (hn : 0 < n) (hcon : G.IsConnected) (hbr : G.IsBridgeless)
    (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) : ValidI (instC G hcub (signList G hcub σ)) := by
  refine ⟨frameOK_instC G hcub hloop _, connected_instC G hcub hloop _ hn hcon,
    bridgeless_instC G hcub hloop _ hbr, wf_instC G hcub hloop _, ?_⟩
  rw [HHI_instC G hcub hloop, sgn_map_emap, sgOf, sgn_map_sEdgeOf]
  exact hσ

theorem length_instC : (instC G hcub sl).length = n := by simp [instC]

end GraphPuzzles.EvenCycles.Algo
