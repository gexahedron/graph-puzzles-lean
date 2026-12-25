module

public import GraphPuzzles.EvenCycles.AlgoRec3
public import GraphPuzzles.EvenCycles.AlgoCDC1
public import GraphPuzzles.EvenCycles.Bridge3

@[expose] public section

/-!
# Theorem 1.3: the line graph as the initial instance

A loopless cubic `G : LoopMultigraph (Fin n) (Fin m)` is given by its edge list `encode G`.
The *slots* of a vertex `v` are its three half-edges in increasing order (`halfList`,
`slotEquiv` of `AlgoCDC1`). The edge of `L(G)` at `v` opposite to slot `i` is `lEdgeC v i`
(it joins the edges at the two other slots); `(v, i) ↦ lEdgeC v i` is a bijection onto
`E(L(G))` (`lEdgeC_bijective`). A signing `σ` of `L(G)` is given as the list `signList G σ`
of its values, `σ (lEdgeC v i)` at position `3v + i`.

`initT (encode G) n sl` computes the initial instance `instC G sl`: vertex `v` with darts at
its slots, mate = the slot of the other half of the edge, no marks, `ν` = the edge (the name of
the vertex `x_e` of `L(G)`), `τ v i` read from `sl`. It is a valid instance when `G` is
connected and bridgeless and `σ` sums to `0` (`validI_instC`), and its signed graph is that of
`(L(G), σ)`, with the vertices `e : Fin m` of `L(G)` named by `(e : ℕ)` (`HHI_instC`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles GraphPuzzles.EvenCycles LoopMultigraph Pres Timed

open scoped BigOperators

variable {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)

/-! ### Slots -/

include hcub in
theorem length_halfList3 (v : Fin n) : (halfList G v).length = 3 := by
  rw [length_halfList, hcub]

theorem slotEquiv_apply (v : Fin n) (i : Fin 3) :
    (slotEquiv G hcub v i).1 = (halfList G v)[i.1]'(by rw [length_halfList3 G hcub]; exact i.2) := by
  simp [slotEquiv, List.Nodup.getEquiv]
  rfl

theorem slotEquiv_symm_val (v : Fin n) (h : G.halfEdgesAt v) :
    (((slotEquiv G hcub v).symm h : Fin 3) : ℕ) = (halfList G v).idxOf h.1 := by
  set i := (slotEquiv G hcub v).symm h
  have hi : slotEquiv G hcub v i = h := Equiv.apply_symm_apply _ _
  have := slotEquiv_apply G hcub v i
  rw [hi] at this
  rw [this, (halfList_nodup G v).idxOf_getElem]

/-- The half-edge at slot `d.2` of `d.1`. -/
def halfC (d : Fin n × Fin 3) : HalfEdge (Fin m) := (slotEquiv G hcub d.1 d.2).1

/-- The vertex and slot of a half-edge. -/
def dartC (h : HalfEdge (Fin m)) : Fin n × Fin 3 :=
  (G.vertex h, (slotEquiv G hcub (G.vertex h)).symm ⟨h, rfl⟩)

theorem vertex_halfC (d : Fin n × Fin 3) : G.vertex (halfC G hcub d) = d.1 :=
  (slotEquiv G hcub d.1 d.2).2

theorem halfC_dartC (h : HalfEdge (Fin m)) : halfC G hcub (dartC G hcub h) = h := by
  exact congrArg (fun u : G.halfEdgesAt (G.vertex h) => u.1)
    ((slotEquiv G hcub (G.vertex h)).apply_symm_apply ⟨h, rfl⟩)

theorem dartC_eq {v : Fin n} (u : G.halfEdgesAt v) :
    dartC G hcub u.1 = (v, (slotEquiv G hcub v).symm u) := by
  obtain ⟨h, rfl⟩ := u
  rfl

theorem dartC_halfC (d : Fin n × Fin 3) : dartC G hcub (halfC G hcub d) = d := by
  rw [halfC, dartC_eq]
  simp

theorem halfC_injective : Function.Injective (halfC G hcub) := fun d d' h => by
  rw [← dartC_halfC G hcub d, h, dartC_halfC]

theorem dartC_fst (h : HalfEdge (Fin m)) : (dartC G hcub h).1 = G.vertex h := rfl

/-- The mate dart: the slot of the other half of the edge. -/
def mateC (d : Fin n × Fin 3) : Fin n × Fin 3 := dartC G hcub (flipH (halfC G hcub d))

theorem mateC_mateC (d : Fin n × Fin 3) : mateC G hcub (mateC G hcub d) = d := by
  simp [mateC, halfC_dartC, flipH_flipH, dartC_halfC]

theorem halfC_mateC (d : Fin n × Fin 3) :
    halfC G hcub (mateC G hcub d) = flipH (halfC G hcub d) := halfC_dartC _ _ _

variable (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)

include hloop in
theorem mateC_fst_ne (d : Fin n × Fin 3) : (mateC G hcub d).1 ≠ d.1 := by
  rw [mateC, dartC_fst, ← vertex_halfC G hcub d]
  exact vertex_flipH_ne G hloop _

/-! ### The edges of `L(G)` -/

/-- The edge of `L(G)` at `v` opposite to slot `i`. -/
def lEdgeC (v : Fin n) (i : Fin 3) : LEdge G :=
  ⟨s(halfC G hcub (v, i + 1), halfC G hcub (v, i + 2)), by
    refine ⟨?_, ?_⟩
    · rw [Sym2.mk_isDiag_iff]
      intro h
      have := halfC_injective G hcub h
      simp only [Prod.mk.injEq, true_and] at this
      exact (Pres.fin3_ne i).2.2 this.symm
    · intro a ha b hb
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl <;>
        simp only [vertex_halfC]⟩

theorem lEdgeC_bijective : Function.Bijective fun p : Fin n × Fin 3 => lEdgeC G hcub p.1 p.2 := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have h' := congrArg Subtype.val h
    simp only [lEdgeC] at h'
    have hvw : v = w := by
      have := vertex_halfC G hcub (v, i + 1)
      rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        · rw [h1, vertex_halfC] at this; exact this.symm
    subst hvw
    rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := halfC_injective G hcub h1
      simp only [Prod.mk.injEq, true_and, add_left_inj] at this
      rw [this]
    · have e1 := halfC_injective G hcub h1
      have e2 := halfC_injective G hcub h2
      simp only [Prod.mk.injEq, true_and] at e1 e2
      exact absurd e2 (fin3_swap_absurd i j e1)
  · rintro ⟨q, hq, hv⟩
    induction q using Sym2.ind with
    | mk a b =>
      have hab : a ≠ b := fun h => hq (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hvab := hv a (Sym2.mem_mk_left _ _) b (Sym2.mem_mk_right _ _)
      set v := G.vertex a
      have ha : a = halfC G hcub (v, (dartC G hcub a).2) := by
        conv_lhs => rw [← halfC_dartC G hcub a]
        rfl
      have hb : b = halfC G hcub (v, (dartC G hcub b).2) := by
        conv_lhs => rw [← halfC_dartC G hcub b]
        rw [show dartC G hcub b = (v, (dartC G hcub b).2) from Prod.ext hvab.symm rfl]
      have hne : (dartC G hcub a).2 ≠ (dartC G hcub b).2 := fun h => hab (by rw [ha, hb, h])
      obtain ⟨i, hi⟩ := fin3_pair_index _ _ hne
      refine ⟨(v, i), ?_⟩
      apply Subtype.ext
      simp only [lEdgeC]
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ha, hb, h1, h2]
      · rw [ha, hb, h1, h2, Sym2.eq_swap]

/-- **The input encoding of a signing** `σ` of `L(G)`: `σ (lEdgeC v i)` at position `3v + i`. -/
noncomputable def signList (σ : LEdge G → F₂) : List F₂ :=
  (List.finRange n).flatMap fun v => [σ (lEdgeC G hcub v 0), σ (lEdgeC G hcub v 1),
    σ (lEdgeC G hcub v 2)]

theorem getD_flatMap_three {α β : Type*} (L : List α) (f g h : α → β) (d : β) (k : ℕ)
    (hk : k < L.length) (i : ℕ) (hi : i < 3) :
    (L.flatMap fun a => [f a, g a, h a]).getD (3 * k + i) d =
      [f L[k], g L[k], h L[k]].getD i d := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    cases k with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp; omega)]
    | succ k =>
      simp only [List.flatMap_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD] at ih ⊢
      rw [List.getElem?_append_right (by simp; omega)]
      rw [show 3 * (k + 1) + i - [f a, g a, h a].length = 3 * k + i by simp; omega]
      exact ih k (by simpa using hk)

theorem getD_signList (σ : LEdge G → F₂) (v : Fin n) (i : Fin 3) :
    (signList G hcub σ).getD (3 * v + i) 0 = σ (lEdgeC G hcub v i) := by
  unfold signList
  rw [getD_flatMap_three _ _ _ _ _ v (by simp) i i.2]
  simp only [List.getElem_finRange]
  fin_cases i <;> rfl

/-! ### The initial instance -/

/-- The record of a dart of `G`. -/
def drC (d : Fin n × Fin 3) : DR :=
  ⟨(mateC G hcub d).1, (mateC G hcub d).2, false, (halfC G hcub d).1, 0, 0, 0⟩

/-- The record of a vertex of `G`, with the signs read from `sl`. -/
def recC (sl : List F₂) (v : Fin n) : VR :=
  ⟨v, drC G hcub (v, 0), drC G hcub (v, 1), drC G hcub (v, 2), sl.getD (3 * v) 0,
    sl.getD (3 * v + 1) 0, sl.getD (3 * v + 2) 0⟩

/-- **The initial instance** of `(L(G), σ)`, `σ` given by the list `sl`. -/
def instC (sl : List F₂) : Inst := (List.finRange n).map (recC G hcub sl)

/-- A number modulo `3` as a slot. -/
def f3 (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by decide)⟩

/-- The record of dart `i` of `v`, computed from the encoding. -/
def drN (es : List (ℕ × ℕ)) (v i : ℕ) : DR :=
  let h := (halfN es v).getD i (0, 0)
  let h' := (h.1, 1 - h.2)
  let w := endN es h'.1 h'.2
  ⟨w, f3 ((halfN es w).idxOf h'), false, h.1, 0, 0, 0⟩

/-- The record of `v`, computed from the encoding. -/
def recN (es : List (ℕ × ℕ)) (sl : List F₂) (v : ℕ) : VR :=
  ⟨v, drN es v 0, drN es v 1, drN es v 2, sl.getD (3 * v) 0, sl.getD (3 * v + 1) 0,
    sl.getD (3 * v + 2) 0⟩

/-- **The program**: the initial instance from the edge list and the sign list. Each record
needs four scans of the `2m` half-edges (`halfN`, each lookup charged `m + 1`) and three reads
of `sl`; this is charged in bulk. -/
def initT (es : List (ℕ × ℕ)) (n : ℕ) (sl : List F₂) : Timed Inst := do
  let vs ← trange n
  tmap (fun v => charge (8 * (es.length + 1) ^ 2 + 3 * (sl.length + 1)) (recN es sl v)) vs

theorem cost_initT_le (es : List (ℕ × ℕ)) (n : ℕ) (sl : List F₂) :
    (initT es n sl).cost ≤ n + 1 + n * (8 * (es.length + 1) ^ 2 + 3 * (sl.length + 1) + 1) := by
  unfold initT
  simp only [cost_bind, cost_trange, val_trange]
  have := cost_tmap_le (fun v => charge (8 * (es.length + 1) ^ 2 + 3 * (sl.length + 1))
    (recN es sl v)) (8 * (es.length + 1) ^ 2 + 3 * (sl.length + 1)) (List.range n)
    (fun _ _ => le_rfl)
  simp only [List.length_range] at this
  omega

theorem halfN_getD (v : Fin n) (i : Fin 3) :
    (halfN (encode G) v).getD i (0, 0) = (((halfC G hcub (v, i)).1 : ℕ), ((halfC G hcub (v, i)).2 : ℕ)) := by
  rw [halfN_encode, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [length_halfList3 G hcub]; exact i.2)]
  simp only [Option.map_some, Option.getD_some, halfC]
  rw [slotEquiv_apply]

theorem idxOf_map_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β}
    (hf : Function.Injective f) {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  have hlt : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have hnd : (l.map f).Nodup := hl.map hf
  have h1 : (l.map f)[l.idxOf a]'(by simpa using hlt) = f a := by
    rw [List.getElem_map, List.getElem_idxOf]
  rw [← h1, hnd.idxOf_getElem]

theorem fin2_rev_val (j : Fin 2) : ((Fin.rev j : Fin 2) : ℕ) = 1 - (j : ℕ) := by
  fin_cases j <;> rfl

theorem drN_encode (v : Fin n) (i : Fin 3) :
    drN (encode G) v i = drC G hcub (v, i) := by
  unfold drN drC
  rw [halfN_getD G hcub v i]
  simp only
  have hflip : (((halfC G hcub (v, i)).1 : ℕ), 1 - ((halfC G hcub (v, i)).2 : ℕ)) =
      (((flipH (halfC G hcub (v, i))).1 : ℕ), ((flipH (halfC G hcub (v, i))).2 : ℕ)) := by
    simp [flipH]
  set h := flipH (halfC G hcub (v, i)) with hh
  have hw : endN (encode G) (h.1 : ℕ) (h.2 : ℕ) = ((mateC G hcub (v, i)).1 : ℕ) := by
    rw [mateC, ← hh, dartC_fst]
    unfold endN
    rw [getD_encode]
    obtain ⟨e, j⟩ := h
    fin_cases j <;> rfl
  have hidx : (halfN (encode G) ((mateC G hcub (v, i)).1 : ℕ)).idxOf ((h.1 : ℕ), (h.2 : ℕ)) =
      ((mateC G hcub (v, i)).2 : ℕ) := by
    rw [halfN_encode]
    have hmem : h ∈ halfList G (G.vertex h) := (mem_halfList G _ h).mpr rfl
    rw [mateC, ← hh, dartC_fst,
      idxOf_map_inj (f := fun h : Fin m × Fin 2 => ((h.1 : ℕ), (h.2 : ℕ)))
        (fun a b hab => by
          simp only [Prod.mk.injEq] at hab
          exact Prod.ext (Fin.ext hab.1) (Fin.ext hab.2)) (halfList_nodup G _) hmem]
    exact (slotEquiv_symm_val G hcub (G.vertex h) ⟨h, rfl⟩).symm
  have hw' : endN (encode G) ((halfC G hcub (v, i)).1 : ℕ) (1 - ((halfC G hcub (v, i)).2 : ℕ)) =
      ((mateC G hcub (v, i)).1 : ℕ) := by
    rw [Prod.mk.injEq] at hflip; rw [hflip.1, hflip.2]; exact hw
  rw [hw', hflip, hidx]
  congr 1
  apply Fin.ext
  simp only [f3, Nat.mod_eq_of_lt (mateC G hcub (v, i)).2.2]

theorem recN_encode (sl : List F₂) (v : Fin n) : recN (encode G) sl v = recC G hcub sl v := by
  unfold recN recC
  show VR.mk _ (drN _ _ ((0 : Fin 3) : ℕ)) (drN _ _ ((1 : Fin 3) : ℕ)) (drN _ _ ((2 : Fin 3) : ℕ))
    _ _ _ = _
  rw [drN_encode G hcub v 0, drN_encode G hcub v 1, drN_encode G hcub v 2]

theorem val_initT (sl : List F₂) : (initT (encode G) n sl).val = instC G hcub sl := by
  simp only [initT, val_bind, val_trange, val_tmap, val_charge, instC]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun v _ => recN_encode G hcub sl v

end GraphPuzzles.EvenCycles.Algo
