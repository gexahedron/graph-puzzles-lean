module

public import GraphPuzzles.SignedFlowSix.ReplStructBasic

@[expose] public section

/-!
# The copies `H_v` in the graph `G^H`

Incidence sums at a vertex of `replace G H o b hb num`, and the cubic, connected and bridgeless
parts of Proposition 6.1 (i) of *Graph Puzzles V.7*.
-/

namespace GraphPuzzles.SignedFlowSix.ReplStruct

open LoopMultigraph

variable {G H : SG} {o : H.V} {b : Fin 3 → H.E × Fin 2} {hb : H.IsStar o b}
  {num : G.E × Fin 2 → Fin 3}

/-- The incidence sum of a star edge at a vertex other than the centre. -/
theorem star_edge_ends_sum {M : Type*} [AddCommMonoid M] (hb : H.IsStar o b) (j : Fin 3)
    {w : H.V} (hw : w ≠ o) (m : M) :
    ∑ i, (if H.graph.endAt (b j).1 i = w then m else 0) =
      if H.otherEnd (b j) = w then m else 0 := by
  rw [Finset.sum_eq_single (Fin.rev (b j).2) _ (by simp)]
  · rfl
  · intro i _ hi
    rcases star_ends hb j i with h | h
    · rw [h.1]
      exact ite_eq_right hw.symm
    · exact absurd h.2 hi

/-- The copy in `H_v` of the vertex `w` of `H - o`. -/
def vtx (G H : SG) (o : H.V) (b : Fin 3 → H.E × Fin 2) (hb : H.IsStar o b)
    (num : G.E × Fin 2 → Fin 3) (v : G.V) (w : {w : H.V // w ≠ o}) :
    (replace G H o b hb num).V := (v, w)

/-- The incidence sum at the vertex `(v, w)` of `G^H` is the incidence sum at `w` in `H`, where
the star edges at `o` stand for the edges attached to the copy `H_v`. -/
theorem incidence_sum {M : Type*} [AddCommMonoid M] {v : G.V} {a : Fin 3 → G.E × Fin 2}
    (ha : G.IsStar v a) (hn : ∀ i, num (a i) = i) (x : (replace G H o b hb num).E → M)
    (y : H.E → M) (hy1 : ∀ e h, y e = x (.inr (v, ⟨e, h⟩)))
    (hy2 : ∀ j, y (b j).1 = x (.inl (a j).1)) (w : {w : H.V // w ≠ o}) :
    ∑ f, ∑ i, (if (replace G H o b hb num).graph.endAt f i = vtx G H o b hb num v w then x f else 0) =
      ∑ e, ∑ i, (if H.graph.endAt e i = w.1 then y e else 0) := by
  rw [star_edge_sum hb]
  refine (Fintype.sum_sum_type _).trans ?_
  rw [add_comm]
  congr 1
  · refine (Fintype.sum_prod_type _).trans ?_
    rw [Finset.sum_eq_single v _ fun h ↦ absurd (Finset.mem_univ v) h]
    · refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hy1 e.1 e.2]
      refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
      exact ⟨fun h ↦ congrArg Subtype.val (congrArg Prod.snd h),
        fun h ↦ Prod.ext rfl (Subtype.ext h)⟩
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ ?_
      exact hv' (congrArg Prod.fst h)
  · have h1 := star_ends_sum ha
      (fun e i ↦ if H.otherEnd (b (num (e, i))) = w.1 then x (.inl e) else 0)
    refine Eq.trans ?_ (h1.trans ?_)
    · refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ite_and]
      refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
      exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Subtype.val (congrArg Prod.snd h)⟩,
        fun h ↦ Prod.ext h.1 (Subtype.ext h.2)⟩
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_edge_ends_sum hb j w.2, hy2 j]
      simp only [Prod.mk.eta, hn]

/-- `G^H` is cubic. -/
theorem replace_isCubic (hGc : G.IsCubic) (hGb : G.IsBridgeless) (hn : G.IsNumbering num)
    (hHc : H.IsCubic) : (replace G H o b hb num).IsCubic := by
  rintro ⟨v, w⟩
  change (replace G H o b hb num).graph.degree (vtx G H o b hb num v w) = 3
  obtain ⟨a, ha, hna⟩ := exists_star hGc (no_loop hGc hGb) hn v
  rw [degree_eq, ← hHc w.1, degree_eq H]
  exact incidence_sum ha hna (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ rfl) (fun _ ↦ rfl) w

/-- A colouring of `G^H` that is constant along the edges of the copy `H_v` is constant on
that copy. -/
theorem copy_const (hHconn : H.IsConnected) (hHb : H.IsBridgeless)
    (c : (replace G H o b hb num).V → Bool) (v : G.V)
    (hc : ∀ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o},
      c (v, ⟨H.graph.endAt e.1 0, e.2 0⟩) = c (v, ⟨H.graph.endAt e.1 1, e.2 1⟩))
    (w w' : {w : H.V // w ≠ o}) : c (v, w) = c (v, w') := by
  have h := delete_connected hHconn hHb hb
    (fun z ↦ if hz : z ≠ o then c (v, ⟨z, hz⟩) else false)
    (fun e he ↦ by
      simp only [dite_eq_left (he 0), dite_eq_left (he 1)]
      exact hc ⟨e, he⟩) w.2 w'.2
  simpa only [dite_eq_left w.2, dite_eq_left w'.2] using h

/-- `G^H` is connected. -/
theorem replace_isConnected (hGconn : G.IsConnected) (hHconn : H.IsConnected)
    (hHb : H.IsBridgeless) : (replace G H o b hb num).IsConnected := by
  intro c hc
  have hcopy := fun v ↦ copy_const hHconn hHb c v fun e ↦ hc (.inr (v, e))
  have h := hGconn (fun v ↦ c (v, ⟨H.otherEnd (b 0), hb.noLoop 0⟩)) fun e ↦
    (hcopy _ _ _).trans ((hc (.inl e)).trans (hcopy _ _ _))
  rintro ⟨v, w⟩ ⟨v', w'⟩
  exact (hcopy _ _ _).trans ((h v v').trans (hcopy _ _ _))

/-- `G^H` is bridgeless. -/
theorem replace_isBridgeless (hGc : G.IsCubic) (hGconn : G.IsConnected) (hGb : G.IsBridgeless)
    (hn : G.IsNumbering num) (hHconn : H.IsConnected) (hHb : H.IsBridgeless) :
    (replace G H o b hb num).IsBridgeless := by
  intro g c hc
  set z : {w : H.V // w ≠ o} := ⟨H.otherEnd (b 0), hb.noLoop 0⟩ with hz
  rcases g with e | ⟨v, e⟩
  · have hcopy := fun v ↦ copy_const hHconn hHb c v fun e ↦ hc (.inr (v, e)) Sum.inr_ne_inl
    have h := hGb e (fun v ↦ c (v, z)) fun f hf ↦
      (hcopy _ _ _).trans ((hc (.inl f) fun h ↦ hf (Sum.inl.inj h)).trans (hcopy _ _ _))
    exact (hcopy _ _ _).trans (h.trans (hcopy _ _ _))
  · obtain ⟨a, ha, hna⟩ := exists_star hGc (no_loop hGc hGb) hn v
    have hcopy : ∀ u, u ≠ v → ∀ w w', c (u, w) = c (u, w') := fun u hu ↦
      copy_const hHconn hHb c u fun f ↦ hc (.inr (u, f)) fun h ↦
        hu (congrArg Prod.fst (Sum.inr.inj h))
    set K := c (G.otherEnd (a 0), z) with hK
    have hout : ∀ u, u ≠ v → ∀ w, c (u, w) = K := by
      intro u hu w
      rw [hcopy u hu w z]
      exact delete_connected hGconn hGb ha (fun u ↦ c (u, z)) (fun f hf ↦
        (hcopy _ (hf 0) _ _).trans ((hc (.inl f) Sum.inl_ne_inr).trans (hcopy _ (hf 1) _ _)))
        hu (ha.noLoop 0)
    have hatt : ∀ j, c (v, ⟨H.otherEnd (b j), hb.noLoop j⟩) = K := by
      intro j
      have h1 : ∀ i, (replace G H o b hb num).graph.endAt (.inl (a j).1) i =
          (G.graph.endAt (a j).1 i, ⟨H.otherEnd (b (num ((a j).1, i))), hb.noLoop _⟩) :=
        fun _ ↦ rfl
      have h2 : c ((replace G H o b hb num).graph.endAt (.inl (a j).1) (a j).2) =
          c ((replace G H o b hb num).graph.endAt (.inl (a j).1) (Fin.rev (a j).2)) := by
        have h3 := hc (.inl (a j).1) Sum.inl_ne_inr
        rcases fin2_cases (a j).2 with h | h
        · rw [h]; exact h3
        · rw [h]; exact h3.symm
      have h4 : (replace G H o b hb num).graph.endAt (.inl (a j).1) (a j).2 =
          (v, ⟨H.otherEnd (b j), hb.noLoop j⟩) := by
        rw [h1]
        exact Prod.ext (ha.atVertex j) (Subtype.ext (by simp only [Prod.mk.eta, hna]))
      rw [← h4, h2, h1]
      exact hout _ (ha.noLoop j) _
    set d : H.V → Bool := fun w ↦ if hw : w ≠ o then c (v, ⟨w, hw⟩) else K with hd
    have hdo : d o = K := by simp [hd]
    have hdn : ∀ w (hw : w ≠ o), d w = c (v, ⟨w, hw⟩) := fun w hw ↦ by
      simp only [hd, dite_eq_left hw]
    have h := hHb e.1 d fun f hf ↦ by
      by_cases hav : ∀ i, H.graph.endAt f i ≠ o
      · rw [hdn _ (hav 0), hdn _ (hav 1)]
        exact hc (.inr (v, ⟨f, hav⟩)) fun h ↦
          hf (congrArg Subtype.val (congrArg Prod.snd (Sum.inr.inj h)))
      · obtain ⟨j, rfl⟩ := (star_edge_iff hb f).mp hav
        have hall : ∀ i, d (H.graph.endAt (b j).1 i) = K := by
          intro i
          rcases star_ends hb j i with h | h
          · rw [h.1, hdo]
          · rw [h.1, hdn _ (hb.noLoop j), hatt j]
        rw [hall, hall]
    rw [hdn _ (e.2 0), hdn _ (e.2 1)] at h
    exact h

end GraphPuzzles.SignedFlowSix.ReplStruct
