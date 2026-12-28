module

public import GraphPuzzles.SignedFlowSix.Statements

@[expose] public section

/-!
# Structure of the pieces and of rings: general lemmas

Degrees as double sums over edges and ends, and the effect of `frame` and of `ring` on degrees,
connectivity and bridgelessness.
-/

namespace GraphPuzzles.SignedFlowSix.Struct

open LoopMultigraph

/-- The degree as a double sum over the edges and their two ends. -/
theorem degree_eq_sum (S : SG) (v : S.V) :
    S.graph.degree v = ∑ e, ∑ i, if S.graph.endAt e i = v then 1 else 0 := by
  rw [← Fintype.sum_prod_type', ← Finset.card_filter]
  exact Fintype.card_subtype _

/-- In a cyclic sequence of Booleans, equality at all steps but one gives equality at the
remaining step. -/
theorem rotate_step {k : ℕ} (g : Fin k → Bool) (j : Fin k)
    (h : ∀ i, i ≠ j → g i = g (finRotate k i)) : g j = g (finRotate k j) := by
  have hs : ∑ i, (g (finRotate k i)).toNat = ∑ i, (g i).toNat :=
    Equiv.sum_comp (finRotate k) fun i ↦ (g i).toNat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (a := j) (f := fun i ↦ (g i).toNat) _ (Finset.mem_univ j)] at hs
  have he : ∑ i ∈ Finset.univ.erase j, (g (finRotate k i)).toNat =
      ∑ i ∈ Finset.univ.erase j, (g i).toNat :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← h i (Finset.ne_of_mem_erase hi)]
  rw [he] at hs
  have := Nat.add_right_cancel hs
  revert this
  cases g j <;> cases g (finRotate k j) <;> simp

/-- A cyclic sequence of Booleans that is constant along all steps is constant. -/
theorem rotate_const {k : ℕ} (g : Fin k → Bool)
    (h : ∀ i, g i = g (finRotate k i)) (i j : Fin k) : g i = g j := by
  cases k with
  | zero => exact i.elim0
  | succ n =>
    have h0 : ∀ i : Fin (n + 1), g i = g 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [← ih, h i.castSucc, finRotate_apply, Fin.coeSucc_eq_succ]
    rw [h0 i, h0 j]

/-! ### Rings -/

section Ring

variable {k : ℕ} {P : Fin k → TT}

theorem ring_connected (hP : ∀ i, (P i).S.IsConnected) : (ring k P).IsConnected := by
  intro c hc
  have hin : ∀ i (v w : (P i).S.V), c ⟨i, v⟩ = c ⟨i, w⟩ := fun i ↦
    hP i (fun v ↦ c ⟨i, v⟩) fun e ↦ hc (.inl ⟨i, e⟩)
  have hg := rotate_const (fun i ↦ c ⟨i, (P i).f⟩) fun i ↦
    (hc (.inr i)).trans (hin (finRotate k i) _ _)
  rintro ⟨i, v⟩ ⟨j, w⟩
  exact (hin i v _).trans ((hg i j).trans (hin j _ w))

theorem ring_bridgeless (hP : ∀ i, (P i).S.IsConnected) (hB : ∀ i, (P i).S.IsBridgeless) :
    (ring k P).IsBridgeless := by
  rintro (⟨i, e⟩ | j) c hc
  · exact hB i e (fun v ↦ c ⟨i, v⟩) fun f hf ↦ hc (.inl ⟨i, f⟩) fun h ↦ hf
      (sigma_mk_injective (β := fun i ↦ (P i).S.E) (Sum.inl.inj h))
  · have hin : ∀ i (v w : (P i).S.V), c ⟨i, v⟩ = c ⟨i, w⟩ := fun i ↦
      hP i (fun v ↦ c ⟨i, v⟩) fun e ↦ hc (.inl ⟨i, e⟩) Sum.inl_ne_inr
    exact (rotate_step (fun i ↦ c ⟨i, (P i).f⟩) j fun i hi ↦
      (hc (.inr i) fun h ↦ hi (Sum.inr.inj h)).trans (hin (finRotate k i) _ _)).trans
        (hin (finRotate k j) _ _)

theorem ring_degree (i : Fin k) (v : (P i).S.V) :
    (ring k P).graph.degree ⟨i, v⟩ = (P i).S.graph.degree v +
      ((if v = (P i).s then 1 else 0) + (if v = (P i).f then 1 else 0)) := by
  have key : ∀ (a : ∀ j, (P j).S.V),
      (∑ j, if (⟨j, a j⟩ : Σ j, (P j).S.V) = ⟨i, v⟩ then 1 else 0) =
        if v = a i then 1 else 0 := by
    intro a
    rw [Finset.sum_eq_single i]
    · simp [eq_comm]
    · intro j _ hj
      exact ite_eq_right fun h ↦ hj (congrArg Sigma.fst h)
    · simp
  have hrot := (Equiv.sum_comp (finRotate k) fun j ↦
    if (⟨j, (P j).s⟩ : Σ j, (P j).S.V) = ⟨i, v⟩ then 1 else 0).trans (key fun j ↦ (P j).s)
  have hpiece : (∑ x : Σ j, (P j).S.E, ∑ t,
      if (⟨x.1, (P x.1).S.graph.endAt x.2 t⟩ : Σ j, (P j).S.V) = ⟨i, v⟩ then 1 else 0) =
        (P i).S.graph.degree v := by
    rw [degree_eq_sum, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun t _ ↦
        ite_eq_right fun h ↦ hj (congrArg Sigma.fst h)
    · simp
  rw [← hpiece, ← hrot, ← key fun j ↦ (P j).f, add_comm (∑ j, _) (∑ j, _),
    ← Finset.sum_add_distrib]
  refine (degree_eq_sum _ _).trans ?_
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) rfl ?_)
  exact Finset.sum_congr rfl fun j _ ↦ Fin.sum_univ_two _

end Ring

/-! ### Frames -/

section Frame

variable {P Q : TT}

theorem frame_connected (hP : P.S.IsConnected) (hQ : Q.S.IsConnected) :
    (frame P Q).S.IsConnected := by
  intro c hc
  have h1 := hP (fun v ↦ c (.inr (.inl v))) fun e ↦ hc (.inr (.inl e))
  have h2 := hQ (fun v ↦ c (.inr (.inr v))) fun e ↦ hc (.inr (.inr e))
  have e0 : c (.inl 0) = c (.inl 1) := hc (.inl 0)
  have e1 : c (.inl 0) = c (.inl 3) := hc (.inl 1)
  have e2 : c (.inl 1) = c (.inl 2) := hc (.inl 2)
  have e4 : c (.inl 1) = c (.inr (.inl P.s)) := hc (.inl 4)
  have e6 : c (.inr (.inr Q.f)) = c (.inl 3) := hc (.inl 6)
  have h : ∀ u, c u = c (.inl 0) := by
    rintro (u | u | u)
    · fin_cases u
      · rfl
      · exact e0.symm
      · exact (e0.trans e2).symm
      · exact e1.symm
    · exact (h1 u P.s).trans (e0.trans e4).symm
    · exact (h2 u Q.f).trans (e6.trans e1.symm)
  exact fun u w ↦ (h u).trans (h w).symm

theorem frame_bridgeless (hP : P.S.IsConnected) (hQ : Q.S.IsConnected)
    (hP' : P.S.IsBridgeless) (hQ' : Q.S.IsBridgeless) : (frame P Q).S.IsBridgeless := by
  rintro (j | e | e) c hc
  · have h1 : c (.inr (.inl P.s)) = c (.inr (.inl P.f)) :=
      hP (fun v ↦ c (.inr (.inl v))) (fun e ↦ hc (.inr (.inl e)) Sum.inr_ne_inl) _ _
    have h2 : c (.inr (.inr Q.s)) = c (.inr (.inr Q.f)) :=
      hQ (fun v ↦ c (.inr (.inr v))) (fun e ↦ hc (.inr (.inr e)) Sum.inr_ne_inl) _ _
    have h (i : Fin 7) (hi : i ≠ j) : c (frameEnd P Q i 0) = c (frameEnd P Q i 1) :=
      hc (.inl i) fun h ↦ hi (Sum.inl.inj h)
    change c (frameEnd P Q j 0) = c (frameEnd P Q j 1)
    have e0 : 0 ≠ j → c (.inl 0) = c (.inl 1) := h 0
    have e1 : 1 ≠ j → c (.inl 0) = c (.inl 3) := h 1
    have e2 : 2 ≠ j → c (.inl 1) = c (.inl 2) := h 2
    have e3 : 3 ≠ j → c (.inl 3) = c (.inl 2) := h 3
    have e4 : 4 ≠ j → c (.inl 1) = c (.inr (.inl P.s)) := h 4
    have e5 : 5 ≠ j → c (.inr (.inl P.f)) = c (.inr (.inr Q.s)) := h 5
    have e6 : 6 ≠ j → c (.inr (.inr Q.f)) = c (.inl 3) := h 6
    clear h hc
    fin_cases j
    · change c (.inl 0) = c (.inl 1)
      rw [e1 (by decide), e3 (by decide), e2 (by decide)]
    · change c (.inl 0) = c (.inl 3)
      rw [e0 (by decide), e3 (by decide), e2 (by decide)]
    · change c (.inl 1) = c (.inl 2)
      rw [← e0 (by decide), e1 (by decide), e3 (by decide)]
    · change c (.inl 3) = c (.inl 2)
      rw [← e1 (by decide), e0 (by decide), e2 (by decide)]
    · change c (.inl 1) = c (.inr (.inl P.s))
      rw [← e0 (by decide), e1 (by decide), h1, e5 (by decide), h2, e6 (by decide)]
    · change c (.inr (.inl P.f)) = c (.inr (.inr Q.s))
      rw [← h1, ← e4 (by decide), h2, e6 (by decide), ← e0 (by decide), e1 (by decide)]
    · change c (.inr (.inr Q.f)) = c (.inl 3)
      rw [← h2, ← e5 (by decide), ← h1, ← e4 (by decide), ← e0 (by decide), e1 (by decide)]
  · exact hP' e (fun v ↦ c (.inr (.inl v))) fun f hf ↦
      hc (.inr (.inl f)) fun h ↦ hf (Sum.inl.inj (Sum.inr.inj h))
  · exact hQ' e (fun v ↦ c (.inr (.inr v))) fun f hf ↦
      hc (.inr (.inr f)) fun h ↦ hf (Sum.inr.inj (Sum.inr.inj h))

/-- The degree in a frame as a sum over the three kinds of edges. -/
theorem frame_degree_sum (v : Fin 4 ⊕ (P.S.V ⊕ Q.S.V)) :
    (frame P Q).S.graph.degree v =
      (∑ j, ∑ t, if frameEnd P Q j t = v then 1 else 0) +
      ((∑ e, ∑ t, if (.inr (.inl (P.S.graph.endAt e t)) : Fin 4 ⊕ (P.S.V ⊕ Q.S.V)) = v
          then 1 else 0) +
       ∑ e, ∑ t, if (.inr (.inr (Q.S.graph.endAt e t)) : Fin 4 ⊕ (P.S.V ⊕ Q.S.V)) = v
          then 1 else 0) := by
  exact (degree_eq_sum _ _).trans <|
    (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) rfl (Fintype.sum_sum_type _))

theorem frame_degree_inl (j : Fin 4) :
    (frame P Q).S.graph.degree (.inl j) = if j = 0 ∨ j = 2 then 2 else 3 := by
  refine (frame_degree_sum _).trans ?_
  fin_cases j <;> simp [-Finset.sum_boole, Fin.sum_univ_seven, Fin.sum_univ_two, frameEnd]

theorem frame_degree_left (v : P.S.V) :
    (frame P Q).S.graph.degree (.inr (.inl v)) = P.S.graph.degree v +
      ((if v = P.s then 1 else 0) + (if v = P.f then 1 else 0)) := by
  refine (frame_degree_sum _).trans ?_
  rw [degree_eq_sum]
  simp only [eq_comm (a := v)]
  simp [-Finset.sum_boole, Fin.sum_univ_seven, Fin.sum_univ_two, frameEnd]
  omega

theorem frame_degree_right (v : Q.S.V) :
    (frame P Q).S.graph.degree (.inr (.inr v)) = Q.S.graph.degree v +
      ((if v = Q.s then 1 else 0) + (if v = Q.f then 1 else 0)) := by
  refine (frame_degree_sum _).trans ?_
  rw [degree_eq_sum]
  simp only [eq_comm (a := v)]
  simp [-Finset.sum_boole, Fin.sum_univ_seven, Fin.sum_univ_two, frameEnd]
  omega

end Frame

end GraphPuzzles.SignedFlowSix.Struct
