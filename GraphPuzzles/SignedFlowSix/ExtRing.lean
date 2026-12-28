module

public import GraphPuzzles.SignedFlowSix.ExtBasic

@[expose] public section

/-!
# Degrees and parallel edges in rings of pieces (lane `ext`)
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Ext

open LoopMultigraph

/-- Every vertex has degree 3 if one more edge end is added at the entrance and at the exit. -/
def TTCubic (P : TT) : Prop :=
  ∀ v, P.S.graph.degree v + ((if P.s = v then 1 else 0) + (if P.f = v then 1 else 0)) = 3

theorem ttCubic_digon : TTCubic digon := by
  intro v
  rw [degree_eq_sum]
  change Fin 2 at v
  revert v
  decide

theorem degree_frame (P Q : TT) (x : Fin 4 ⊕ (P.S.V ⊕ Q.S.V)) :
    (frame P Q).S.graph.degree x =
      ∑ i : Fin 7, ((if frameEnd P Q i 0 = x then 1 else 0) +
        (if frameEnd P Q i 1 = x then 1 else 0)) +
      (∑ e : P.S.E, ((if .inr (.inl (P.S.graph.endAt e 0)) = x then 1 else 0) +
        (if .inr (.inl (P.S.graph.endAt e 1)) = x then 1 else 0)) +
      ∑ e : Q.S.E, ((if .inr (.inr (Q.S.graph.endAt e 0)) = x then 1 else 0) +
        (if .inr (.inr (Q.S.graph.endAt e 1)) = x then 1 else 0))) :=
  (degree_eq_sum (frame P Q).S x).trans
    ((Fintype.sum_sum_type _).trans (congrArg _ (Fintype.sum_sum_type _)))

theorem degree_frame_inl (P Q : TT) (j : Fin 4) :
    (frame P Q).S.graph.degree (Sum.inl j) =
      ∑ i : Fin 7, ((if frameEnd P Q i 0 = Sum.inl j then 1 else 0) +
        (if frameEnd P Q i 1 = Sum.inl j then 1 else 0)) := by
  rw [degree_frame]
  simp

theorem degree_frame_left (P Q : TT) (v : P.S.V) :
    (frame P Q).S.graph.degree (Sum.inr (Sum.inl v)) =
      P.S.graph.degree v + ((if P.s = v then 1 else 0) + (if P.f = v then 1 else 0)) := by
  rw [degree_frame, degree_eq_sum, add_comm]
  congr 1
  · simp
  · simp [frameEnd, Fin.sum_univ_seven]

theorem degree_frame_right (P Q : TT) (v : Q.S.V) :
    (frame P Q).S.graph.degree (Sum.inr (Sum.inr v)) =
      Q.S.graph.degree v + ((if Q.s = v then 1 else 0) + (if Q.f = v then 1 else 0)) := by
  rw [degree_frame, degree_eq_sum, add_comm]
  congr 1
  · simp
  · simp [frameEnd, Fin.sum_univ_seven]

theorem ttCubic_frame {P Q : TT} (hP : TTCubic P) (hQ : TTCubic Q) : TTCubic (frame P Q) := by
  rintro (j | v | v)
  · rw [degree_frame_inl]
    change Fin 4 at j
    fin_cases j <;> simp [frame, frameEnd, Fin.sum_univ_seven]
  · rw [degree_frame_left, hP v]
    simp [frame]
  · rw [degree_frame_right, hQ v]
    simp [frame]

theorem ttCubic_piece : ∀ d, TTCubic (piece d)
  | 0 => ttCubic_digon
  | d + 1 => ttCubic_frame ttCubic_digon (ttCubic_piece d)

theorem sigma_mk_ite {k : ℕ} (A : Fin k → Type) [∀ i, DecidableEq (A i)] (i j : Fin k)
    (g : ∀ i, A i) (v : A i) :
    (if (⟨j, g j⟩ : Σ i, A i) = ⟨i, v⟩ then 1 else 0) =
      if j = i then (if g i = v then 1 else 0) else 0 := by
  by_cases h : j = i
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right fun hh ↦ h (congrArg Sigma.fst hh)]

theorem degree_ring {k : ℕ} (P : Fin k → TT) (i : Fin k) (v : (P i).S.V) :
    (ring k P).graph.degree ⟨i, v⟩ = (P i).S.graph.degree v +
      ((if (P i).s = v then 1 else 0) + (if (P i).f = v then 1 else 0)) := by
  have h : (ring k P).graph.degree ⟨i, v⟩ =
      ∑ j, ∑ e : (P j).S.E,
        ((if (⟨j, (P j).S.graph.endAt e 0⟩ : Σ i, (P i).S.V) = ⟨i, v⟩ then 1 else 0) +
          (if (⟨j, (P j).S.graph.endAt e 1⟩ : Σ i, (P i).S.V) = ⟨i, v⟩ then 1 else 0)) +
      ∑ j, ((if (⟨j, (P j).f⟩ : Σ i, (P i).S.V) = ⟨i, v⟩ then 1 else 0) +
        (if (⟨finRotate k j, (P (finRotate k j)).s⟩ : Σ i, (P i).S.V) = ⟨i, v⟩
          then 1 else 0)) :=
    (degree_eq_sum (ring k P) ⟨i, v⟩).trans
      ((Fintype.sum_sum_type _).trans (congrArg (· + _) (Fintype.sum_sigma _)))
  rw [h, degree_eq_sum]
  congr 1
  · rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [ite_eq_right fun hh ↦ hj (congrArg Sigma.fst hh),
        ite_eq_right fun hh ↦ hj (congrArg Sigma.fst hh)]
      rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · refine (Equiv.sum_comp (finRotate k)
        (fun j ↦ if (⟨j, (P j).s⟩ : Σ i, (P i).S.V) = ⟨i, v⟩ then 1 else 0)).trans ?_
      simp only [sigma_mk_ite (fun i ↦ (P i).S.V) i _ (fun i ↦ (P i).s) v,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [sigma_mk_ite (fun i ↦ (P i).S.V) i _ (fun i ↦ (P i).f) v,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem cubic_pieceRing {k : ℕ} (d : Fin k → ℕ) : (pieceRing d).IsCubic := by
  rintro ⟨i, v⟩
  exact (degree_ring (fun i ↦ piece (d i)) i v).trans (ttCubic_piece (d i) v)

/-! ### Parallel edges -/

/-- The edges `e` and `e'` have the same ends. -/
def Parallel (S : SG) (e e' : S.E) : Prop :=
  (S.graph.endAt e 0 = S.graph.endAt e' 0 ∧ S.graph.endAt e 1 = S.graph.endAt e' 1) ∨
  (S.graph.endAt e 0 = S.graph.endAt e' 1 ∧ S.graph.endAt e 1 = S.graph.endAt e' 0)

/-- The vertex `v` is incident with two parallel edges. -/
def OnDigon (S : SG) (v : S.V) : Prop :=
  ∃ e e', e ≠ e' ∧ Parallel S e e' ∧ (S.graph.endAt e 0 = v ∨ S.graph.endAt e 1 = v)

theorem onDigon_of_switchIso {S T : SG} {X : S.V → Bool} {f : S.V ≃ T.V} {g : S.E ≃ T.E}
    (h : Rel S T X f g) {v : S.V} (hv : OnDigon S v) : OnDigon T (f v) := by
  obtain ⟨e, e', hne, hp, hv⟩ := hv
  refine ⟨g e, g e', g.injective.ne hne, ?_, ?_⟩
  · unfold Parallel
    rcases (h e).1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases (h e').1 with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      rw [a, b, a', b'] <;> simp only [f.injective.eq_iff] <;> rcases hp with ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp [p, q]
  · rcases (h e).1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp only [f.injective.eq_iff]
    · exact hv
    · exact hv.symm

theorem digon_onDigon (v : Fin 2) : OnDigon digon.S v := by
  refine ⟨(0 : Fin 2), (1 : Fin 2), (by decide : (0 : Fin 2) ≠ 1), Or.inl ⟨rfl, rfl⟩, ?_⟩
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem onDigon_ring {k : ℕ} (P : Fin k → TT) (i : Fin k) {v : (P i).S.V}
    (hv : OnDigon (P i).S v) : OnDigon (ring k P) ⟨i, v⟩ := by
  obtain ⟨e, e', hne, hp, hv⟩ := hv
  refine ⟨.inl ⟨i, e⟩, .inl ⟨i, e'⟩, fun hh ↦ hne (edge_inj P (Sum.inl_injective hh)),
    hp.imp (fun h ↦ ⟨congrArg (Sigma.mk i) h.1, congrArg (Sigma.mk i) h.2⟩)
      (fun h ↦ ⟨congrArg (Sigma.mk i) h.1, congrArg (Sigma.mk i) h.2⟩),
    hv.imp (congrArg (Sigma.mk i)) (congrArg (Sigma.mk i))⟩

theorem onDigon_frame (Q : TT) :
    OnDigon (frame digon Q).S (Sum.inr (Sum.inl (0 : Fin 2))) :=
  ⟨.inr (.inl (0 : Fin 2)), .inr (.inl (1 : Fin 2)),
    fun hh ↦ absurd (Sum.inl_injective (Sum.inr_injective hh)) (by decide : (0 : Fin 2) ≠ 1),
    Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩

/-- The vertex `p` of a frame is on no pair of parallel edges. -/
theorem not_onDigon_frame (P Q : TT) : ¬ OnDigon (frame P Q).S (Sum.inl 1) := by
  have key : ∀ e : Fin 7 ⊕ (P.S.E ⊕ Q.S.E),
      ((frame P Q).S.graph.endAt e 0 = Sum.inl 1 ∨ (frame P Q).S.graph.endAt e 1 = Sum.inl 1) →
      e = .inl 0 ∨ e = .inl 2 ∨ e = .inl 4 := by
    rintro (j | e | e) h
    · fin_cases j <;> simp [frame, frameEnd] at h ⊢
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
  rintro ⟨e, e', hne, hp, hv⟩
  have hv' : (frame P Q).S.graph.endAt e' 0 = Sum.inl 1 ∨
      (frame P Q).S.graph.endAt e' 1 = Sum.inl 1 := by
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hv
    · exact hv
    · exact hv.symm
  unfold Parallel at hp
  rcases key e hv with rfl | rfl | rfl <;> rcases key e' hv' with rfl | rfl | rfl <;>
    first
    | exact hne rfl
    | simp [frame, frameEnd] at hp

theorem not_onDigon_ring {k : ℕ} (P : Fin k → TT) (i : Fin k) {v : (P i).S.V}
    (h1 : (P i).s ≠ v) (h2 : (P i).f ≠ v) (hv : ¬ OnDigon (P i).S v) :
    ¬ OnDigon (ring k P) ⟨i, v⟩ := by
  have key : ∀ e : (ring k P).E, ((ring k P).graph.endAt e 0 = ⟨i, v⟩ ∨
      (ring k P).graph.endAt e 1 = ⟨i, v⟩) → ∃ e₀, e = .inl ⟨i, e₀⟩ := by
    rintro (⟨j, e⟩ | j) h
    · obtain rfl : j = i := by
        rcases h with h | h <;> exact congrArg Sigma.fst h
      exact ⟨e, rfl⟩
    · rcases h with h | h
      · obtain rfl : j = i := congrArg Sigma.fst h
        exact absurd (vertex_inj P h) h2
      · obtain rfl : finRotate k j = i := congrArg Sigma.fst h
        exact absurd (vertex_inj P h) h1
  rintro ⟨e, e', hne, hp, h⟩
  have h' : (ring k P).graph.endAt e' 0 = ⟨i, v⟩ ∨ (ring k P).graph.endAt e' 1 = ⟨i, v⟩ := by
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h
    · exact h
    · exact h.symm
  obtain ⟨e₀, rfl⟩ := key e h
  obtain ⟨e₁, rfl⟩ := key e' h'
  refine hv ⟨e₀, e₁, fun hh ↦ hne (hh ▸ rfl), ?_, ?_⟩
  · exact hp.imp (fun h ↦ ⟨vertex_inj P h.1, vertex_inj P h.2⟩)
      (fun h ↦ ⟨vertex_inj P h.1, vertex_inj P h.2⟩)
  · exact h.imp (fun h ↦ vertex_inj P h) (fun h ↦ vertex_inj P h)

theorem exists_onDigon_piece {d : ℕ} (hd : 1 ≤ d) : ∃ v, OnDigon (piece d).S v := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact ⟨_, onDigon_frame (piece e)⟩

theorem exists_not_onDigon_piece {d : ℕ} (hd : 1 ≤ d) :
    ∃ v, (piece d).s ≠ v ∧ (piece d).f ≠ v ∧ ¬ OnDigon (piece d).S v := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  refine ⟨Sum.inl 1, ?_, ?_, not_onDigon_frame digon (piece e)⟩
  · intro h
    exact absurd (Sum.inl_injective h) (by decide)
  · intro h
    exact absurd (Sum.inl_injective h) (by decide)

theorem onDigon_necklace (t : ℕ) (v : (necklace t).V) : OnDigon (necklace t) v :=
  onDigon_ring (fun _ ↦ digon) v.1 (digon_onDigon v.2)

theorem petersen_simple : ∀ e e' : Fin 3 × Fin 5, e ≠ e' → ¬ Parallel petersen e e' := by
  unfold Parallel
  decide +kernel

theorem cube_simple : ∀ e e' : Fin 3 × (Bool × Bool), e ≠ e' →
    ¬ Parallel (cube fun _ ↦ false) e e' := by
  unfold Parallel
  decide +kernel

theorem petersen_not_onDigon (v : petersen.V) : ¬ OnDigon petersen v := by
  rintro ⟨e, e', hne, hp, -⟩
  exact petersen_simple e e' hne hp

theorem cube_not_onDigon (neg : Fin 3 × (Bool × Bool) → Bool) (v : (cube neg).V) :
    ¬ OnDigon (cube neg) v := by
  rintro ⟨e, e', hne, hp, -⟩
  exact cube_simple e e' hne hp

/-- A basic graph is not switching isomorphic to a ring with a piece different from the digon. -/
theorem not_switchIso_of_isBasic {k : ℕ} (d : Fin k → ℕ) (i : Fin k) (hi : 1 ≤ d i) {S : SG}
    (hS : IsBasic S) : ¬ SwitchIso S (pieceRing d) := by
  intro h
  obtain ⟨X, f, g, h⟩ := switchIso_iff.1 h
  obtain ⟨v, hv⟩ := exists_onDigon_piece hi
  obtain ⟨w, hw1, hw2, hw⟩ := exists_not_onDigon_piece hi
  have hv' : OnDigon (pieceRing d) ⟨i, v⟩ := onDigon_ring (fun i ↦ piece (d i)) i hv
  have hw' : ¬ OnDigon (pieceRing d) ⟨i, w⟩ :=
    not_onDigon_ring (fun i ↦ piece (d i)) i hw1 hw2 hw
  have h1 := onDigon_of_switchIso h.symm hv'
  rcases hS with rfl | ⟨neg, -, rfl⟩ | ⟨t, -, rfl⟩
  · exact petersen_not_onDigon _ h1
  · exact cube_not_onDigon _ _ h1
  · apply hw'
    have h2 := onDigon_of_switchIso h (onDigon_necklace t (f.symm ⟨i, w⟩))
    exact (Equiv.apply_symm_apply f ⟨i, w⟩) ▸ h2

end Ext
end SignedFlowSix
end GraphPuzzles
