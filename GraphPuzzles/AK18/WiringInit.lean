module

public import GraphPuzzles.AK18.WiringCross

@[expose] public section

/-!
# The hub construction: the stars

All strands start as loops of one vertex: the word
`near 0, near 1, …, near (m-1), far (m-1), …, far 0` is built by inserting the strand `j` after
`near (j-1)` (`SpecA`).  Cutting off the consecutive triples `near 3k, near 3k+1, near 3k+2`
gives the stars and leaves the hub `far (m-1) → … → far 0` (`SpecB`), the state `Inv 0`.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function Equiv GraphPuzzles.Planarity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Wiring

variable {m N : ℕ} (W : Wiring m N)

/-- The near dart of the strand at `p` before the first crossing. -/
def nearD (p : Fin m) : HalfEdge (WE m N) := (W.next 0 p, 0)

theorem nearD_inj {p q : Fin m} : W.nearD p = W.nearD q ↔ p = q :=
  ⟨fun h ↦ W.next_injective 0 (congrArg Prod.fst h), fun h ↦ h ▸ rfl⟩

theorem hubD_inj {c : ℕ} {p q : Fin m} : W.hubD c p = W.hubD c q ↔ p = q :=
  ⟨fun h ↦ W.next_injective c (congrArg Prod.fst h), fun h ↦ h ▸ rfl⟩

theorem nearD_ne_hubD (p q : Fin m) : W.nearD p ≠ W.hubD 0 q := by
  intro h; have := congrArg Prod.snd h; simp [nearD, hubD] at this

/-- The bouquet after inserting the strands `0, …, j`. -/
structure SpecA (j : ℕ) (σ : Perm (HalfEdge (WE m N))) : Prop where
  planar : IsPlanarMap σ (endFlip _)
  near_succ : ∀ p q : Fin m, q.val = p.val + 1 → q.val ≤ j → σ (W.nearD p) = W.nearD q
  near_last : ∀ p : Fin m, p.val = j → σ (W.nearD p) = W.hubD 0 p
  far_pred : ∀ p q : Fin m, q.val = p.val + 1 → q.val ≤ j → σ (W.hubD 0 q) = W.hubD 0 p
  far_zero : ∀ p : Fin m, p.val = 0 → σ (W.hubD 0 p) = W.nearD p
  rest : ∀ d : HalfEdge (WE m N), (∀ p : Fin m, p.val ≤ j → d.1 ≠ W.next 0 p) → σ d = d

theorem specA_zero (hm : 0 < m) : W.SpecA 0 (swap (W.nearD ⟨0, hm⟩) (W.hubD 0 ⟨0, hm⟩)) where
  planar := isPlanarMap_swap_edge _
  near_succ p q h1 h2 := by omega
  near_last p hp := by
    rw [show p = ⟨0, hm⟩ from Fin.ext hp, swap_apply_left]
  far_pred p q h1 h2 := by omega
  far_zero p hp := by
    rw [show p = ⟨0, hm⟩ from Fin.ext hp, swap_apply_right]
  rest d hd := by
    have h0 := hd ⟨0, hm⟩ le_rfl
    exact swap_apply_of_ne_of_ne (fun h ↦ h0 (by rw [h]; rfl)) (fun h ↦ h0 (by rw [h]; rfl))

theorem specA_succ {j : ℕ} (hj : j + 1 < m) {σ : Perm (HalfEdge (WE m N))} (h : W.SpecA j σ) :
    W.SpecA (j + 1) (insL σ (W.nearD ⟨j, by omega⟩) (W.next 0 ⟨j + 1, hj⟩) 0) := by
  set pj : Fin m := ⟨j, by omega⟩ with hpj
  set pk : Fin m := ⟨j + 1, hj⟩ with hpk
  have hjk : pj ≠ pk := by simp [hpj, hpk, Fin.ext_iff]
  have hb : (W.nearD pj).1 ≠ W.next 0 pk := fun h' ↦ hjk (W.next_injective 0 h')
  have hσ : ∀ i, σ (W.next 0 pk, i) = (W.next 0 pk, i) := by
    intro i
    refine h.rest _ fun p hp h' ↦ ?_
    have := W.next_injective 0 h'
    rw [← this] at hp; simp [hpk] at hp
  have key : ∀ z, insL σ (W.nearD pj) (W.next 0 pk) 0 z =
      if z = W.nearD pj then W.nearD pk else if z = W.nearD pk then W.hubD 0 pk else
        if z = W.hubD 0 pk then σ (W.nearD pj) else σ z := by
    intro z; rw [insL_apply 0 hb hσ]; rfl
  have hne : ∀ p : Fin m, p.val ≠ j + 1 → p ≠ pk := fun p hp h' ↦ hp (by rw [h'])
  have hne' : ∀ p : Fin m, p.val ≠ j → p ≠ pj := fun p hp h' ↦ hp (by rw [h'])
  refine ⟨isPlanarMap_insL h.planar 0 hb hσ, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h1 h2
    rw [key]
    by_cases hq : q.val = j + 1
    · have hp : p = pj := Fin.ext (by simp [hpj]; omega)
      have hq' : q = pk := Fin.ext (by simp [hpk]; omega)
      subst hp hq'; simp
    · have := h.near_succ p q h1 (by omega)
      rw [ite_eq_right (fun h' ↦ hne' p (by omega) ((W.nearD_inj).mp h')),
        ite_eq_right (fun h' ↦ hne p (by omega) ((W.nearD_inj).mp h')),
        ite_eq_right (W.nearD_ne_hubD _ _), this]
  · intro p hp
    have : p = pk := Fin.ext (by simp [hpk]; omega)
    subst this
    rw [key, ite_eq_right (fun h' ↦ hjk ((W.nearD_inj).mp h').symm), ite_eq_left rfl]
  · intro p q h1 h2
    rw [key, ite_eq_right (W.nearD_ne_hubD _ _).symm, ite_eq_right (W.nearD_ne_hubD _ _).symm]
    by_cases hq : q.val = j + 1
    · have hp : p = pj := Fin.ext (by simp [hpj]; omega)
      have hq' : q = pk := Fin.ext (by simp [hpk]; omega)
      subst hp hq'
      rw [ite_eq_left rfl, h.near_last _ rfl]
    · rw [ite_eq_right (fun h' ↦ hne q hq ((W.hubD_inj).mp h')), h.far_pred p q h1 (by omega)]
  · intro p hp
    rw [key, ite_eq_right (W.nearD_ne_hubD _ _).symm, ite_eq_right (W.nearD_ne_hubD _ _).symm,
      ite_eq_right (fun h' ↦ hne p (by omega) ((W.hubD_inj).mp h')), h.far_zero p hp]
  · intro d hd
    rw [key, ite_eq_right (fun h' ↦ hd pj (by simp [hpj]) (by rw [h']; rfl)),
      ite_eq_right (fun h' ↦ hd pk le_rfl (by rw [h']; rfl)),
      ite_eq_right (fun h' ↦ hd pk le_rfl (by rw [h']; rfl))]
    exact h.rest d fun p hp ↦ hd p (by omega)

/-- The bouquet of all strands. -/
theorem specA_all (hm : 0 < m) : ∀ j, j < m → ∃ σ, W.SpecA j σ := by
  intro j
  induction j with
  | zero => exact fun _ ↦ ⟨_, W.specA_zero hm⟩
  | succ j ih =>
    intro hj
    obtain ⟨σ, hσ⟩ := ih (by omega)
    exact ⟨_, W.specA_succ hj hσ⟩

/-- After cutting off the first `k` stars. -/
structure SpecB (k : ℕ) (σ : Perm (HalfEdge (WE m N))) : Prop where
  planar : IsPlanarMap σ (endFlip _)
  star : ∀ p q : Fin m, p.val < 3 * k →
    q.val = (if p.val % 3 = 2 then p.val - 2 else p.val + 1) → σ (W.nearD p) = W.nearD q
  near_succ : ∀ p q : Fin m, q.val = p.val + 1 → 3 * k ≤ p.val → σ (W.nearD p) = W.nearD q
  near_last : ∀ p : Fin m, p.val + 1 = m → 3 * k ≤ p.val → σ (W.nearD p) = W.hubD 0 p
  far_pred : ∀ p q : Fin m, q.val = p.val + 1 → σ (W.hubD 0 q) = W.hubD 0 p
  far_zero : ∀ p q : Fin m, p.val = 0 → q.val = 3 * k → σ (W.hubD 0 p) = W.nearD q
  far_wrap : 3 * k = m → ∀ p q : Fin m, p.val = 0 → q.val + 1 = m → σ (W.hubD 0 p) = W.hubD 0 q
  rest : ∀ d : HalfEdge (WE m N), (∀ p : Fin m, d.1 ≠ W.next 0 p) → σ d = d

theorem specB_zero (hm : 3 ≤ m) {σ : Perm (HalfEdge (WE m N))} (h : W.SpecA (m - 1) σ) :
    W.SpecB 0 σ where
  planar := h.planar
  star p q hp := by omega
  near_succ p q h1 _ := h.near_succ p q h1 (by omega)
  near_last p h1 _ := h.near_last p (by omega)
  far_pred p q h1 := h.far_pred p q h1 (by omega)
  far_zero p q h1 h2 := by
    rw [show q = p from Fin.ext (by omega)]; exact h.far_zero p h1
  far_wrap h0 := by omega
  rest d hd := h.rest d fun p _ ↦ hd p

theorem specB_succ {k : ℕ} (hk : 3 * k + 3 ≤ m) {σ : Perm (HalfEdge (WE m N))}
    (h : W.SpecB k σ) :
    W.SpecB (k + 1) (cut σ (W.hubD 0 ⟨0, by omega⟩) (W.nearD ⟨3 * k + 2, by omega⟩)) := by
  set p0 : Fin m := ⟨0, by omega⟩ with hp0
  set p2 : Fin m := ⟨3 * k + 2, by omega⟩ with hp2
  set pa : Fin m := ⟨3 * k, by omega⟩ with hpa
  set pb : Fin m := ⟨3 * k + 1, by omega⟩ with hpb
  have v0 : σ (W.hubD 0 p0) = W.nearD pa := h.far_zero p0 pa rfl rfl
  have va : σ (W.nearD pa) = W.nearD pb := h.near_succ pa pb rfl le_rfl
  have vb : σ (W.nearD pb) = W.nearD p2 := h.near_succ pb p2 rfl (by simp [hpb])
  have key : ∀ z, cut σ (W.hubD 0 p0) (W.nearD p2) z =
      if z = W.hubD 0 p0 then σ (W.nearD p2) else if z = W.nearD p2 then W.nearD pa else σ z := by
    intro z; rw [cut_apply, v0]
  refine ⟨isPlanarMap_cut h.planar (((sameCycle_of_apply v0).trans (sameCycle_of_apply va)).trans
    (sameCycle_of_apply vb)) (W.nearD_ne_hubD _ _).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq
    rw [key, ite_eq_right (W.nearD_ne_hubD _ _)]
    by_cases h2 : p.val = 3 * k + 2
    · have : p = p2 := Fin.ext h2
      subst this
      have e : p2.val = 3 * k + 2 := rfl
      rw [ite_eq_left rfl, show q = pa from Fin.ext (by rw [hq, e]; split_ifs <;> simp [hpa]; omega)]
    · rw [ite_eq_right (fun h' ↦ h2 (by rw [(W.nearD_inj).mp h'])) ]
      by_cases h3 : p.val < 3 * k
      · exact h.star p q h3 hq
      · exact h.near_succ p q (by rw [hq]; split_ifs <;> omega) (by omega)
  · intro p q h1 h2
    rw [key, ite_eq_right (W.nearD_ne_hubD _ _),
      ite_eq_right (fun h' ↦ by have := congrArg Fin.val ((W.nearD_inj).mp h'); simp [hp2] at this; omega)]
    exact h.near_succ p q h1 (by omega)
  · intro p h1 h2
    rw [key, ite_eq_right (W.nearD_ne_hubD _ _),
      ite_eq_right (fun h' ↦ by have := congrArg Fin.val ((W.nearD_inj).mp h'); simp [hp2] at this; omega)]
    exact h.near_last p h1 (by omega)
  · intro p q h1
    rw [key, ite_eq_right (fun h' ↦ by have := congrArg Fin.val ((W.hubD_inj).mp h'); simp [hp0] at this; omega),
      ite_eq_right (W.nearD_ne_hubD _ _).symm]
    exact h.far_pred p q h1
  · intro p q h1 h2
    rw [show p = p0 from Fin.ext h1, key, ite_eq_left rfl]
    exact h.near_succ p2 q (by simp [hp2]; omega) (by simp [hp2])
  · intro h3 p q h1 h2
    rw [show p = p0 from Fin.ext h1, key, ite_eq_left rfl, show q = p2 from Fin.ext (by simp [hp2]; omega)]
    exact h.near_last p2 (by simp [hp2]; omega) (by simp [hp2])
  · intro d hd
    rw [key, ite_eq_right (fun h' ↦ hd p0 (by rw [h']; rfl)), ite_eq_right (fun h' ↦ hd p2 (by rw [h']; rfl))]
    exact h.rest d hd

theorem specB_all (hm : 3 ≤ m) : ∀ k, 3 * k ≤ m → ∃ σ, W.SpecB k σ := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨σ, hσ⟩ := W.specA_all (by omega) (m - 1) (by omega)
    exact ⟨σ, W.specB_zero hm hσ⟩
  | succ k ih =>
    intro hk
    obtain ⟨σ, hσ⟩ := ih (by omega)
    exact ⟨_, W.specB_succ (by omega) hσ⟩

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  (star : Fin m → S) (capOf : Fin m → T) (κ : Fin N → Cfg)

theorem not_oldE_zero (x : WE m N) : ¬ oldE 0 x := by
  rcases x with _ | ⟨c', k⟩ | c' <;> simp [oldE]

/-- **The stars**: the state before the first crossing. -/
theorem inv_zero (hm : 3 ≤ m) (h3 : 3 ∣ m)
    (hstar : ∀ p q : Fin m, p.val / 3 = q.val / 3 → star p = star q) :
    ∃ σ, W.Inv star capOf κ 0 σ := by
  obtain ⟨n, hn⟩ := h3
  obtain ⟨σ, h⟩ := W.specB_all hm n (by omega)
  refine ⟨σ, h.planar, ?_, ?_, ?_, ?_⟩
  · intro q
    by_cases hq : q.val = 0
    · have : prv q = ⟨m - 1, by omega⟩ := by unfold prv; rw [dite_eq_left hq]
      rw [this]; exact h.far_wrap (by omega) q _ hq (by simp; omega)
    · have : (prv q).val + 1 = q.val := by unfold prv; rw [dite_eq_right hq]; simp; omega
      exact h.far_pred _ q this.symm
  · intro d hd
    refine h.rest d fun p h' ↦ hd (Or.inl ⟨p, h'.symm⟩)
  · rintro ⟨x, j⟩ ⟨hb, hnh⟩
    rcases hb with ⟨q, hq⟩ | hb
    · simp only at hq
      subst hq
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]
        have hv := W.vertex_next_zero star capOf κ 0 (Nat.zero_le _)
        have hlast : ∀ p : Fin m, W.segV (T := T) star 0 p = Sum.inl (star p) := fun p ↦ rfl
        set q' : Fin m := ⟨if q.val % 3 = 2 then q.val - 2 else q.val + 1, by split_ifs <;> omega⟩
        have hσq : σ (W.nearD q) = W.nearD q' := h.star q q' (by omega) rfl
        change (W.wG star capOf κ).vertex (σ (W.nearD q)) = (W.wG star capOf κ).vertex (W.nearD q) ∧
          σ (W.nearD q) ≠ W.nearD q
        rw [hσq]
        refine ⟨?_, fun h' ↦ ?_⟩
        · unfold nearD
          rw [hv, hv, hlast, hlast, hstar q' q (by simp [q']; split_ifs <;> omega)]
        · have := congrArg Fin.val ((W.nearD_inj).mp h'); simp [q'] at this; split_ifs at this <;> omega
      · exact absurd rfl (hnh q)
    · exact absurd hb (not_oldE_zero x)
  · intro c' hc'; omega

end Wiring

end GraphPuzzles.AK18
