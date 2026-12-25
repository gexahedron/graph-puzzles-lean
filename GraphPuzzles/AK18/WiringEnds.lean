module

public import GraphPuzzles.AK18.WiringInit
public import GraphPuzzles.AK18.Assembly

@[expose] public section

/-!
# The hub construction: the caps and the rotation system

After all crossings the hub is the cycle of the far darts of the final edges.  Cutting it into
the consecutive pairs `2k, 2k+1` builds the caps (`SpecC`).  The resulting permutation keeps the
vertex of each dart and has no fixed point; in a subcubic graph this makes it a rotation system
(`rotationSystem_of_small`).  Hence every wiring diagram satisfies the planarity hypothesis of
`five_dvd_of_diagram` (`diagramHyp`).
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function Equiv GraphPuzzles.Planarity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

section Small

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]

theorem four_le_degree (G : LoopMultigraph V E) (v : V) (a b c d : HalfEdge E)
    (ha : G.vertex a = v) (hb : G.vertex b = v) (hc : G.vertex c = v) (hd : G.vertex d = v)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ G.degree v := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  rw [Fintype.card_subtype]
  have hsub : ({a, b, c, d} : Finset (HalfEdge E)) ⊆
      Finset.univ.filter (fun h ↦ G.vertex h = v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [*]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd] at this
  omega

/-- In a subcubic graph, a fixed-point-free permutation of the darts that keeps their vertices is a
rotation system. -/
def rotationSystem_of_small (G : LoopMultigraph V E) (σ : Perm (HalfEdge E))
    (hv : ∀ h, G.vertex (σ h) = G.vertex h) (hf : ∀ h, σ h ≠ h) (hd : ∀ v, G.degree v ≤ 3) :
    RotationSystem G where
  rot := σ
  vertex_rot := hv
  sameCycle h h' hh := by
    by_cases e : h = h'
    · subst e; exact Perm.SameCycle.refl _ _
    by_cases e1 : σ h = h'
    · exact sameCycle_of_apply e1
    have v1 : G.vertex (σ h) = G.vertex h := hv h
    have v2 : G.vertex (σ (σ h)) = G.vertex h := (hv _).trans v1
    by_cases e2 : σ (σ h) = h'
    · exact (sameCycle_of_apply rfl).trans (sameCycle_of_apply e2)
    exfalso
    by_cases e3 : σ (σ h) = h
    · -- `σ h'` is a fourth dart at the vertex
      have v3 : G.vertex (σ h') = G.vertex h := (hv h').trans hh.symm
      refine absurd (hd (G.vertex h)) (not_le.mpr (Nat.lt_of_lt_of_le (by norm_num)
        (four_le_degree G _ h h' (σ h) (σ h') rfl hh.symm v1 v3 e (hf h).symm ?_ ?_ ?_ ?_)))
      · intro x; rw [← e3] at x; exact e1 (σ.injective x)
      · exact fun x ↦ e1 x.symm
      · exact (hf h').symm
      · exact fun x ↦ e (σ.injective x)
    · refine absurd (hd (G.vertex h)) (not_le.mpr (Nat.lt_of_lt_of_le (by norm_num)
        (four_le_degree G _ h h' (σ h) (σ (σ h)) rfl hh.symm v1 v2 e (hf h).symm
          (fun h'' ↦ e3 h''.symm) (fun h'' ↦ e1 h''.symm) (fun h'' ↦ e2 h''.symm)
          (fun h'' ↦ hf _ h''.symm))))

end Small

namespace Wiring

variable {m N : ℕ} (W : Wiring m N) {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
  [DecidableEq T] (star : Fin m → S) (capOf : Fin m → T) (κ : Fin N → Cfg)

theorem next_last (p : Fin m) : W.next N p = Sum.inl p := by
  unfold next; rw [W.firstHit_of_ge le_rfl]

/-- The state after all crossings. -/
theorem inv_all (hm : 3 ≤ m) (h3 : 3 ∣ m)
    (hstar : ∀ p q : Fin m, p.val / 3 = q.val / 3 → star p = star q) (hκ : Good κ) :
    ∀ c, c ≤ N → ∃ σ, W.Inv star capOf κ c σ := by
  intro c
  induction c with
  | zero => exact fun _ ↦ W.inv_zero star capOf κ hm h3 hstar
  | succ c ih =>
    intro hc
    obtain ⟨σ, hσ⟩ := ih (by omega)
    exact ⟨_, inv_step (c := ⟨c, by omega⟩) hm (hκ _) hσ⟩

/-- The partner of a position in its cap. -/
def partner (p : Fin m) (h2 : 2 ∣ m) : Fin m :=
  ⟨if p.val % 2 = 0 then p.val + 1 else p.val - 1, by
    obtain ⟨k, hk⟩ := h2; have := p.isLt; split_ifs <;> omega⟩

theorem partner_val (p : Fin m) (h2 : 2 ∣ m) :
    (partner p h2).val = if p.val % 2 = 0 then p.val + 1 else p.val - 1 := rfl

/-- After cutting off the first `k` caps. -/
structure SpecC (σN : Perm (HalfEdge (WE m N))) (k : ℕ) (σ : Perm (HalfEdge (WE m N))) : Prop where
  planar : IsPlanarMap σ (endFlip _)
  pair : ∀ p q : Fin m, p.val < 2 * k →
    q.val = (if p.val % 2 = 0 then p.val + 1 else p.val - 1) → σ (W.hubD N p) = W.hubD N q
  desc : ∀ p q : Fin m, q.val = p.val + 1 → 2 * k ≤ p.val → σ (W.hubD N q) = W.hubD N p
  wrap : ∀ p q : Fin m, p.val = 2 * k → q.val + 1 = m → σ (W.hubD N p) = W.hubD N q
  rest : ∀ d, (∀ p, d ≠ W.hubD N p) → σ d = σN d

theorem specC_zero {σN : Perm (HalfEdge (WE m N))} (h : W.Inv star capOf κ N σN) :
    W.SpecC σN 0 σN where
  planar := h.planar
  pair p q hp := by omega
  desc p q h1 _ := by
    rw [h.hub]; congr 1; unfold prv; rw [dite_eq_right (by omega)]; ext; simp; omega
  wrap p q h1 h2 := by
    rw [h.hub]; congr 1; unfold prv; rw [dite_eq_left (by omega)]; ext; simp; omega
  rest d _ := rfl

theorem specC_succ {σN : Perm (HalfEdge (WE m N))} {k : ℕ} (hk : 2 * k + 2 < m)
    {σ : Perm (HalfEdge (WE m N))} (h : W.SpecC σN k σ) :
    W.SpecC σN (k + 1) (cut σ (W.hubD N ⟨2 * k + 2, hk⟩) (W.hubD N ⟨2 * k, by omega⟩)) := by
  set a : Fin m := ⟨2 * k + 2, hk⟩ with ha
  set b : Fin m := ⟨2 * k, by omega⟩ with hb
  set b1 : Fin m := ⟨2 * k + 1, by omega⟩ with hb1
  set t : Fin m := ⟨m - 1, by omega⟩ with ht
  have va : σ (W.hubD N a) = W.hubD N b1 := h.desc b1 a rfl (by simp [hb1])
  have vb1 : σ (W.hubD N b1) = W.hubD N b := h.desc b b1 rfl le_rfl
  have vb : σ (W.hubD N b) = W.hubD N t := h.wrap b t rfl (by simp [ht]; omega)
  have key : ∀ z, cut σ (W.hubD N a) (W.hubD N b) z =
      if z = W.hubD N a then W.hubD N t else if z = W.hubD N b then W.hubD N b1 else σ z := by
    intro z; rw [cut_apply, va, vb]
  have inj : ∀ p q : Fin m, W.hubD N p = W.hubD N q → p.val = q.val := fun p q h' ↦
    congrArg Fin.val (W.next_injective N (congrArg Prod.fst h'))
  refine ⟨isPlanarMap_cut h.planar ((sameCycle_of_apply va).trans (sameCycle_of_apply vb1))
    (fun h' ↦ by have := inj _ _ h'; simp [ha, hb] at this), ?_, ?_, ?_, ?_⟩
  · intro p q hp hq
    rw [key, ite_eq_right (fun h' ↦ by have := inj _ _ h'; simp [ha] at this; omega)]
    by_cases e1 : p.val = 2 * k
    · rw [ite_eq_left (by congr 2; exact Fin.ext e1)]
      congr 2; ext; rw [hq, e1]; simp [hb1]
    rw [ite_eq_right (fun h' ↦ by have := inj _ _ h'; simp [hb] at this; omega)]
    by_cases e2 : p.val = 2 * k + 1
    · have hp' : p = b1 := Fin.ext e2
      have hq' : q = b := Fin.ext (by rw [hq, e2]; simp [hb])
      rw [hp', hq', vb1]
    · exact h.pair p q (by omega) hq
  · intro p q h1 h2
    rw [key, ite_eq_right (fun h' ↦ by have := inj _ _ h'; simp [ha] at this; omega),
      ite_eq_right (fun h' ↦ by have := inj _ _ h'; simp [hb] at this; omega)]
    exact h.desc p q h1 (by omega)
  · intro p q h1 h2
    rw [show p = a from Fin.ext h1, key, ite_eq_left rfl, show q = t from Fin.ext (by simp [ht]; omega)]
  · intro d hd
    rw [key, ite_eq_right (hd a), ite_eq_right (hd b)]
    exact h.rest d hd

theorem specC_all {σN : Perm (HalfEdge (WE m N))} (h : W.Inv star capOf κ N σN) :
    ∀ k, 2 * k < m → ∃ σ, W.SpecC σN k σ := by
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨σN, W.specC_zero star capOf κ h⟩
  | succ k ih =>
    intro hk
    obtain ⟨σ, hσ⟩ := ih (by omega)
    exact ⟨_, W.specC_succ (by omega) hσ⟩

theorem hubD_last (p : Fin m) : W.hubD N p = (Sum.inl p, 1) := by
  rw [hubD, W.next_last]

theorem vertex_hub (p : Fin m) :
    (W.wG star capOf κ).vertex (Sum.inl p, 1) = Sum.inl (Sum.inr (Sum.inr (capOf p))) := by
  simp [LoopMultigraph.vertex, Wiring.wG, Wiring.wK]

/-- **Planarity of the configurations of a wiring diagram.** -/
theorem exists_rotation (hm : 3 ≤ m) (h3 : 3 ∣ m) (h2 : 2 ∣ m)
    (hstar : ∀ p q : Fin m, p.val / 3 = q.val / 3 → star p = star q)
    (hcap : ∀ p q : Fin m, p.val / 2 = q.val / 2 → capOf p = capOf q) (hκ : Good κ)
    (hdeg : ∀ v, (W.wG star capOf κ).degree v ≤ 3) :
    ∃ ρ : RotationSystem (W.wG star capOf κ), IsPlanarMap ρ.rot (endFlip _) ∧
      ∀ c, κ c = .I → IForm ρ.rot c := by
  obtain ⟨σN, hN⟩ := W.inv_all star capOf κ hm h3 hstar hκ N le_rfl
  obtain ⟨j, hj⟩ := h2
  obtain ⟨σ, hσ⟩ := W.specC_all star capOf κ hN (j - 1) (by omega)
  have hpair : ∀ p : Fin m, σ (Sum.inl p, 1) = (Sum.inl (partner p ⟨j, hj⟩), 1) := by
    intro p
    rw [← W.hubD_last, ← W.hubD_last]
    by_cases hp : p.val < 2 * (j - 1)
    · exact hσ.pair p _ hp rfl
    by_cases hp' : p.val = 2 * (j - 1)
    · exact hσ.wrap p _ hp' (by rw [partner_val, ite_eq_left (by omega)]; omega)
    · exact hσ.desc _ p (by rw [partner_val, ite_eq_right (by omega)]; omega)
        (by rw [partner_val, ite_eq_right (by omega)]; omega)
  have hnh : ∀ d : HalfEdge (WE m N), (∀ p : Fin m, d ≠ (Sum.inl p, 1)) → W.Done N d := by
    intro d hd
    refine ⟨?_, fun q h' ↦ hd q (by rw [h', W.hubD_last])⟩
    rcases d with ⟨x | ⟨c', k⟩ | c', i⟩
    · exact Or.inl ⟨x, W.next_last x⟩
    · exact Or.inr c'.isLt
    · exact Or.inr c'.isLt
  have hrest : ∀ d : HalfEdge (WE m N), (∀ p : Fin m, d ≠ (Sum.inl p, 1)) → σ d = σN d :=
    fun d hd ↦ hσ.rest d fun p h' ↦ hd p (by rw [h', W.hubD_last])
  have hv : ∀ d, (W.wG star capOf κ).vertex (σ d) = (W.wG star capOf κ).vertex d ∧ σ d ≠ d := by
    intro d
    by_cases hd : ∃ p : Fin m, d = (Sum.inl p, 1)
    · obtain ⟨p, rfl⟩ := hd
      rw [hpair, vertex_hub, vertex_hub, hcap _ p (by rw [partner_val]; split_ifs <;> omega)]
      refine ⟨rfl, fun h' ↦ ?_⟩
      have := congrArg Fin.val (Sum.inl_injective (congrArg Prod.fst h'))
      rw [partner_val] at this; split_ifs at this <;> omega
    · push Not at hd
      rw [hrest d hd]
      exact hN.done d (hnh d hd)
  refine ⟨rotationSystem_of_small _ σ (fun d ↦ (hv d).1) (fun d ↦ (hv d).2) hdeg, hσ.planar,
    fun c hc ↦ ?_⟩
  obtain ⟨i1, i2, i3, i4⟩ := hN.iform c c.isLt hc
  have nh : ∀ (x : (Fin N × Fin 4) ⊕ Fin N) (i : Fin 2) (p : Fin m),
      ((Sum.inr x : WE m N), i) ≠ (Sum.inl p, 1) := by
    intro x i p h'; simp at h'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [rotationSystem_of_small] <;> rw [hrest _ (nh _ _)]
  · exact i1
  · exact i2
  · exact i3
  · exact i4

end Wiring

/-- **Every wiring diagram is a planar diagram** in the sense of `five_dvd_of_diagram`. -/
theorem Wiring.diagramHyp {m N : ℕ} (W : Wiring m N) {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] (star : Fin m → S) (capOf : Fin m → T)
    (hm : 3 ≤ m) (h3 : 3 ∣ m) (h2 : 2 ∣ m)
    (hstar : ∀ p q : Fin m, p.val / 3 = q.val / 3 → star p = star q)
    (hcap : ∀ p q : Fin m, p.val / 2 = q.val / 2 → capOf p = capOf q)
    (hdeg : ∀ v, (W.wK star capOf).degree v + Fintype.card {ck // W.wPort star ck = v} ≤ 3) :
    DiagramHyp (W.wK star capOf) (W.wPort star) where
  deg := hdeg
  planar κ hκ := W.exists_rotation star capOf κ hm h3 h2 hstar hcap hκ
    (degree_cfg_le_three _ _ κ hdeg hκ)

end GraphPuzzles.AK18
