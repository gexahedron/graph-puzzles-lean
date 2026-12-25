module

public import GraphPuzzles.AK18.WiringGadget

@[expose] public section

/-!
# The hub construction: one crossing

`Inv c σ` is the state after `c` crossings (`WiringStep.lean`).  The step `stepOp` creates the
crossing `c` at the two consecutive hub darts of `low c` and `up c` (`crossOp`) and builds its
gadget (`gadget`); `inv_step` shows that it gives the state after `c + 1` crossings.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function Equiv GraphPuzzles.Planarity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Wiring

variable {m N : ℕ} (W : Wiring m N) {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
  [DecidableEq T] (star : Fin m → S) (capOf : Fin m → T) (κ : Fin N → Cfg)

/-- The state after `c` crossings. -/
structure Inv (c : ℕ) (σ : Perm (HalfEdge (WE m N))) : Prop where
  planar : IsPlanarMap σ (endFlip _)
  hub : ∀ q, σ (W.hubD c q) = W.hubD c (prv q)
  parked : ∀ d : HalfEdge (WE m N), ¬ W.bornE c d.1 → σ d = d
  done : ∀ d, W.Done c d →
    (W.wG star capOf κ).vertex (σ d) = (W.wG star capOf κ).vertex d ∧ σ d ≠ d
  iform : ∀ c' : Fin N, c'.val < c → κ c' = .I → IForm σ c'

/-- The crossing step. -/
def stepOp (c : Fin N) (σ : Perm (HalfEdge (WE m N))) : Perm (HalfEdge (WE m N)) :=
  gadget (κ c) (crossOp σ (W.hubD c.val (nxt (W.up c))) (pe (Fin m) c 0, 1) (pe (Fin m) c 1)
    (pe (Fin m) c 2) (W.next (c.val + 1) (W.low c)) (W.next (c.val + 1) (W.up c)))
    (pe (Fin m) c 0, 1) (pe (Fin m) c 1, 1) (pe (Fin m) c 2, 1) (pe (Fin m) c 3, 1) (ec (Fin m) c)

theorem ne_of_fst {α β : Type*} {z : α × β} {x : α} {j : β} (h : z.1 ≠ x) : z ≠ (x, j) :=
  fun h' ↦ h (by rw [h'])

theorem next_ne_old (c : ℕ) (p : Fin m) (c' : Fin N) (hc : c'.val < c) (k : Fin 4) :
    W.next c p ≠ pe (Fin m) c' k := by
  intro h; have := W.next_pe_ge c p c' k h; omega

variable {W star capOf κ}

theorem inv_step (hm : 3 ≤ m) (c : Fin N) (hκ : κ c = .P ∨ κ c = .Q ∨ κ c = .I)
    {σ : Perm (HalfEdge (WE m N))} (h : W.Inv star capOf κ c.val σ) :
    W.Inv star capOf κ (c.val + 1) (W.stepOp κ c σ) := by
  -- the positions and darts of the crossing
  have hlu : W.low c ≠ W.up c := W.low_ne_up c
  have hA : W.hubD c.val (W.low c) = (pe (Fin m) c 0, 1) := by rw [hubD, W.next_low]
  have hB : W.hubD c.val (W.up c) = (pe (Fin m) c 3, 1) := by rw [hubD, W.next_up]
  have hnu : nxt (W.up c) ≠ W.up c := nxt_up_ne_up c
  have hnl : nxt (W.up c) ≠ W.low c := nxt_up_ne_low c hm
  have hpl : prv (W.low c) ≠ W.low c := prv_low_ne_low c
  have hpu : prv (W.low c) ≠ W.up c := prv_low_ne_up c hm
  have nohit : ∀ q, q ≠ W.low c → q ≠ W.up c → ¬ W.hit c q := fun q h1 h2 h3 ↦
    ((W.hit_iff c q).mp h3).elim h1 h2
  have hskip : ∀ q, q ≠ W.low c → q ≠ W.up c → W.next (c.val + 1) q = W.next c.val q :=
    fun q h1 h2 ↦ W.next_skip c (nohit q h1 h2)
  -- the facts for `crossOp`
  have F1 : σ (W.hubD c.val (nxt (W.up c))) = (pe (Fin m) c 3, 1) := by
    rw [h.hub, prv_nxt, hB]
  have F2 : σ (pe (Fin m) c 3, 1) = (pe (Fin m) c 0, 1) := by
    rw [← hB, h.hub, W.prv_up, hA]
  have F3 : σ (pe (Fin m) c 0, 1) = W.hubD c.val (prv (W.low c)) := by rw [← hA, h.hub]
  have F4 : W.hubD c.val (nxt (W.up c)) ≠ (pe (Fin m) c 0, 1) := by
    rw [← hA]; intro h'; exact hnl (W.next_injective _ (congrArg Prod.fst h'))
  have F5 : W.hubD c.val (nxt (W.up c)) ≠ (pe (Fin m) c 3, 1) := by
    rw [← hB]; intro h'; exact hnu (W.next_injective _ (congrArg Prod.fst h'))
  have F6 : ((pe (Fin m) c 0, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 3, 1) := by simp
  have F7 : ∀ i, σ (pe (Fin m) c 1, i) = (pe (Fin m) c 1, i) := fun i ↦
    h.parked _ (W.not_born_pe12 c 1 (Or.inl rfl))
  have F8 : ∀ i, σ (pe (Fin m) c 2, i) = (pe (Fin m) c 2, i) := fun i ↦
    h.parked _ (W.not_born_pe12 c 2 (Or.inr rfl))
  have F9 : ∀ i, σ (W.next (c.val + 1) (W.low c), i) = (W.next (c.val + 1) (W.low c), i) :=
    fun i ↦ h.parked _ (W.not_born_next_succ c _ (Or.inl rfl))
  have F10 : ∀ i, σ (W.next (c.val + 1) (W.up c), i) = (W.next (c.val + 1) (W.up c), i) :=
    fun i ↦ h.parked _ (W.not_born_next_succ c _ (Or.inr rfl))
  have D12 : pe (Fin m) c 1 ≠ pe (Fin m) c 2 := by simp
  have D13 : pe (Fin m) c 1 ≠ W.next (c.val + 1) (W.low c) := (W.next_succ_ne_pe c _ 1).symm
  have D14 : pe (Fin m) c 1 ≠ W.next (c.val + 1) (W.up c) := (W.next_succ_ne_pe c _ 1).symm
  have D23 : pe (Fin m) c 2 ≠ W.next (c.val + 1) (W.low c) := (W.next_succ_ne_pe c _ 2).symm
  have D24 : pe (Fin m) c 2 ≠ W.next (c.val + 1) (W.up c) := (W.next_succ_ne_pe c _ 2).symm
  have D34 : W.next (c.val + 1) (W.low c) ≠ W.next (c.val + 1) (W.up c) := fun h' ↦
    hlu (W.next_injective _ h')
  obtain ⟨cP, cf2, cf1, cB, cA, ce1, ce2, ce20, cf20, ce10, cf10, cgen⟩ :=
    cross_values F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 D12 D13 D14 D23 D24 D34
  have τp := cross_planar F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 D12 D13 D14 D23 D24 D34 h.planar
  set τ := crossOp σ (W.hubD c.val (nxt (W.up c))) (pe (Fin m) c 0, 1) (pe (Fin m) c 1)
    (pe (Fin m) c 2) (W.next (c.val + 1) (W.low c)) (W.next (c.val + 1) (W.up c)) with hτ
  have Pne : ∀ x : WE m N, (x = pe (Fin m) c 1 ∨ x = pe (Fin m) c 2 ∨ x = ec (Fin m) c) →
      (W.hubD c.val (nxt (W.up c))).1 ≠ x := by
    rintro x (rfl | rfl | rfl)
    · exact W.next_ne_pe12 _ _ c 1 (Or.inl rfl)
    · exact W.next_ne_pe12 _ _ c 2 (Or.inr rfl)
    · exact W.next_ne_ec _ _ c
  have hg : ∀ i, τ (ec (Fin m) c, i) = (ec (Fin m) c, i) := by
    intro i
    rw [cgen _ (fun h' ↦ Pne _ (Or.inr (Or.inr rfl)) (congrArg Prod.fst h').symm) (by simp)
      (by simp) (by simp) (by simp) (W.next_ne_ec _ _ c).symm (W.next_ne_ec _ _ c).symm]
    exact h.parked _ (W.not_born_ec c)
  have g0 : ∀ z : HalfEdge (WE m N), z ≠ (pe (Fin m) c 0, 1) → z ≠ (pe (Fin m) c 1, 1) →
      z ≠ (pe (Fin m) c 2, 1) → z ≠ (pe (Fin m) c 3, 1) → z.1 ≠ ec (Fin m) c →
      W.stepOp κ c σ z = τ z := by
    intro z k0 k1 k2 k3 kg
    exact gadget_other cA ce1 ce2 cB (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      hg (κ c) hκ τp z k0 k1 k2 k3 kg
  have g1 : ∀ z : HalfEdge (WE m N), z ≠ W.hubD c.val (nxt (W.up c)) →
      z ≠ (pe (Fin m) c 0, 1) → z ≠ (pe (Fin m) c 3, 1) → z.1 ≠ pe (Fin m) c 1 →
      z.1 ≠ pe (Fin m) c 2 → z.1 ≠ ec (Fin m) c →
      z.1 ≠ W.next (c.val + 1) (W.low c) → z.1 ≠ W.next (c.val + 1) (W.up c) →
      W.stepOp κ c σ z = σ z := by
    intro z kP k0 k3 k1 k2 kg kf1 kf2
    rw [g0 z k0 (ne_of_fst k1) (ne_of_fst k2) k3 kg]
    exact cgen z kP k0 k3 k1 k2 kf1 kf2
  have hP1 : W.hubD c.val (nxt (W.up c)) = W.hubD (c.val + 1) (nxt (W.up c)) := by
    rw [hubD, hubD, hskip _ hnl hnu]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- planarity
    exact gadget_planar cA ce1 ce2 cB (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      hg (κ c) hκ τp
  · -- the hub
    intro q
    by_cases hql : q = W.low c
    · subst hql
      have := g0 (W.hubD (c.val + 1) (W.low c)) (ne_of_fst (W.next_succ_ne_pe c _ 0))
        (ne_of_fst (W.next_succ_ne_pe c _ 1)) (ne_of_fst (W.next_succ_ne_pe c _ 2))
        (ne_of_fst (W.next_succ_ne_pe c _ 3)) (W.next_ne_ec _ _ c)
      rw [this, hubD, cf1, hubD, hubD, hskip _ hpl hpu]
    by_cases hqu : q = W.up c
    · subst hqu
      have := g0 (W.hubD (c.val + 1) (W.up c)) (ne_of_fst (W.next_succ_ne_pe c _ 0))
        (ne_of_fst (W.next_succ_ne_pe c _ 1)) (ne_of_fst (W.next_succ_ne_pe c _ 2))
        (ne_of_fst (W.next_succ_ne_pe c _ 3)) (W.next_ne_ec _ _ c)
      rw [this, hubD, cf2, W.prv_up, hubD]
    by_cases hqn : q = nxt (W.up c)
    · subst hqn
      rw [← hP1, g0 _ F4 (ne_of_fst (Pne _ (Or.inl rfl))) (ne_of_fst (Pne _ (Or.inr (Or.inl rfl))))
        F5 (Pne _ (Or.inr (Or.inr rfl))), cP, prv_nxt, hubD]
    · have hz : W.hubD (c.val + 1) q = W.hubD c.val q := by rw [hubD, hubD, hskip q hql hqu]
      have hpq1 : prv q ≠ W.low c := fun h' ↦ hqu (by rw [← nxt_prv q, h', W.nxt_low])
      have hpq2 : prv q ≠ W.up c := fun h' ↦ hqn (by rw [← nxt_prv q, h'])
      rw [hz, g1 _ (fun h' ↦ hqn (W.next_injective _ (congrArg Prod.fst h')))
        (ne_of_fst (fun h' ↦ hql (W.next_injective _ (h'.trans (W.next_low c).symm))))
        (ne_of_fst (fun h' ↦ hqu (W.next_injective _ (h'.trans (W.next_up c).symm))))
        (W.next_ne_pe12 _ _ c 1 (Or.inl rfl)) (W.next_ne_pe12 _ _ c 2 (Or.inr rfl))
        (W.next_ne_ec _ _ c)
        (fun h' ↦ hql (W.next_injective (c.val + 1) (by rw [hskip q hql hqu]; exact h')))
        (fun h' ↦ hqu (W.next_injective (c.val + 1) (by rw [hskip q hql hqu]; exact h'))),
        h.hub, hubD, hubD, hskip _ hpq1 hpq2]
  · -- parked darts
    intro d hd
    have hd' : ¬ W.bornE c.val d.1 := fun h' ↦ hd (W.born_succ c h')
    have k : ∀ x, W.bornE (c.val + 1) x → d.1 ≠ x := fun x hx h' ↦ hd (h' ▸ hx)
    rw [g1 d (fun h' ↦ hd (by rw [h', hP1]; exact W.born_succ_next c _))
      (ne_of_fst (k _ (W.born_succ_pe c 0))) (ne_of_fst (k _ (W.born_succ_pe c 3)))
      (k _ (W.born_succ_pe c 1)) (k _ (W.born_succ_pe c 2))
      (k _ (W.born_succ_ec c)) (k _ (W.born_succ_next c _)) (k _ (W.born_succ_next c _))]
    exact h.parked d hd'
  · -- done darts
    rintro d ⟨hb, hnh⟩
    by_cases hsix : d = (pe (Fin m) c 0, 1) ∨ d = (pe (Fin m) c 1, 1) ∨ d = (pe (Fin m) c 2, 1) ∨
        d = (pe (Fin m) c 3, 1) ∨ d = (ec (Fin m) c, 0) ∨ d = (ec (Fin m) c, 1)
    · exact gadget_done cA ce1 ce2 cB hg τp hκ d hsix
    push Not at hsix
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hsix
    have hd2 : ∀ x : WE m N, d.1 = x → d = (x, 0) ∨ d = (x, 1) := by
      rintro x rfl; rcases d with ⟨x, j⟩; fin_cases j <;> simp
    have vlow : (W.wG star capOf κ).vertex (W.next (c.val + 1) (W.low c), 0) =
        (W.wG star capOf κ).vertex (pe (Fin m) c 1, 0) := by
      rw [vertex_next_zero _ _ _ _ _ c.isLt, W.segV_low]; rfl
    have vup : (W.wG star capOf κ).vertex (W.next (c.val + 1) (W.up c), 0) =
        (W.wG star capOf κ).vertex (pe (Fin m) c 2, 0) := by
      rw [vertex_next_zero _ _ _ _ _ c.isLt, W.segV_up]; rfl
    by_cases he1 : d.1 = pe (Fin m) c 1
    · rcases hd2 _ he1 with rfl | rfl
      · rw [g0 _ (by simp) (by simp) (by simp) (by simp) (by simp), ce10]
        exact ⟨vlow, fun h' ↦ D13 (congrArg Prod.fst h').symm⟩
      · exact absurd rfl s1
    by_cases he2 : d.1 = pe (Fin m) c 2
    · rcases hd2 _ he2 with rfl | rfl
      · rw [g0 _ (by simp) (by simp) (by simp) (by simp) (by simp), ce20]
        exact ⟨vup, fun h' ↦ D24 (congrArg Prod.fst h').symm⟩
      · exact absurd rfl s2
    by_cases hf1 : d.1 = W.next (c.val + 1) (W.low c)
    · rcases hd2 _ hf1 with rfl | rfl
      · rw [g0 _ (ne_of_fst (W.next_succ_ne_pe c _ 0)) (ne_of_fst (W.next_succ_ne_pe c _ 1))
          (ne_of_fst (W.next_succ_ne_pe c _ 2)) (ne_of_fst (W.next_succ_ne_pe c _ 3))
          (W.next_ne_ec _ _ c), cf10]
        exact ⟨vlow.symm, fun h' ↦ D13 (congrArg Prod.fst h')⟩
      · exact absurd rfl (hnh (W.low c))
    by_cases hf2 : d.1 = W.next (c.val + 1) (W.up c)
    · rcases hd2 _ hf2 with rfl | rfl
      · rw [g0 _ (ne_of_fst (W.next_succ_ne_pe c _ 0)) (ne_of_fst (W.next_succ_ne_pe c _ 1))
          (ne_of_fst (W.next_succ_ne_pe c _ 2)) (ne_of_fst (W.next_succ_ne_pe c _ 3))
          (W.next_ne_ec _ _ c), cf20]
        exact ⟨vup.symm, fun h' ↦ D24 (congrArg Prod.fst h')⟩
      · exact absurd rfl (hnh (W.up c))
    have hdP : d ≠ W.hubD c.val (nxt (W.up c)) := by
      rw [hP1]; exact hnh _
    have kg : d.1 ≠ ec (Fin m) c := fun h' ↦ by
      rcases hd2 _ h' with rfl | rfl
      · exact s4 rfl
      · exact s5 rfl
    rw [g1 d hdP s0 s3 he1 he2 kg hf1 hf2]
    refine h.done d ⟨W.born_of_succ c hb he1 he2 kg hf1 hf2, fun q hq ↦ ?_⟩
    by_cases hql : q = W.low c
    · subst hql; rw [hA] at hq; exact s0 hq
    by_cases hqu : q = W.up c
    · subst hqu; rw [hB] at hq; exact s3 hq
    · exact hnh q (by rw [hq, hubD, hubD, hskip q hql hqu])
  · -- `I`-forms
    intro c' hc' hI
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | heq
    · have hcc : c' ≠ c := fun h' ↦ by rw [h'] at hlt; exact lt_irrefl _ hlt
      have old : ∀ k : Fin 4, ∀ x : HalfEdge (WE m N), x.1 = pe (Fin m) c' k ∨ x.1 = ec (Fin m) c' →
          W.stepOp κ c σ x = σ x := by
        intro k x hx
        have n1 : ∀ k', x.1 ≠ pe (Fin m) c k' := by
          intro k' h'; rcases hx with hx | hx <;> rw [hx] at h' <;> simp at h';
            exact hcc h'.1
        have n2 : x.1 ≠ ec (Fin m) c := by
          intro h'; rcases hx with hx | hx <;> rw [hx] at h' <;> simp at h'; exact hcc h'
        have n3 : ∀ p, x.1 ≠ W.next (c.val + 1) p := by
          intro p h'
          rcases hx with hx | hx <;> rw [hx] at h'
          · exact W.next_ne_old _ p c' (by omega) k h'.symm
          · exact W.next_ne_ec _ p c' h'.symm
        have n4 : x ≠ W.hubD c.val (nxt (W.up c)) := by
          intro h'
          have h'' := congrArg Prod.fst h'
          rcases hx with hx | hx <;> rw [hx] at h''
          · exact W.next_ne_old _ _ c' hlt k h''.symm
          · exact W.next_ne_ec _ _ c' h''.symm
        exact g1 x n4 (ne_of_fst (n1 0)) (ne_of_fst (n1 3)) (n1 1) (n1 2) n2 (n3 _) (n3 _)
      obtain ⟨i1, i2, i3, i4⟩ := h.iform c' hlt hI
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [old 0 _ (Or.inr rfl)]; exact i1
      · rw [old 0 _ (Or.inl rfl)]; exact i2
      · rw [old 0 _ (Or.inr rfl)]; exact i3
      · rw [old 2 _ (Or.inl rfl)]; exact i4
    · have : c' = c := Fin.ext heq
      subst this
      exact gadget_iform cA ce1 ce2 cB hg τp hI

end Wiring

end GraphPuzzles.AK18
