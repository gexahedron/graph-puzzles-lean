module

public import GraphPuzzles.AK18.WiringOrg
public import GraphPuzzles.AK18.Suppress

@[expose] public section

/-!
# The uncrossed configuration is a subdivision of `G`

Let the strand ending at the final position `p` start at the half-edge `fin p` of `G`
(`star (org N p) = G.vertex (fin p)`), and let the cap of `p` be the edge `(fin p).1`.  Then the
configuration `κ ≡ U` is a subdivision of `G`: reversing the port edges `0, 3` and the final edges
at the first end of their caps, every vertex other than a star is the tail of exactly one edge,
and suppressing all edges but the final edges at the second ends of the caps gives `G`
(`flowPoly_wU`).
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function Equiv GraphPuzzles.Planarity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

section Flip

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Reversal of the edges selected by `fl`. -/
def flipG (G : LoopMultigraph V E) (fl : E → Bool) : LoopMultigraph V E :=
  ⟨fun x i ↦ G.endAt x (if fl x then Fin.rev i else i)⟩

theorem flowPoly_flipG (G : LoopMultigraph V E) (fl : E → Bool) :
    flowPoly (flipG G fl) = flowPoly G :=
  (flowPoly_eq_of_relabel (G := G) (G' := flipG G fl)
    ⟨Equiv.refl _, id, fl, fun _ _ ↦ rfl, fun _ _ _ _ h ↦ h⟩).symm

theorem degree_flipG (G : LoopMultigraph V E) (fl : E → Bool) (w : V) :
    (flipG G fl).degree w = G.degree w := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  refine Fintype.card_congr ((Equiv.prodShear (Equiv.refl E)
    fun x ↦ if fl x then Fin.revPerm else Equiv.refl _).subtypeEquiv fun h ↦ ?_)
  simp only [flipG, LoopMultigraph.vertex, Equiv.prodShear_apply, Equiv.refl_apply]
  split_ifs <;> simp

theorem eq_or_eq_of_degree_two (G : LoopMultigraph V E) (w : V) (hd : G.degree w ≤ 2)
    {a b : HalfEdge E} (ha : G.vertex a = w) (hb : G.vertex b = w) (hab : a ≠ b)
    (h : HalfEdge E) (hh : G.vertex h = w) : h = a ∨ h = b := by
  by_contra hc
  push Not at hc
  have : 2 < G.degree w := by
    unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
    exact Fintype.two_lt_card_iff.mpr ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨h, hh⟩, fun e ↦ hab (congrArg Subtype.val e),
      fun e ↦ hc.1 (congrArg Subtype.val e).symm, fun e ↦ hc.2 (congrArg Subtype.val e).symm⟩
  omega

theorem card_cap (fin : Fin m ≃ HalfEdge E) (t : E) : Fintype.card {p // (fin p).1 = t} = 2 := by
  have e : {p // (fin p).1 = t} ≃ Fin 2 :=
    { toFun := fun p ↦ (fin p.1).2
      invFun := fun i ↦ ⟨fin.symm (t, i), by simp⟩
      left_inv := fun p ↦ Subtype.ext (by obtain ⟨p, hp⟩ := p; simp only; rw [← hp]; simp)
      right_inv := fun i ↦ by simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

end Flip

namespace Wiring

variable {m N : ℕ} (W : Wiring m N) {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [DecidableEq E] (star : Fin m → V) (fin : Fin m ≃ HalfEdge E)

/-- The reversed edges: port edges `0, 3` and final edges at the first ends of their caps. -/
def flE : WE m N → Bool
  | Sum.inl p => decide ((fin p).2 = 0)
  | Sum.inr (Sum.inl (_, k)) => decide (k = 0 ∨ k = 3)
  | Sum.inr (Sum.inr _) => false

/-- The kept edges: final edges at the second ends of their caps. -/
def keepB : WE m N → Bool
  | Sum.inl p => decide ((fin p).2 = 1)
  | Sum.inr _ => false

/-- The cap function. -/
def capF (p : Fin m) : E := (fin p).1

/-- The first position of a cap. -/
def capPos (t : E) : Fin m := fin.symm (t, 0)

/-- The reversed uncrossed configuration. -/
abbrev wF := flipG (W.wU star (capF fin)) (flE fin)

/-- The suppressed edges. -/
def supS : Finset (WE m N) := Finset.univ.filter fun x ↦ keepB fin x = false

theorem capPos_capF {p : Fin m} (hp : (fin p).2 = 0) : capPos fin (capF fin p) = p := by
  unfold capPos capF; rw [← hp]; simp

theorem fin_ne_one {p : Fin m} (hp : ¬ (fin p).2 = 1) : (fin p).2 = 0 := by
  have := (fin p).2.isLt; ext; simp only [Fin.ext_iff] at hp; simp; omega

theorem mem_supS (x : WE m N) : x ∈ supS fin ↔ keepB fin x = false := by simp [supS]

/-! Ends of the reversed graph. -/

section Ends

variable (p : Fin m) (c : Fin N)

theorem wF_inl (i : Fin 2) : (W.wF star fin).endAt (Sum.inl p) i =
    Sum.inl ((W.wK star (capF fin)).endAt p (if (fin p).2 = 0 then Fin.rev i else i)) := by
  simp [flipG, flE]

theorem wF_pe0_0 : (W.wF star fin).endAt (pe (Fin m) c 0) 0 = Sum.inr (c, 0) := rfl
theorem wF_pe0_1 : (W.wF star fin).endAt (pe (Fin m) c 0) 1 =
    Sum.inl (W.segV star c.val (W.low c)) := rfl
theorem wF_pe1_0 : (W.wF star fin).endAt (pe (Fin m) c 1) 0 = Sum.inl (Sum.inr (Sum.inl (c, 0))) :=
  rfl
theorem wF_pe1_1 : (W.wF star fin).endAt (pe (Fin m) c 1) 1 = Sum.inr (c, 2) := rfl
theorem wF_pe2_0 : (W.wF star fin).endAt (pe (Fin m) c 2) 0 = Sum.inl (Sum.inr (Sum.inl (c, 1))) :=
  rfl
theorem wF_pe2_1 : (W.wF star fin).endAt (pe (Fin m) c 2) 1 = Sum.inr (c, 0) := rfl
theorem wF_pe3_0 : (W.wF star fin).endAt (pe (Fin m) c 3) 0 = Sum.inr (c, 1) := rfl
theorem wF_pe3_1 : (W.wF star fin).endAt (pe (Fin m) c 3) 1 =
    Sum.inl (W.segV star c.val (W.up c)) := rfl
theorem wF_ec_0 : (W.wF star fin).endAt (ec (Fin m) c) 0 = Sum.inr (c, 2) := rfl
theorem wF_ec_1 : (W.wF star fin).endAt (ec (Fin m) c) 1 = Sum.inr (c, 1) := rfl

/-- The near dart of an edge in the reversed graph. -/
def nearI (x : WE m N) : Fin 2 := if flE fin x then 1 else 0

theorem vertex_nearI (x : WE m N) :
    (W.wF star fin).vertex (x, nearI fin x) = (W.wU star (capF fin)).vertex (x, 0) := by
  unfold nearI
  cases h : flE fin x <;> simp [LoopMultigraph.vertex, flipG, h]

end Ends

theorem degree_wF (w : WVt m N V E) :
    (W.wF star fin).degree w = dExp star (capF fin) w := by
  rw [degree_flipG, degree_wU]

theorem degree_wF_two (w : WVt m N V E) (hw : ∀ s, w ≠ Sum.inl (Sum.inl s)) :
    (W.wF star fin).degree w ≤ 2 := by
  rw [degree_wF]
  rcases w with (s | ⟨c, j⟩ | t) | ⟨c, j⟩
  · exact absurd rfl (hw s)
  · simp [dExp]
  · simp only [dExp]; rw [show Fintype.card {p // capF fin p = t} = 2 from card_cap fin t]
  · simp [dExp]

/-- Every vertex other than a star is the tail of a suppressed edge. -/
theorem exists_tail (w : WVt m N V E) (hw : ∀ s, w ≠ Sum.inl (Sum.inl s)) :
    ∃ s ∈ supS fin, (W.wF star fin).endAt s 0 = w := by
  rcases w with (s | ⟨c, j⟩ | t) | ⟨c, j⟩
  · exact absurd rfl (hw s)
  · fin_cases j
    · exact ⟨pe (Fin m) c 1, by simp [mem_supS, keepB], rfl⟩
    · exact ⟨pe (Fin m) c 2, by simp [mem_supS, keepB], rfl⟩
  · refine ⟨Sum.inl (capPos fin t), by simp [mem_supS, keepB, capPos], ?_⟩
    rw [wF_inl]; simp [capPos, capF, wK]
  · fin_cases j
    · exact ⟨pe (Fin m) c 0, by simp [mem_supS, keepB], rfl⟩
    · exact ⟨pe (Fin m) c 3, by simp [mem_supS, keepB], rfl⟩
    · exact ⟨ec (Fin m) c, by simp [mem_supS, keepB], rfl⟩

/-- The suppressed edge with a given tail. -/
def untail : WVt m N V E → Option (WE m N)
  | Sum.inl (Sum.inl _) => none
  | Sum.inl (Sum.inr (Sum.inl (c, j))) => some (pe (Fin m) c (if j = 0 then 1 else 2))
  | Sum.inl (Sum.inr (Sum.inr t)) => some (Sum.inl (capPos fin t))
  | Sum.inr (c, j) => some (if j = 0 then pe (Fin m) c 0 else if j = 1 then pe (Fin m) c 3
      else ec (Fin m) c)

theorem untail_tail (s : WE m N) (hs : s ∈ supS fin) :
    untail fin ((W.wF star fin).endAt s 0) = some s := by
  rw [mem_supS] at hs
  rcases s with p | ⟨c, k⟩ | c
  · have hp : (fin p).2 = 0 := fin_ne_one fin (by simpa [keepB] using hs)
    rw [wF_inl]; simp [hp, wK, untail, capPos_capF fin hp]
  · fin_cases k <;> rfl
  · rfl


/-- The suppression data are valid. -/
theorem suppressHyp :
    SuppressHyp (W.wF star fin) (supS fin) (W.psi star (capPos fin)) (rk (m := m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the other dart at each tail
    intro s hs
    have hs' := (mem_supS fin s).mp hs
    have two : ∀ (a b : HalfEdge (WE m N)), a ≠ b → a.1 ≠ s →
        (W.wF star fin).vertex a = (W.wF star fin).endAt s 0 →
        (W.wF star fin).vertex b = (W.wF star fin).endAt s 0 → b = (s, 0) →
        (∀ s', (W.wF star fin).endAt s 0 ≠ Sum.inl (Sum.inl s')) →
        ∃ d : HalfEdge (WE m N), d.1 ≠ s ∧ (W.wF star fin).vertex d = (W.wF star fin).endAt s 0 ∧
          ∀ h, (W.wF star fin).vertex h = (W.wF star fin).endAt s 0 → h = (s, 0) ∨ h = d := by
      rintro a b hab has ha hb rfl hw
      refine ⟨a, has, ha, fun h hh ↦ ?_⟩
      rcases eq_or_eq_of_degree_two _ _ (W.degree_wF_two star fin _ hw) ha hb hab h hh with e | e
      · exact Or.inr e
      · exact Or.inl e
    rcases s with p | ⟨c, k⟩ | c
    · have hp : (fin p).2 = 0 := fin_ne_one fin (by simpa [keepB] using hs')
      set p' := fin.symm (capF fin p, 1)
      have hp' : (fin p').2 = 1 := by simp [p']
      have hne : p' ≠ p := fun e ↦ by rw [e, hp] at hp'; exact absurd hp' (by decide)
      refine two (Sum.inl p', 1) _ (fun e ↦ hne (Sum.inl_injective (congrArg Prod.fst e)))
        (fun e ↦ hne (Sum.inl_injective e)) ?_ rfl rfl ?_
      · simp only [LoopMultigraph.vertex]
        rw [wF_inl, wF_inl, ite_eq_right (by rw [hp']; decide), ite_eq_left hp]
        simp [wK, capF, p']
      · rw [wF_inl, ite_eq_left hp]; simp [wK]
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl
      · exact two (pe (Fin m) c 2, 1) _ (by simp) (by simp) rfl rfl rfl (by simp [wF_pe0_0])
      · refine two (W.next (c.val + 1) (W.low c), nearI (N := N) fin (W.next (c.val + 1) (W.low c))) (pe (Fin m) c 1, 0)
          (fun e ↦ W.next_succ_ne_pe c _ 1 (congrArg Prod.fst e))
          (W.next_succ_ne_pe c _ 1) ?_ rfl rfl (by simp [wF_pe1_0])
        rw [vertex_nearI, W.vertex_next_zero star _ _ _ c.isLt, W.segV_low]; rfl
      · refine two (W.next (c.val + 1) (W.up c), nearI (N := N) fin (W.next (c.val + 1) (W.up c))) (pe (Fin m) c 2, 0)
          (fun e ↦ W.next_succ_ne_pe c _ 2 (congrArg Prod.fst e))
          (W.next_succ_ne_pe c _ 2) ?_ rfl rfl (by simp [wF_pe2_0])
        rw [vertex_nearI, W.vertex_next_zero star _ _ _ c.isLt, W.segV_up]; rfl
      · exact two (ec (Fin m) c, 1) _ (by simp) (by simp) rfl rfl rfl (by simp [wF_pe3_0])
    · exact two (pe (Fin m) c 1, 1) _ (by simp) (by simp) rfl rfl rfl (by simp [wF_ec_0])
  · -- tails are distinct
    intro s hs s' hs' h
    have := (W.untail_tail star fin s hs).symm.trans ((congrArg (untail fin) h).trans
      (W.untail_tail star fin s' hs'))
    exact Option.some_injective _ this
  · -- the rank drops along suppressed edges
    intro s hs
    have hs' := (mem_supS fin s).mp hs
    rcases s with p | ⟨c, k⟩ | c
    · have hp : (fin p).2 = 0 := fin_ne_one fin (by simpa [keepB] using hs')
      rw [wF_inl, wF_inl, ite_eq_left hp, ite_eq_left hp]
      have := W.rk_segV (T := E) star N le_rfl p
      have e0 : Fin.rev (0 : Fin 2) = 1 := rfl
      have e1 : Fin.rev (1 : Fin 2) = 0 := rfl
      rw [e0, e1]
      simp only [wK, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp [rk] at this ⊢; omega
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl
      · have := W.rk_segV (T := E) star c.val c.isLt.le (W.low c)
        rw [wF_pe0_0, wF_pe0_1]; exact lt_of_le_of_lt this (by simp [rk])
      · simp [wF_pe1_0, wF_pe1_1, rk]
      · simp [wF_pe2_0, wF_pe2_1, rk]
      · have := W.rk_segV (T := E) star c.val c.isLt.le (W.up c)
        rw [wF_pe3_0, wF_pe3_1]; exact lt_of_le_of_lt this (by simp [rk])
    · simp [wF_ec_0, wF_ec_1, rk]
  · -- `psi` is constant along suppressed edges
    intro s hs
    have hs' := (mem_supS fin s).mp hs
    rcases s with p | ⟨c, k⟩ | c
    · have hp : (fin p).2 = 0 := fin_ne_one fin (by simpa [keepB] using hs')
      rw [wF_inl, wF_inl, ite_eq_left hp, ite_eq_left hp]
      have h1 := W.psi_segV star (capPos fin) N le_rfl p
      simp only [wK, Fin.rev, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
      simp only [Fin.isValue, Fin.val_one, Fin.val_zero] at h1 ⊢
      simp [psi, capPos_capF fin hp] at h1 ⊢
      exact h1.symm
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl
      · rw [wF_pe0_0, wF_pe0_1, W.psi_segV star _ _ c.isLt.le]; simp [psi]
      · rw [wF_pe1_0, wF_pe1_1]; simp [psi, W.org_succ_low]
      · rw [wF_pe2_0, wF_pe2_1]; simp [psi, W.org_succ_up]
      · rw [wF_pe3_0, wF_pe3_1, W.psi_segV star _ _ c.isLt.le]; simp [psi]
    · rw [wF_ec_0, wF_ec_1]; simp [psi]
  · -- the stars are fixed
    intro h hh
    by_cases hw : ∃ s, (W.wF star fin).vertex h = Sum.inl (Sum.inl s)
    · obtain ⟨s, hs⟩ := hw; rw [hs]; rfl
    · push Not at hw
      obtain ⟨s, hs, e⟩ := W.exists_tail star fin _ hw
      exact absurd e (hh s hs)

/-- The final edge at the second end of each cap. -/
def keptEdge (e : E) : {x : WE m N // x ∉ supS (N := N) fin} :=
  ⟨Sum.inl (fin.symm (e, 1)), by simp [mem_supS, keepB]⟩

theorem keptEdge_bijective : Bijective (keptEdge (N := N) fin) := by
  refine ⟨fun e e' h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have := congrArg (fun x ↦ fin (Sum.elim id (fun _ ↦ fin.symm (e, 1)) x.1)) h
    simpa [keptEdge] using this
  · rw [mem_supS] at hx
    rcases x with p | x
    · have hp : (fin p).2 = 1 := by simpa [keepB] using hx
      refine ⟨(fin p).1, Subtype.ext ?_⟩
      simp only [keptEdge]; rw [← hp]; simp
    · simp [keepB] at hx

/-- **The uncrossed configuration of a wiring diagram of `G` has the flow polynomial of `G`.** -/
theorem flowPoly_wU (G : LoopMultigraph V E)
    (hst : ∀ p, star (W.org N p) = G.vertex (fin p)) :
    flowPoly (W.wU star (capF fin)) = flowPoly G := by
  rw [← flowPoly_flipG _ (flE fin)]
  rw [flowPoly_suppress (W.psi star (capPos fin)) (rk (m := m)) _ _ _ _ rfl
    (W.suppressHyp star fin)]
  symm
  refine flowPoly_eq_of_relabel (G := G) ⟨Equiv.ofBijective _ (keptEdge_bijective (N := N) fin),
    fun v ↦ Sum.inl (Sum.inl v), fun _ ↦ true, fun e i ↦ ?_, fun e i e' i' h ↦ by simpa using h⟩
  simp only [Equiv.ofBijective_apply, keptEdge, suppress, ite_true]
  have h1 : (fin (fin.symm (e, 1))).2 = 1 := by simp
  rw [wF_inl, ite_eq_right (by rw [h1]; decide)]
  fin_cases i
  · have := W.psi_segV star (capPos fin) N le_rfl (fin.symm (e, 1))
    simp only [wK, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at this ⊢
    rw [this, sv, hst]; simp; rfl
  · simp [wK, psi, sv, hst, capF, capPos]; rfl

end Wiring

end GraphPuzzles.AK18
