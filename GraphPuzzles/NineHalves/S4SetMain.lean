module

public import GraphPuzzles.NineHalves.S4SetBasic
public import GraphPuzzles.NineHalves.S3PathMain

@[expose] public section

/-!
# v1 Lemma 4.6 (`ac:seven`), the case of odd `x`: the intervals of the violating set

* `spoke_one`: the spoke of `1` is the only edge of the lifted path in the cut of a violating set;
* `parity_A`, `parity_B`: the numbers of labels before and after the consecutive labels `0, 1, 2, 3`
  on `A` and the label `0` on `B`;
* `acSevenSetStatement`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4Set

open LoopMultigraph SixFlow FiveFlowOddness S4Rot

variable {n : ℕ} [NeZero n] {F : Frame n} {k x : Fin n} {l : ℕ}

/-- The ends in `U` of the rim edges in the cut are positive. -/
def EndsPositive (F : Frame n) (s : Frame.Vertex n → ℤ) (U : Finset (Frame.Vertex n)) : Prop :=
  ∀ c u, ((c, u) ∈ U → (c, F.succ c u) ∉ U → s (c, u) = 1) ∧
    ((c, u) ∉ U → (c, F.succ c u) ∈ U → s (c, F.succ c u) = 1)

/-- The spoke of `1` is the only spoke of the lifted path in the cut (l.1232). -/
theorem spoke_one (h : Data F k x l) (hcyc : NoCyclicCutBelow F.graph 5)
    {U : Finset (Frame.Vertex n)} (hpos : 0 < ∑ v ∈ U, setSigning F l v)
    (hviol : Violates F.graph 9 5 (setSigning F l) U) (hC : IsCyclicCut F.graph U)
    (hcut : cutCard F.graph U = 5) (hends : EndsPositive F (setSigning F l) U) :
    (∀ u, Frame.IsSplit U u ↔ u = 1) ∧ (false, 1) ∈ U ∧ (true, 1) ∉ U ∧ Frame.IsFull U 0 ∧
      Frame.IsFull U 3 ∧ Frame.IsFull U k ∧ (false, x) ∉ U ∧ (true, x) ∉ U := by
  have h7 := h.seven
  have hl := h.l4
  have hk := h.k4
  have hk' := h.keven
  have hpath := isLabelPath h
  have hnd := S3Lab.liftedPath_nodup hpath.2.1 true
  obtain ⟨d, a, p, q, hP, ha, hsplit, hda, hp, hdU, hdU', hq⟩ :=
    S3Path.sgPathStatement n F hcyc h7 true _ _ hpath (isAlternating h) _ (.inl rfl)
      (fun v hv ↦ by
        obtain rfl : (false, k) = v := Option.some.inj hv
        rw [setSigning_false]; unfold signA; split_ifs <;> omega) U hpos hviol
  have ha' : a = 2 ∨ a = 3 ∨ a = 0 ∨ a = 1 := by simpa using ha
  rcases ha' with rfl | rfl | rfl | rfl
  · -- the spoke of `2`
    exfalso
    obtain rfl : d = true := by
      cases d
      · rw [setSigning_false, h.v2] at hda
        exact absurd hda (by decide)
      · rfl
    obtain ⟨-, h2⟩ := split_unique (p := [(false, k), (true, k)])
      (q := [(false, 2), (false, 3), (true, 3), (true, 0), (false, 0), (false, 1), (true, 1),
        (true, x), (false, x)]) hnd rfl hP
    have h3 := (List.cons.inj h2).2
    have h4 : (true, (0 : Fin n)) ∉ U := hq _ (by rw [h3]; simp)
    have h5 := (S2Five.preFivecutStatement n F hcyc h7 U hC hcut).1 (.inl (true, 0)) (.inr 2)
      (S2Cut.crosses_inl F |>.2 fun h6 ↦ h4 (h6.2 (by rw [h.s02]; exact hdU)))
      (S2Cut.crosses_inr F |>.2 fun h6 ↦ hdU' (h6.2 hdU)) (by simp) 1 1
    exact h5 (congrArg (Prod.mk true) h.s02)
  · -- the spoke of `3`
    exfalso
    obtain rfl : d = false := by
      cases d
      · rfl
      · rw [setSigning_true, S2Dist.dist_self] at hda
        exact absurd hda (by simp [signB])
    obtain ⟨h1, h2⟩ := split_unique
      (p := [(false, k), (true, k), (true, 2), (false, 2)])
      (q := [(true, 3), (true, 0), (false, 0), (false, 1), (true, 1), (true, x), (false, x)])
      hnd rfl hP
    have h3 := (List.cons.inj h2).2
    have h4 : (false, (1 : Fin n)) ∉ U := hq _ (by rw [h3]; simp)
    have h5 : (false, (2 : Fin n)) ∈ U := hp _ (by rw [h1]; simp)
    have h6 := (hends false 1).2 h4 (by rw [h.s12]; exact h5)
    rw [h.s12, setSigning_false, h.v2] at h6
    exact absurd h6 (by decide)
  · -- the spoke of `0`
    exfalso
    obtain rfl : d = false := by
      cases d
      · rfl
      · rw [setSigning_true, h.d0] at hda
        exact absurd hda (by simp [signB])
    obtain ⟨-, h2⟩ := split_unique
      (p := [(false, k), (true, k), (true, 2), (false, 2), (false, 3), (true, 3), (true, 0)])
      (q := [(false, 1), (true, 1), (true, x), (false, x)]) hnd rfl hP
    exact absurd (congrArg Prod.fst (List.cons.inj h2).1) (by simp)
  · -- the spoke of `1`
    obtain rfl : d = false := by
      cases d
      · rfl
      · have h1 := h.leven
        rw [setSigning_true, h.d1] at hda
        unfold signB at hda
        split_ifs at hda <;> omega
    obtain ⟨h1, h2⟩ := split_unique
      (p := [(false, k), (true, k), (true, 2), (false, 2), (false, 3), (true, 3), (true, 0),
        (false, 0)])
      (q := [(true, 1), (true, x), (false, x)]) hnd rfl hP
    have h3 := (List.cons.inj h2).2
    refine ⟨hsplit, hdU, hdU', ⟨hp _ ?_, hp _ ?_⟩, ⟨hp _ ?_, hp _ ?_⟩, ⟨hp _ ?_, hp _ ?_⟩,
      hq _ ?_, hq _ ?_⟩
    any_goals rw [h1]; simp
    all_goals rw [h3]; simp

/-- The labels of `U` on `A`: `p` labels before `0`, the labels `0, 1, 2, 3` and `q` labels after
`3`, with even `p`, `q`. -/
theorem parity_A (h : Data F k x l) {U : Finset (Frame.Vertex n)}
    (hK : F.IsInterval false (Frame.onRim false U)) (hends : EndsPositive F (setSigning F l) U)
    (h0 : (false, 0) ∈ U) (h3 : (false, 3) ∈ U) (hx : (false, x) ∉ U) :
    ∃ p q, Even p ∧ Even q ∧ p + q + 4 < n ∧
      ∀ u : Fin n, (false, u) ∈ U ↔ (u.val ≤ 3 + q ∨ n ≤ u.val + p) := by
  obtain ⟨a, b, hab⟩ := interval_around hK (w := 0) (by rwa [S2Cut.mem_onRim])
  have hv : ∀ u : Fin n, F.dist false 0 u = u.val := fun u ↦ by
    have h1 := numbered_dist_cases h.num 0 u
    have v0 : (0 : Fin n).val = 0 := rfl
    omega
  simp only [S2Cut.mem_onRim, hv] at hab
  have hn := h.odd
  have h7 := h.seven
  have hx4 := h.x4
  have hxn := x.isLt
  rw [hab] at hx
  rw [hab, h.v3] at h3
  have hb : b % 2 = 1 := by
    have e1 : F.succ false ⟨b, by omega⟩ = ⟨b + 1, by omega⟩ :=
      S4Evn.succ_false_eq h.num (by omega) rfl
    have e2 := (hends false ⟨b, by omega⟩).1 ((hab _).2 (.inl le_rfl))
      (by rw [e1, hab]; dsimp only; omega)
    rw [setSigning_false] at e2
    unfold signA at e2
    dsimp only at e2
    split_ifs at e2; omega
  have ha : a % 2 = 0 := by
    by_contra ha
    have e1 : F.succ false ⟨n - a - 1, by omega⟩ = ⟨n - a, by omega⟩ :=
      S4Evn.succ_false_eq h.num (by omega) (by dsimp only; omega)
    have e2 := (hends false ⟨n - a - 1, by omega⟩).2 (by rw [hab]; dsimp only; omega)
      (by rw [e1, hab]; dsimp only; omega)
    rw [e1, setSigning_false] at e2
    unfold signA at e2
    dsimp only at e2
    split_ifs at e2; omega
  refine ⟨a, b - 3, Nat.even_iff.2 ha, Nat.even_iff.2 (by omega), by omega, fun u ↦ ?_⟩
  rw [hab]
  omega

/-- The labels of `U` on `B`: `a` labels before `0`, the label `0` and `b` labels after `0`, with
even `a`, `b`. -/
theorem parity_B (h : Data F k x l) {U : Finset (Frame.Vertex n)}
    (hK : F.IsInterval true (Frame.onRim true U)) (hends : EndsPositive F (setSigning F l) U)
    (h0 : (true, 0) ∈ U) (h3 : (true, 3) ∈ U) (hk : (true, k) ∈ U) (h1 : (true, 1) ∉ U)
    (hx : (true, x) ∉ U) :
    ∃ a b, Even a ∧ Even b ∧ a + b + 3 ≤ n ∧
      ∀ u : Fin n, (true, u) ∈ U ↔ (F.dist true 0 u ≤ b ∨ n ≤ F.dist true 0 u + a) := by
  obtain ⟨a, b, hab⟩ := interval_around hK (w := 0) (by rwa [S2Cut.mem_onRim])
  simp only [S2Cut.mem_onRim] at hab
  have hn := h.odd
  have hl := h.l4
  have hl' := h.leven
  have hln := h.ln
  -- the distances from `3` and from `0`
  have hd : ∀ u : Fin n, F.dist true 3 u = F.dist true 0 u + 1 ∨
      (F.dist true 3 u = 0 ∧ F.dist true 0 u + 1 = n) := fun u ↦ by
    have e1 := S2Dist.dist_add_cases F true 3 0 u
    have e2 := S2Dist.dist_lt F true 0 u
    have e3 := S2Dist.dist_lt F true 3 u
    have e4 := h.d0
    omega
  have d3 := hd 3
  have dk := hd k
  have d1 := hd 1
  have dx := hd x
  rw [S2Dist.dist_self] at d3
  rw [h.dk] at dk
  rw [h.d1] at d1
  rw [h.dx] at dx
  rw [hab] at h1 h3 hk hx
  have hb : b % 2 = 0 := by
    have e0 := S2Dist.dist_fwd F true 0 (i := b) (by omega)
    have e1 := S2Dist.dist_fwd F true 0 (i := b + 1) (by omega)
    have e2 := (hends true (F.fwd true 0 b)).1 (by rw [hab]; omega)
      (by rw [S2Dist.succ_fwd, hab]; omega)
    have e3 := hd (F.fwd true 0 b)
    rw [setSigning_true] at e2
    unfold signB at e2
    split_ifs at e2 <;> omega
  have ha : a % 2 = 0 := by
    have e0 := S2Dist.dist_fwd F true 0 (i := n - a - 1) (by omega)
    have e1 := S2Dist.dist_fwd F true 0 (i := n - a - 1 + 1) (by omega)
    have e2 := (hends true (F.fwd true 0 (n - a - 1))).2 (by rw [hab]; omega)
      (by rw [S2Dist.succ_fwd, hab]; omega)
    have e3 := hd (F.fwd true 0 (n - a - 1 + 1))
    rw [S2Dist.succ_fwd, setSigning_true] at e2
    unfold signB at e2
    split_ifs at e2 <;> omega
  exact ⟨a, b, Nat.even_iff.2 ha, Nat.even_iff.2 hb, by omega, hab⟩

/-- The parts "The case of odd `x`" and "The intervals of `U`" of the proof of v1 Lemma 4.6. -/
theorem acSevenSetStatement : AcSevenSetStatement := by
  intro n _ F hF hodd
  obtain ⟨k, x, l, h⟩ := exists_data hF hodd
  have h7 := h.seven
  have hcyc := hF.counter.cyc
  have hdeg := S2Num.degree_graph F
  have hM := isAlternating h
  have hIneq : SgIneqStatement.{0, 0} := S3Ineq.sgIneqStatement S3Arith.sgArithStatement.{0, 0}
  -- the violating set
  obtain ⟨U, hpos, hviol⟩ := (S3Arith.sgComplementStatement.{0, 0} _ _ F.graph _ 9 5 (by norm_num)
    (hIneq _ _ F.graph hdeg _ _ hM).2.1.2).2
      (S2Bas.preCounterStatement n F hF.counter _ (isSigning l))
  obtain ⟨⟨hcut, -⟩, -, hedge, -, hC⟩ :=
    S3Viol.sgViolatingStatement.{0, 0} hIneq _ _ F.graph hdeg hcyc _ _ hM U hpos hviol
  have hends : EndsPositive F (setSigning F l) U := fun c u ↦
    ⟨fun h1 h2 ↦ ((hedge (.inl (c, u)) (.inl ⟨h1, h2⟩)).2 0).1 h1,
      fun h1 h2 ↦ ((hedge (.inl (c, u)) (.inr ⟨h1, h2⟩)).2 1).1 h2⟩
  obtain ⟨hsplit, a1, b1, f0, f3, fk, ax, bx⟩ := spoke_one h hcyc hpos hviol hC hcut hends
  obtain ⟨-, -, hint, -⟩ := S2Five.preFivecutStatement n F hcyc h7 U hC hcut
  obtain ⟨p, q, hp, hq, hpq, hA⟩ := parity_A h (hint false).1 hends f0.1 f3.1 ax
  obtain ⟨a, b, ha, hb, hab, hB⟩ := parity_B h (hint true).1 hends f0.2 f3.2 fk.2 b1 bx
  -- the full labels are the labels of `U` on `B`
  have hI : ∀ u, u ∈ Frame.fullLabels U ↔ (true, u) ∈ U := fun u ↦ by
    rw [S2Cut.mem_fullLabels]
    refine ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨?_, h1⟩⟩
    by_contra h2
    have h3 := (hsplit u).1 fun h3 ↦ h2 (h3.2 h1)
    exact b1 (h3 ▸ h1)
  refine ⟨Frame.fullLabels U, p, q, a, b, hp, hq, ha, hb, hpq, hab, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · rwa [hI]
  · rw [← hA, hI]
    constructor
    · rintro (h1 | rfl)
      · exact ((S2Cut.mem_fullLabels).1 ((hI u).2 h1)).1
      · exact a1
    · intro h1
      by_contra h2
      rw [not_or] at h2
      exact h2.2 ((hsplit u).1 fun h3 ↦ h2.1 (h3.1 h1))
  · rw [hI, hB]

end S4Set
end NineHalves
end GraphPuzzles
