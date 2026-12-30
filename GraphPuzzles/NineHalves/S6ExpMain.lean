module

public import GraphPuzzles.NineHalves.S3PathMain
public import GraphPuzzles.NineHalves.S5BisMain
public import GraphPuzzles.NineHalves.S2BasMain
public import GraphPuzzles.NineHalves.S6RegMain
public import GraphPuzzles.NineHalves.S6SplMain

@[expose] public section

/-! # The uncovered vertices of an alternating matching -/

namespace GraphPuzzles
namespace NineHalves
namespace S6Exp

open LoopMultigraph SixFlow FiveFlowOddness

section General

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {M : Finset E} {s : V → ℤ}

omit [DecidableEq E] in
/-- Every edge whose ends have the same sign belongs to `M`, so the number of neighbours of `v` of its own
sign is at most the degree of `v` in `M`. -/
theorem sameColourDegree_le (h : IsAlternating G M s) (v : V) :
    Frank.sameColourDegree G (fun w ↦ decide (s w = 1)) v ≤ G.degreeIn M v := by
  classical
  rw [S3Viol.degreeIn_eq_sum, Frank.sameColourDegree,
    ← Finset.sum_subset (Finset.subset_univ M) fun e _ he ↦ ?_]
  · refine Finset.sum_le_sum fun e _ ↦ Nat.add_le_add ?_ ?_ <;> split_ifs <;> simp_all
  · have ha := h.alt e he
    have hne : decide (s (G.endAt e 0) = 1) ≠ decide (s (G.endAt e 1) = 1) := by
      rcases h.sign (G.endAt e 1) with h1 | h1 <;> rw [ha, h1] <;> decide
    have h1 : ¬ (G.endAt e 0 = v ∧ decide (s (G.endAt e 1) = 1) = decide (s v = 1)) := by
      rintro ⟨rfl, h⟩
      exact hne h.symm
    have h2 : ¬ (G.endAt e 1 = v ∧ decide (s (G.endAt e 0) = 1) = decide (s v = 1)) := by
      rintro ⟨rfl, h⟩
      exact hne h
    simp only [h1, h2, ↓reduceIte, Nat.add_zero]

/-- The signing of an alternating pair in a cubic graph is a 2-bisection. -/
theorem isBisection (hdeg : ∀ v, G.degree v = 3) (h : IsAlternating G M s) :
    IsBisection G s :=
  ⟨h.sign, (S3Ineq.sgIneqStatement S3Arith.sgArithStatement V E G hdeg M s h).2.1.2,
    fun v ↦ (sameColourDegree_le h v).trans (h.matching v)⟩

omit [DecidableEq E] in
/-- In a cubic graph of girth at least five, a set that contains a cycle and is left by five edges has at
least five vertices. -/
theorem five_le_card (hdeg : ∀ v, G.degree v = 3) (hg : GirthAtLeast G 5) {X : Finset V}
    (hX : HasCycle G X) (h5 : cutCard G X = 5) : 5 ≤ X.card := by
  classical
  obtain ⟨C, hne, -, hev, hin⟩ := hX
  have h1 := Forest.cutCountStatement V E G hdeg X
  have h2 : C.card ≤ insideCard G Finset.univ X :=
    Finset.card_le_card fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hin e he⟩
  have h3 := hg C hne hev
  omega

end General

variable {n : ℕ} [NeZero n] {F : Frame n} {M : Finset (Frame.Edge n)} {s : Frame.Vertex n → ℤ}

/-- Part (i) for a violating set of positive sum: it contains the negative exposed vertex and not the
positive one. -/
theorem substantial_of_pos (hF : F.IsCounter) (h : IsAlternating F.graph M s)
    {U : Finset (Frame.Vertex n)} (hpos : 0 < ∑ v ∈ U, s v) (hU : Violates F.graph 9 5 s U) :
    F.IsSubstantial U ∧
      ∀ v ∈ Frank.missed F.graph M, (s v = -1 → v ∈ U) ∧ (s v = 1 → v ∉ U) := by
  have hdeg := S2Num.degree_graph F
  obtain ⟨⟨hc, hs⟩, hex, -, -, hcyc⟩ :=
    S3Viol.sgViolatingStatement (S3Ineq.sgIneqStatement S3Arith.sgArithStatement) _ _ F.graph
      hdeg hF.cyc M s h U hpos hU
  have hb := isBisection hdeg h
  have hg := (S2Bas.preBasicStatement n F hF.cyc).2.1
  have hcc : cutCard F.graph Uᶜ = 5 :=
    ((S2Gen.preSubmodStatement _ _ F.graph U U).2.2.1).trans hc
  have hsc : ∑ v ∈ Uᶜ, s v = -3 := by
    rw [((S3Arith.sgComplementStatement _ _ F.graph s 9 5 (by norm_num) hb.2.1).1 U).1, hs]
  have hbis := S5Bis.mkBisectionStatement S2Num.preGraphStatement S2Bas.preBasicStatement n F
    hF.cyc hF.seven s hb
  have key : ∀ X : Finset (Frame.Vertex n), HasCycle F.graph X → cutCard F.graph X = 5 →
      |∑ v ∈ X, s v| = 3 → 5 < X.card := by
    intro X hX hX5 hX3
    have h1 : X.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h0 ↦ by simp [h0] at hX3
    have h2 : X ≠ Finset.univ := fun h0 ↦ by simp [h0, hb.2.1] at hX3
    have h3 := (hbis X h1 h2).2 hX5 hX3
    have h4 := five_le_card hdeg hg hX hX5
    omega
  exact ⟨⟨hcyc, hc, key U hcyc.1 hc (by rw [hs]; norm_num),
    key Uᶜ hcyc.2 hcc (by rw [hsc]; norm_num)⟩, hex⟩

/-- **v1 Lemma 6.6** (`loc:exposed`), part (i). -/
theorem locExposedStatement1 : LocExposedStatement1 := by
  intro n _ F hF M s h
  have hdeg := S2Num.degree_graph F
  have hb := isBisection hdeg h
  refine ⟨hb, fun U hU ↦ ?_⟩
  obtain ⟨p, q, hm, hp, hq⟩ :=
    (S3Ineq.sgIneqStatement S3Arith.sgArithStatement _ _ F.graph hdeg M s h).2.1.1
  have hpm : p ∈ Frank.missed F.graph M := by simp [hm]
  have hqm : q ∈ Frank.missed F.graph M := by simp [hm]
  have hcomp := (S3Arith.sgComplementStatement _ _ F.graph s 9 5 (by norm_num) hb.2.1).1 U
  rcases lt_trichotomy (∑ v ∈ U, s v) 0 with h0 | h0 | h0
  · obtain ⟨h1, h2⟩ := substantial_of_pos hF h (U := Uᶜ) (by rw [hcomp.1]; omega)
      (hcomp.2.2 hU)
    refine ⟨by simpa using S6Reg.IsSubstantial.compl h1, ?_⟩
    have hpU : p ∈ U := by simpa using (h2 p hpm).2 hp
    have hqU : q ∉ U := by simpa using (h2 q hqm).1 hq
    rw [hm, Finset.filter_insert, Finset.filter_singleton]
    simp [hpU, hqU]
  · have hU' := hU
    simp only [Violates, h0, abs_zero, mul_zero] at hU'
    omega
  · obtain ⟨h1, h2⟩ := substantial_of_pos hF h h0 hU
    refine ⟨h1, ?_⟩
    have hpU := (h2 p hpm).2 hp
    have hqU := (h2 q hqm).1 hq
    rw [hm, Finset.filter_insert, Finset.filter_singleton]
    simp [hpU, hqU]

end S6Exp
end NineHalves
end GraphPuzzles
