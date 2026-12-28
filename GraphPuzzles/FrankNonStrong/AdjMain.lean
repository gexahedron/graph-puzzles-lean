module

public import GraphPuzzles.FrankNonStrong.AdjOdd
public import GraphPuzzles.FrankNonStrong.AdjFactor

@[expose] public section

/-!
# The contract theorems of Sections 3 and 7

Lemmas 3.1–3.4, Theorem 3.5, Lemma 7.1, Proposition 4.2 of Nedela and Škoviera for snarks, and the
critical edges of the classes of Corollary 1.3.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Adj

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation FrankPermutation.FMarks

universe u v

set_option linter.unusedSectionVars false

/-! ### Section 3 -/

/-- **Lemma 3.1** (`adj:criterion`). -/
theorem criterionStatement (hC : CutsStatement.{u, v}) (hSt : StrongStatement.{u, v})
    (hW : WeightStatement.{u, v}) (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) : CriterionStatement.{u, v} :=
  criterion_core hC hSt hW hK hKD hCr

/-- **Lemma 3.2** (`adj:restriction`). -/
theorem restrictionStatement (hb : SnarkBasicStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) : RestrictionStatement.{u, v} :=
  restriction_core hb hr hPa hCr

/-- **Lemma 3.3** (`adj:count`). -/
theorem crossingCountStatement (hb : SnarkBasicStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hK : KempeStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) :
    CrossingCountStatement.{u, v} :=
  crossingCount_core hb hr hPa hK hCr

/-- **Lemma 3.4** (`adj:odd`). -/
theorem oddDistanceStatement (hb : SnarkBasicStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) : OddDistanceStatement.{u, v} :=
  oddDistance_core hb hr hPa hK hKD hCr

/-- **Theorem 3.5** (`thm:adjacent`). -/
theorem adjacentStatement (hC : CutsStatement.{u, v}) (hSt : StrongStatement.{u, v})
    (hW : WeightStatement.{u, v}) (hb : SnarkBasicStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) : AdjacentStatement.{u, v} :=
  adjacent_of hb (criterion_core hC hSt hW hK hKD hCr) (oddDistance_core hb hr hPa hK hKD hCr)

/-! ### Section 7 -/

/-- **Lemma 7.1** (`main:twofactor`). -/
theorem twoFactorStatement (hb : SnarkBasicStatement.{u, v}) (hRd : ReadingStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hK : KempeStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) :
    TwoFactorStatement.{u, v} := by
  intro V E _ _ _ _ G hG e
  refine ⟨factor_of_critical hb hPa hK hCr hG, ?_⟩
  rintro ⟨F, hF, Cu, Cv, -, ho, hu, hv⟩
  exact critical_of_factor hRd hr hG hF ho hu hv

/-- **Nedela and Škoviera, Proposition 4.2**, for snarks (Section 1). -/
theorem suppressStatement (hb : SnarkBasicStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) :
    SuppressStatement.{u, v} := by
  intro V E _ _ _ _ G hG e
  have hs := hG.simple
  constructor
  · obtain ⟨p, q, r, s, eP, eQ, eR, eS, hN, -⟩ :=
      ((hb V E G).2 hG).2.2.2.1 e (G.endAt e 0) (G.endAt e 1) (.inl ⟨rfl, rfl⟩)
    have hF := Nbhd.facts hCr hG hN
    refine ⟨![![⟨p, hF.hp⟩, ⟨q, hF.hq⟩], ![⟨r, hF.hr⟩, ⟨s, hF.hs⟩]], fun k ↦ ?_⟩
    fin_cases k
    · exact ⟨eP, eQ, hN.nePQ, hN.neP, hN.neQ, hN.up, hN.uq⟩
    · exact ⟨eR, eS, hN.neRS, hN.neR, hN.neS, hN.vr, hN.vs⟩
  · intro nb hnb
    obtain ⟨eP, eQ, nPQ, nP, nQ, jP, jQ⟩ := hnb 0
    obtain ⟨eR, eS, nRS, nR, nS, jR, jS⟩ := hnb 1
    have hN : EdgeNbhd G e (G.endAt e 0) (G.endAt e 1) (nb 0 0) (nb 0 1) (nb 1 0) (nb 1 1) eP eQ
        eR eS := ⟨.inl ⟨rfl, rfl⟩, jP, jQ, jR, jS, nP, nQ, nR, nS, nPQ, nRS⟩
    have hF := Nbhd.facts hCr hG hN
    constructor
    · intro hcrit
      obtain ⟨c, hc, hP, hQ, hR, hS⟩ :=
        (((hCr V E G hG e _ _ _ _ _ _ eP eQ eR eS hN).2 hcrit).2 0 1 (by decide)).1
      have hnew : ∀ k j, ∃ f, AtVertex G f (nb k j).1 ∧ c f = 0 ∧ ¬ Inside G (rest G e) f := by
        intro k j
        fin_cases k <;> fin_cases j
        · exact ⟨eP, at_right jP, hP, fun h ↦ hF.hu ((inside_joins jP).1 h).1⟩
        · exact ⟨eQ, at_right jQ, hQ, fun h ↦ hF.hu ((inside_joins jQ).1 h).1⟩
        · exact ⟨eR, at_right jR, hR, fun h ↦ hF.hv ((inside_joins jR).1 h).1⟩
        · exact ⟨eS, at_right jS, hS, fun h ↦ hF.hv ((inside_joins jS).1 h).1⟩
      have hmix : ∀ (f : {f : E // Inside G (rest G e) f}) (i k j : Fin 2),
          G.endAt f.1 i = (nb k j).1 → c f.1 ≠ 0 := by
        intro f i k j h h0
        obtain ⟨g, hg, hg0, hgi⟩ := hnew k j
        exact hc.1 _ (nb k j).2 f.1 g (fun h' ↦ hgi (h' ▸ f.2)) ⟨i, h⟩ hg (h0.trans hg0.symm)
      have hdis : ∀ j j', (nb 0 j).1 ≠ (nb 1 j').1 := by
        intro j j'
        fin_cases j <;> fin_cases j'
        exacts [hF.pr, hF.ps, hF.qr, hF.qs]
      refine ⟨Sum.elim (fun f ↦ c f.1) fun _ ↦ 0, ?_⟩
      rintro (f | k) (g | l) hne i j hij
      · have h : G.endAt f.1 i = G.endAt g.1 j := congrArg Subtype.val hij
        have hm : G.endAt f.1 i ∈ rest G e := by
          have := f.2
          fin_cases i
          exacts [this.1, this.2]
        exact hc.1 _ hm f.1 g.1 (fun h' ↦ hne (congrArg Sum.inl (Subtype.ext h'))) ⟨i, rfl⟩
          ⟨j, h.symm⟩
      · exact hmix f i l j (congrArg Subtype.val hij)
      · exact (hmix g j k i (congrArg Subtype.val hij).symm).symm
      · exfalso
        have h : (nb k i).1 = (nb l j).1 := congrArg Subtype.val hij
        have hkl : k ≠ l := fun h' ↦ hne (by rw [h'])
        have h2 : (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) := by omega
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hdis i j h, hdis j i h.symm]
    · rintro ⟨g, hg⟩
      refine ⟨hs.loopless e, fun f ↦ g (.inl f), fun f f' hne i j hij ↦ ?_⟩
      exact hg (.inl f) (.inl f') (fun h ↦ hne (Sum.inl_injective h)) i j hij

section Classes

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- Every edge at the vertex missed by a rim is critical. -/
theorem nonStrong_of_rim (hRd : ReadingStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hG : IsSnark G) {w : V} {C : Finset E}
    (hC : IsRim G w C) : IsNonStrong G := by
  obtain ⟨a, -, -, h, -⟩ := exists_star hG.simple (hG.cubic w)
  obtain ⟨x, hx⟩ := joins_of_at h
  have hxw := (joins_ne hG.simple hx).symm
  refine ⟨a, (critical_iff hr hG hx).2 (factor_colouring hRd hG (Φ := C) (fun y hy ↦ ?_)
    fun K hK ↦ ?_)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact hC.two y hy.1
  · rw [hC.conn, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl
    · right; simp
    · left
      refine ⟨fun y hy ↦ hC.two y (Finset.ne_of_mem_erase hy), fun _ ↦ ⟨x, ?_, by simp⟩⟩
      exact Finset.mem_erase.2 ⟨hxw, Finset.mem_univ x⟩

/-- A 2-factor with two circuits: both are odd, and an edge between them is critical. -/
theorem nonStrong_of_two (hb : SnarkBasicStatement.{u, v}) (hRd : ReadingStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hG : IsSnark G) (h : HasTwoCircuitFactor G) :
    IsNonStrong G := by
  obtain ⟨F, hF, h2⟩ := h
  obtain ⟨A, B, hAB, hco⟩ := Finset.card_eq_two.1 h2
  have hA : A ∈ comps G F := by rw [hco]; simp
  have hB : B ∈ comps G F := by rw [hco]; simp
  have hdis : Disjoint A B := Finset.disjoint_left.2 fun x h1 h2 ↦
    hAB ((comp_of_mem hA h1).trans (comp_of_mem hB h2).symm)
  have hun : ∀ x, x ∈ A ∨ x ∈ B := fun x ↦ by
    have h := comp_mem (G := G) F x
    rw [hco, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> rw [← h]
    exacts [.inl (self_mem_comp F x), .inr (self_mem_comp F x)]
  have hcard : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdis, ← Finset.card_univ]
    congr 1
    ext x; simp [hun x]
  have hev := ((hb V E G).2 hG).1
  have hodd : Odd A.card ∨ Odd B.card := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨c, hc⟩ := factor_colouring hRd hG (Φ := F) (T := ∅) (fun w _ ↦ hF w) fun K hK ↦ by
      refine .inl ⟨fun w _ ↦ hF w, fun h ↦ ?_⟩
      rw [hco, Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl
      exacts [absurd h hcon.1, absurd h hcon.2]
    exact hG.uncolourable ⟨c, fun f g hne i j hij ↦
      hc.1 (G.endAt f i) (by simp) f g hne ⟨i, rfl⟩ ⟨j, hij.symm⟩⟩
  have hodd' : Odd A.card ∧ Odd B.card := by
    rw [Nat.even_iff] at hev
    rw [Nat.odd_iff, Nat.odd_iff] at hodd ⊢
    omega
  have ho : oddComponents G F = {A, B} := by
    unfold oddComponents
    rw [hco]
    refine Finset.filter_true_of_mem fun K hK ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl
    exacts [hodd'.1, hodd'.2]
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hodd'.1.pos
  obtain ⟨b, hb'⟩ := Finset.card_pos.1 hodd'.2.pos
  by_contra hcon
  have hno : ∀ e, ¬ IsCriticalEdge G e := fun e he ↦ hcon ⟨e, he⟩
  have h3 := hG.connected (fun x ↦ decide (x ∈ A)) (fun e ↦ by
    rw [decide_eq_decide]
    constructor <;> intro h
    · by_contra h'
      exact hno e (critical_of_factor hRd hr hG hF ho h ((hun _).resolve_left h'))
    · by_contra h'
      exact hno e (critical_of_factor hRd hr hG hF (ho.trans (Finset.pair_comm A B))
        ((hun _).resolve_left h') h)) a b
  rw [decide_eq_decide] at h3
  exact Finset.disjoint_left.1 hdis (h3.1 ha) hb'

end Classes

/-- **Proof of Corollary 1.3**: a snark in one of the classes has a critical edge. -/
theorem classesStatement (hb : SnarkBasicStatement.{u, v}) (hRd : ReadingStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) : ClassesStatement.{u, v} := by
  intro V E _ _ _ _ G hG h
  obtain ⟨-, ⟨w⟩, -, -, -, -, hrim, -⟩ := (hb V E G).2 hG
  have hnear : ∀ w, HasCircuitOn G (Finset.univ.erase w) → IsNonStrong G := fun w hw ↦ by
    obtain ⟨C, hC⟩ := (hrim w).1 hw
    exact nonStrong_of_rim hRd hr hG hC
  rcases h with h | h | h | ⟨w, h⟩ | h
  · obtain ⟨a, -, -, -⟩ := exists_star hG.simple (hG.cubic w)
    exact ⟨a, h a⟩
  · obtain ⟨a, -, -, -⟩ := exists_star hG.simple (hG.cubic w)
    exact ⟨a, h _ _ (hG.simple.loopless a)⟩
  · exact hnear w (h.2 w)
  · exact hnear w h
  · exact nonStrong_of_two hb hRd hr hG h

end Adj
end FrankNonStrong
end GraphPuzzles
