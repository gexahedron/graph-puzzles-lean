module

public import GraphPuzzles.FrankNonStrong.PreStar
public import GraphPuzzles.Circuits.OrdinaryCircuit

@[expose] public section

/-!
# Elementary facts on snarks

`snarkBasic`: `SnarkBasicStatement`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-! ### Circuits in a vertex set -/

theorem hasCycle_iff (X : Finset V) : HasCycle G X ↔ G.HasCircuitIn X := by
  constructor
  · rintro ⟨C, hne, -, hev, hin⟩
    obtain ⟨D, hD⟩ := exists_circuit_of_even hev hne
    refine ⟨D, fun e he ↦ mem_edgesIn.2 fun k ↦ ?_⟩
    have := hin e (hD he)
    fin_cases k
    · exact this.1
    · exact this.2
  · rintro ⟨C, hC⟩
    exact ⟨C.edges, C.nonempty, Finset.subset_univ _, C.even, fun e he ↦
      ⟨mem_edgesIn.1 (hC he) 0, mem_edgesIn.1 (hC he) 1⟩⟩

theorem dangling_card (X : Finset V) : (G.dangling X).card = cutCard G X := by
  unfold cutCard dangling
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Crosses]
  tauto

theorem circuit_card (C : G.OrdinaryCircuit) : C.edges.card = (G.edgeSupport C.edges).card := by
  have h1 := G.sum_degreeIn C.edges
  have h2 : ∑ v, G.degreeIn C.edges v = ∑ v ∈ G.edgeSupport C.edges, 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (G.edgeSupport C.edges)) fun v _ hv ↦ ?_]
    · exact Finset.sum_congr rfl fun v hv ↦ C.twoRegular v hv
    · rw [← degreeIn_pos_iff_mem_edgeSupport] at hv
      omega
  rw [h2, Finset.sum_const, smul_eq_mul] at h1
  omega

theorem girth_le {g : ℕ} (hg : GirthAtLeast G g) {S : Finset V} (hS : HasCycle G S) :
    g ≤ S.card := by
  obtain ⟨C, hC⟩ := (hasCycle_iff S).1 hS
  refine (hg C).trans ?_
  rw [circuit_card]
  refine Finset.card_le_card fun v hv ↦ ?_
  obtain ⟨e, he, i, rfl⟩ := (G.mem_edgeSupport_iff).1 hv
  exact mem_edgesIn.1 (hC he) i

/-! ### Colourings by the nonzero colours -/

/-- The nonzero colours. -/
def colOf (k : Fin 3) : Color := if k = 0 then (0, 1) else if k = 1 then (1, 0) else (1, 1)

theorem colOf_ne : ∀ k, colOf k ≠ 0 := by decide

theorem colOf_inj : ∀ j k, colOf j = colOf k → j = k := by decide

theorem colOf_surj : ∀ x : Color, x ≠ 0 → ∃ k, colOf k = x := by decide

theorem properOff_iff (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ g : E → Color, G.ProperOff ∅ g) ↔ IsColourable G := by
  constructor
  · rintro ⟨g, h0, h1⟩
    choose c hc using fun e ↦ colOf_surj (g e) (h0 e fun i ↦ Finset.notMem_empty _)
    refine ⟨c, fun e f hne i j hij hcc ↦ hne ?_⟩
    have := h1 (G.endAt e i) (Finset.notMem_empty _) ⟨(e, i), rfl⟩ ⟨(f, j), hij.symm⟩
      (fun _ ↦ Finset.notMem_empty _) (fun _ ↦ Finset.notMem_empty _)
      (by change g e = g f; rw [← hc, ← hc, hcc])
    exact congrArg (fun x : G.halfEdgesAt (G.endAt e i) ↦ x.1.1) this
  · rintro ⟨c, hc⟩
    refine ⟨fun e ↦ colOf (c e), fun e _ ↦ colOf_ne _, ?_⟩
    rintro v - ⟨⟨e, i⟩, hi⟩ ⟨⟨f, j⟩, hj⟩ - - h
    have h' := colOf_inj _ _ h
    have hef : e = f := by
      by_contra hne
      exact hc e f hne i j (hi.trans hj.symm) h'
    subst hef
    have hij : i = j := by
      by_contra hne
      change G.endAt e i = v at hi
      change G.endAt e j = v at hj
      have key : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
      rcases key i j hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl e (hi.trans hj.symm)
      · exact hl e (hj.trans hi.symm)
    subst hij
    rfl

theorem isSnark_iff : IsSnark G ↔ G.IsProperSnark := by
  constructor
  · intro h
    refine ⟨h.connected, fun e c hc ↦ const_of_threeConnected (threeConnected h) e c hc _ _,
      h.simple, h.cubic, h.girth, fun X h1 h2 ↦ ?_, ?_⟩
    · rw [dangling_card]
      rw [← Finset.compl_eq_univ_sdiff] at h2
      exact h.cyclic X ⟨(hasCycle_iff _).2 h1, (hasCycle_iff _).2 h2⟩
    · rw [properOff_iff h.simple.loopless]
      exact h.uncolourable
  · intro h
    refine ⟨h.connected, h.simple, h.cubic, h.girth, fun X hX ↦ ?_, ?_⟩
    · rw [← dangling_card]
      refine h.cyclic X ((hasCycle_iff _).1 hX.1) ?_
      rw [← Finset.compl_eq_univ_sdiff]
      exact (hasCycle_iff _).1 hX.2
    · rw [← properOff_iff h.simple.loopless]
      exact h.notColourable

/-! ### Order and neighbours -/

theorem even_order (h3 : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have h := Forest.cutCountStatement V E G h3 Finset.univ
  have h0 : cutCard G Finset.univ = 0 := by simp [cutCard, Crosses]
  rw [h0, Finset.card_univ] at h
  rw [Nat.even_iff]
  omega

theorem exists_edgeNbhd (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    {e : E} {u v : V} (h : G.Joins e u v) : ∃ (p q r s : V) (eP eQ eR eS : E),
      EdgeNbhd G e u v p q r s eP eQ eR eS ∧
      (∀ f, AtVertex G f u ↔ f = e ∨ f = eP ∨ f = eQ) ∧
      ∀ f, AtVertex G f v ↔ f = e ∨ f = eR ∨ f = eS := by
  obtain ⟨eP, eQ, h1, h2, h3', h4⟩ := exists_other_edges h3 hl (atVertex_of_joins h)
  obtain ⟨eR, eS, h5, h6, h7, h8⟩ := exists_other_edges h3 hl (atVertex_of_joins (joins_symm h))
  obtain ⟨p, hp⟩ := exists_joins ((h4 eP).2 (by simp))
  obtain ⟨q, hq⟩ := exists_joins ((h4 eQ).2 (by simp))
  obtain ⟨r, hr⟩ := exists_joins ((h8 eR).2 (by simp))
  obtain ⟨s, hs⟩ := exists_joins ((h8 eS).2 (by simp))
  exact ⟨p, q, r, s, eP, eQ, eR, eS, ⟨h, hp, hq, hr, hs, h1, h2, h5, h6, h3', h7⟩, h4, h8⟩

/-! ### Rims -/

theorem fadj_of_joins {F : Finset E} {e : E} {a b : V} (he : e ∈ F) (h : G.Joins e a b) :
    FAdj G F a b := ⟨e, he, h⟩

/-- An edge chain gives a walk. -/
theorem fconn_of_chain {F : Finset E} {e f : E}
    (h : Relation.ReflTransGen (fun x y : E ↦ x ∈ F ∧ y ∈ F ∧ G.EdgeAdjacent x y) e f)
    (he : e ∈ F) {a b : V} (ha : AtVertex G e a) (hb : AtVertex G f b) : FConn G F a b := by
  have one : ∀ {e : E} {a b : V}, e ∈ F → AtVertex G e a → AtVertex G e b → FConn G F a b := by
    intro e a b he ha hb
    by_cases hab : a = b
    · subst hab
      exact .refl
    · exact .single (fadj_of_joins he (joins_of_atVertex ha hb hab))
  induction h generalizing b with
  | refl => exact one he ha hb
  | tail _ h ih =>
    obtain ⟨-, hf, i, j, hij⟩ := h
    exact (ih ⟨i, rfl⟩).trans (one hf ⟨j, hij.symm⟩ hb)

/-- A walk gives an edge chain. -/
theorem chain_of_fconn {F : Finset E} {a b : V} (h : FConn G F a b) {e f : E} (he : e ∈ F)
    (hf : f ∈ F) (ha : AtVertex G e a) (hb : AtVertex G f b) :
    Relation.ReflTransGen (fun x y : E ↦ x ∈ F ∧ y ∈ F ∧ G.EdgeAdjacent x y) e f := by
  induction h generalizing f with
  | refl =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact .single ⟨he, hf, i, j, hi.trans hj.symm⟩
  | tail _ h ih =>
    obtain ⟨g, hg, hj⟩ := h
    have h1 := ih hg (atVertex_of_joins hj)
    obtain ⟨i, hi⟩ := atVertex_of_joins (joins_symm hj)
    obtain ⟨j, hj⟩ := hb
    exact h1.tail ⟨hg, hf, i, j, hi.trans hj.symm⟩

theorem comp_of_zero {F : Finset E} {w : V} (h : G.degreeIn F w = 0) : comp G F w = {w} := by
  ext x
  rw [Iso.mem_comp, Finset.mem_singleton]
  constructor
  · intro hx
    rcases Relation.ReflTransGen.cases_head hx with rfl | ⟨y, ⟨e, he, hj⟩, -⟩
    · rfl
    · have : 0 < G.degreeIn F w := (Iso.degreeIn_pos G).2 ⟨e, he, atVertex_of_joins hj⟩
      omega
  · rintro rfl
    exact .refl

theorem rim_of_circuit {w : V} (C : G.OrdinaryCircuit)
    (hC : G.edgeSupport C.edges = Finset.univ.erase w) : IsRim G w C.edges := by
  have hz : G.degreeIn C.edges w = 0 := by
    by_contra h
    have := (degreeIn_pos_iff_mem_edgeSupport G C.edges w).1 (Nat.pos_of_ne_zero h)
    rw [hC] at this
    exact Finset.notMem_erase _ _ this
  have hsup : ∀ v, v ≠ w → v ∈ G.edgeSupport C.edges := fun v hv ↦ by simp [hC, hv]
  obtain ⟨root, hroot, hch⟩ := C.connected
  obtain ⟨x, hx⟩ : ∃ x, x = G.endAt root 0 := ⟨_, rfl⟩
  have hxr : AtVertex G root x := ⟨0, hx.symm⟩
  have hconn : ∀ v, v ≠ w → FConn G C.edges x v := by
    intro v hv
    obtain ⟨e, he, i, hi⟩ := (G.mem_edgeSupport_iff).1 (hsup v hv)
    exact fconn_of_chain (hch e he) hroot hxr ⟨i, hi⟩
  have hcomp : ∀ v, v ≠ w → comp G C.edges v = Finset.univ.erase w := by
    intro v hv
    ext y
    rw [Iso.mem_comp]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro h rfl
      have h2 := Iso.mem_comp.2 (Iso.FConn.symm h)
      rw [comp_of_zero hz, Finset.mem_singleton] at h2
      exact hv h2
    · intro hy
      exact (Iso.FConn.symm (hconn v hv)).trans (hconn y hy)
  have hxw : x ≠ w := by
    rintro rfl
    have := (Iso.degreeIn_pos G).2 ⟨root, hroot, hxr⟩
    omega
  refine ⟨hz, fun v hv ↦ C.twoRegular v (hsup v hv), ?_⟩
  ext K
  simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨v, rfl⟩
    by_cases hv : v = w
    · subst hv
      exact .inl (comp_of_zero hz)
    · exact .inr (hcomp v hv)
  · rintro (rfl | rfl)
    · exact ⟨w, comp_of_zero hz⟩
    · exact ⟨x, hcomp x hxw⟩

theorem circuit_of_rim {w : V} {C : Finset E} (h : IsRim G w C) (hne : ∃ x, x ≠ w) :
    HasCircuitOn G (Finset.univ.erase w) := by
  have hsup : G.edgeSupport C = Finset.univ.erase w := by
    ext v
    rw [← degreeIn_pos_iff_mem_edgeSupport]
    by_cases hv : v = w
    · simp [hv, h.zero]
    · simp [hv, h.two v hv]
  have hconn : ∀ a b, a ≠ w → b ≠ w → FConn G C a b := by
    intro a b ha hb
    have h1 : comp G C a ∈ comps G C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [h.conn, Finset.mem_insert, Finset.mem_singleton] at h1
    have h2 : a ∈ comp G C a := Iso.mem_comp.2 .refl
    rcases h1 with h1 | h1
    · rw [h1, Finset.mem_singleton] at h2
      exact absurd h2 ha
    · refine Iso.mem_comp.1 ?_
      rw [h1]
      simp [hb]
  have hend : ∀ e ∈ C, ∀ v, AtVertex G e v → v ≠ w := by
    rintro e he v hv rfl
    have := (Iso.degreeIn_pos G).2 ⟨e, he, hv⟩
    have := h.zero
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, he, i, hi⟩ := (G.mem_edgeSupport_iff).1 (by simp [hsup, hx] : x ∈ G.edgeSupport C)
  refine ⟨⟨C, ⟨e, he⟩, ⟨e, he, fun f hf ↦ ?_⟩, fun v hv ↦ h.two v ?_⟩, hsup⟩
  · exact chain_of_fconn (hconn x (G.endAt f 0) hx (hend f hf _ ⟨0, rfl⟩)) he hf ⟨i, hi⟩ ⟨0, rfl⟩
  · rw [hsup] at hv
    exact Finset.ne_of_mem_erase hv

theorem centralPair_of_rim (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    {w : V} {C : Finset E} (h : IsRim G w C) : IsCentralPair G w C (Finset.univ.erase w) := by
  refine ⟨h.zero, h.two, ?_, Finset.notMem_erase _ _, fun e a he ↦ ?_⟩
  · unfold oddComponents
    rw [h.conn, Finset.filter_eq_self]
    intro K hK
    rw [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl
    · simp
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have h1 := even_order h3
      have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨w⟩
      exact Nat.Even.sub_odd h2 h1 odd_one
  · simp [(joins_ne hl he).symm]

theorem snarkBasic : SnarkBasicStatement.{u, v} := by
  intro V E _ _ _ _ G
  refine ⟨isSnark_iff, fun hG ↦ ?_⟩
  have hE : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hG.uncolourable ⟨fun e ↦ h.elim e, fun e ↦ h.elim e⟩
  obtain ⟨e₀⟩ := hE
  refine ⟨even_order hG.cubic, ⟨G.endAt e₀ 0⟩, (isSnark_iff.1 hG).bridgeless,
    fun e u v h ↦ exists_edgeNbhd hG.cubic hG.simple.loopless h,
    fun g hg S hS ↦ girth_le hg hS,
    fun S hS hno ↦ Forest.forestStatement V E G hG.cubic S hS hno, fun w ↦ ⟨?_, ?_⟩,
    fun w C h ↦ centralPair_of_rim hG.cubic hG.simple.loopless h⟩
  · rintro ⟨C, hC⟩
    exact ⟨C.edges, rim_of_circuit C hC⟩
  · rintro ⟨C, hC⟩
    refine circuit_of_rim hC ?_
    by_cases h : G.endAt e₀ 0 = w
    · exact ⟨G.endAt e₀ 1, fun h' ↦ hG.simple.loopless e₀ (h.trans h'.symm)⟩
    · exact ⟨_, h⟩

end Pre
end FrankNonStrong
end GraphPuzzles
