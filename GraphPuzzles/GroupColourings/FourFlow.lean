module

public import CDCLean.JaegerKilpatrick

@[expose] public section

/-!
# Nowhere-zero `ℤ₂²`-flows of graphs without cuts of size one or three

A finite loopless multigraph (`CDCLean.FiniteGraph`) in which no edge cut has exactly one or
exactly three edges has a nowhere-zero `ℤ₂ × ℤ₂`-flow (`kleinFlow_of_noOddSmallCut`).  This is
Jaeger's argument: a two-edge cut is contracted recursively, every component is treated
separately, and a four-edge-connected graph has two edge-disjoint spanning trees by the
Nash-Williams–Tutte theorem; the complements of the two trees extend to two even edge sets that
cover every edge.

The file adapts the proof of the Jaeger–Kilpatrick eight-flow theorem in
`CDCLean.JaegerKilpatrick` (group `ℤ₂³`, three-edge-connected base case) to the group `ℤ₂²` and
the four-edge-connected base case.  The contraction, component and tree-packing lemmas of
`CDCLean` are used unchanged.
-/

namespace GraphPuzzles.GroupColourings

open CDCLean CDCLean.FiniteGraph
open scoped BigOperators

/-- The Klein four-group `ℤ₂ × ℤ₂`. -/
abbrev Klein := Fin 2 → ZMod 2

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (H : FiniteGraph V E)

/-- No edge cut has exactly one or exactly three edges. -/
def NoOddSmallCut : Prop := ∀ S : Finset V, (H.cut S).card ≠ 1 ∧ (H.cut S).card ≠ 3

/-- Every nonempty proper vertex set is left by at least four edges. -/
def IsFourEdgeConnected : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 4 ≤ (H.cut S).card


/-- The `Klein`-valued function encoded by two edge sets. -/
noncomputable def kleinOfEvenCover (F : Fin 2 → Finset E) : E → Klein :=
  fun e i => if e ∈ F i then 1 else 0

/-- Two even edge sets covering every edge give a nowhere-zero `Klein`-flow. -/
theorem nowhereZeroKleinFlow_of_evenCover
    (F : Fin 2 → Finset E)
    (hEven : ∀ i, H.IsEvenEdgeSet (F i))
    (hCover : ∀ e : E, ∃ i : Fin 2, e ∈ F i) :
    Nonempty (H.NowhereZeroFlow Klein) := by
  classical
  refine ⟨⟨kleinOfEvenCover F, ?_, ?_⟩⟩
  · intro v
    funext i
    have hi := hEven i v
    simp only [edgeIncidence] at hi
    rw [Finset.sum_add_distrib] at hi
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply]
    have hsum (j : Fin 2) :
        (∑ e : E,
          (if H.endAt e j = v then kleinOfEvenCover F e else 0) i) =
          ∑ e ∈ F i, if H.endAt e j = v then (1 : ZMod 2) else 0 := by
      calc
        _ = ∑ e : E,
            if e ∈ F i then (if H.endAt e j = v then (1 : ZMod 2) else 0) else 0 := by
              apply Finset.sum_congr rfl
              intro e _
              by_cases he : e ∈ F i <;> by_cases hev : H.endAt e j = v <;>
                simp [kleinOfEvenCover, he, hev]
        _ = _ := by
          simp
    rw [hsum 0, hsum 1]
    simpa [sub_eq_add_neg] using hi
  · intro e he
    obtain ⟨i, hei⟩ := hCover e
    have := congrFun he i
    simp [kleinOfEvenCover, hei] at this


/-- A fixed nonzero element of `Klein`, used only when both edges of a two-cut become
parallel loops after contraction. -/
def kleinUnit : Klein := Pi.single 0 1

theorem kleinUnit_ne_zero : kleinUnit ≠ (0 : Klein) := by
  intro h
  have h0 := congrFun h 0
  simp [kleinUnit] at h0

theorem klein_neg_eq_self (x : Klein) : -x = x := by
  funext i
  exact ZMod.neg_eq_self_mod_two _

theorem klein_add_self_eq_zero (x : Klein) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

/-- In characteristic two the signed boundary sum over a vertex set is just the sum of
the values on its cut edges. -/
theorem sum_cut_term_klein_eq_sum_cut (φ : E → Klein) (S : Finset V) :
    (∑ e : E,
      ((if H.endAt e 0 ∈ S then φ e else 0) -
        (if H.endAt e 1 ∈ S then φ e else 0))) =
      ∑ e ∈ H.cut S, φ e := by
  classical
  calc
    (∑ e : E,
      ((if H.endAt e 0 ∈ S then φ e else 0) -
        (if H.endAt e 1 ∈ S then φ e else 0))) =
        ∑ e : E, if e ∈ H.cut S then φ e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h0 : H.endAt e 0 ∈ S <;> by_cases h1 : H.endAt e 1 ∈ S
      · have hnot : e ∉ H.cut S := by simp [cut, Crosses, h0, h1]
        simp [h0, h1, hnot]
      · have hmem : e ∈ H.cut S := by simp [cut, Crosses, h0, h1]
        simp [h0, h1, hmem]
      · have hmem : e ∈ H.cut S := by simp [cut, Crosses, h0, h1]
        simp [h0, h1, hmem, klein_neg_eq_self]
      · have hnot : e ∉ H.cut S := by simp [cut, Crosses, h0, h1]
        simp [h0, h1, hnot]
    _ = ∑ e ∈ H.cut S, φ e := by
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp

omit [DecidableEq E] in
theorem sum_lift_off_contract_endpoints_klein {e : E}
    (ψ : (H.contractEdge e).NowhereZeroFlow Klein) (a : Klein)
    {v : V} (hv0 : v ≠ H.endAt e 0) (hv1 : v ≠ H.endAt e 1)
    (j : Fin 2) :
    (∑ f : E, if H.endAt f j = v then
        (if hf : H.SurvivesContraction e f then ψ.val ⟨f, hf⟩ else a) else 0) =
      ∑ f : {f : E // H.SurvivesContraction e f},
        if (H.contractEdge e).endAt f j = Quotient.mk _ v then ψ.val f else 0 := by
  classical
  let g : E → Klein := fun f =>
    if hf : H.SurvivesContraction e f then
      if H.endAt f j = v then ψ.val ⟨f, hf⟩ else 0
    else 0
  calc
    (∑ f : E, if H.endAt f j = v then
        (if hf : H.SurvivesContraction e f then ψ.val ⟨f, hf⟩ else a) else 0) =
        ∑ f : E, g f := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : H.SurvivesContraction e f
      · simp [g, hf]
      · have hfv : H.endAt f j ≠ v :=
          H.endAt_ne_of_not_survives_of_ne_contract_endpoints hf hv0 hv1 j
        simp [g, hf, hfv]
    _ = ∑ f : {f : E // H.SurvivesContraction e f}, g f.1 := by
      calc
        (∑ f : E, g f) =
            ∑ f ∈ (Finset.univ.filter fun f => H.SurvivesContraction e f), g f := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro f _
          by_cases hf : H.SurvivesContraction e f <;> simp [g, hf]
        _ = ∑ f : {f : E // H.SurvivesContraction e f}, g f.1 := by
          symm
          simpa using (Finset.sum_subtype_eq_sum_filter
            (s := (Finset.univ : Finset E))
            (p := fun f => H.SurvivesContraction e f) g)
    _ = ∑ f : {f : E // H.SurvivesContraction e f},
        if (H.contractEdge e).endAt f j = Quotient.mk _ v then ψ.val f else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      have hq : (H.contractEdge e).endAt f j = Quotient.mk _ v ↔
          H.endAt f.1 j = v := by
        change Quotient.mk (H.contractEdgeSetoid e) (H.endAt f.1 j) =
            Quotient.mk (H.contractEdgeSetoid e) v ↔ _
        exact H.quotient_mk_contractEdge_eq_iff_of_ne_endpoints hv0 hv1
      simp [g, f.2, hq]

/-- A `Klein`-flow on the contraction of one edge of a two-edge cut lifts across that
cut.  The contracted edge receives the value of the other cut edge; if the two cut
edges are parallel and both disappear, they receive the fixed value `kleinUnit`. -/
theorem nowhereZeroKleinFlow_of_contractEdge_of_twoCut
    (S : Finset V) {e₁ e₂ : E}
    (hcut : H.cut S = {e₁, e₂})
    (he₁ : e₁ ∈ H.cut S) (he₁₂ : e₁ ≠ e₂)
    (hψ : Nonempty ((H.contractEdge e₁).NowhereZeroFlow Klein)) :
    Nonempty (H.NowhereZeroFlow Klein) := by
  classical
  obtain ⟨ψ⟩ := hψ
  let a : Klein :=
    if he₂s : H.SurvivesContraction e₁ e₂ then ψ.val ⟨e₂, he₂s⟩ else kleinUnit
  have ha : a ≠ 0 := by
    dsimp [a]
    split
    · exact ψ.nowhereZero _
    · exact kleinUnit_ne_zero
  let φ : E → Klein := fun e =>
    if he : H.SurvivesContraction e₁ e then ψ.val ⟨e, he⟩ else a
  have hφe₁ : φ e₁ = a := by
    simp [φ, H.not_survives_contracted_edge]
  have hφe₂ : φ e₂ = a := by
    by_cases he₂s : H.SurvivesContraction e₁ e₂
    · simp [φ, a, he₂s]
    · simp [φ, a, he₂s]
  let d : V → Klein := fun v =>
    (∑ e : E, if H.endAt e 0 = v then φ e else 0) -
      ∑ e : E, if H.endAt e 1 = v then φ e else 0
  have hoff (v : V) (hv0 : v ≠ H.endAt e₁ 0) (hv1 : v ≠ H.endAt e₁ 1) :
      d v = 0 := by
    dsimp [d]
    rw [sum_lift_off_contract_endpoints_klein H ψ a hv0 hv1 0,
      sum_lift_off_contract_endpoints_klein H ψ a hv0 hv1 1]
    exact ψ.conservation (Quotient.mk (H.contractEdgeSetoid e₁) v)
  have hsumS : ∑ v ∈ S, d v = 0 := by
    have h := H.sum_conservation_eq_cut φ S
    change (∑ v ∈ S, d v) =
      (∑ e : E,
        ((if H.endAt e 0 ∈ S then φ e else 0) -
          (if H.endAt e 1 ∈ S then φ e else 0))) at h
    rw [sum_cut_term_klein_eq_sum_cut H φ S, hcut] at h
    simpa [he₁₂, hφe₁, hφe₂, klein_add_self_eq_zero] using h
  have hsumUniv : ∑ v : V, d v = 0 := by
    have h := H.sum_conservation_eq_cut φ (Finset.univ : Finset V)
    change (∑ v ∈ (Finset.univ : Finset V), d v) =
      (∑ e : E,
        ((if H.endAt e 0 ∈ (Finset.univ : Finset V) then φ e else 0) -
          (if H.endAt e 1 ∈ (Finset.univ : Finset V) then φ e else 0))) at h
    simpa using h
  have hcross₁ : H.Crosses S e₁ := (Finset.mem_filter.mp he₁).2
  have hendsZero : d (H.endAt e₁ 0) = 0 ∧ d (H.endAt e₁ 1) = 0 := by
    by_cases h0 : H.endAt e₁ 0 ∈ S
    · have h1 : H.endAt e₁ 1 ∉ S := by
        intro h1
        exact hcross₁ (propext ⟨fun _ => h1, fun _ => h0⟩)
      have hd0 : d (H.endAt e₁ 0) = 0 := by
        have hsingle : ∑ v ∈ S, d v = d (H.endAt e₁ 0) := by
          apply Finset.sum_eq_single (H.endAt e₁ 0)
          · intro v hv hvne
            exact hoff v hvne (fun h => h1 (h ▸ hv))
          · intro hnot
            exact (hnot h0).elim
        rw [← hsingle]
        exact hsumS
      have hd1 : d (H.endAt e₁ 1) = 0 := by
        have hsingle : ∑ v : V, d v = d (H.endAt e₁ 1) := by
          apply Fintype.sum_eq_single
          intro v hvne
          by_cases hv0 : v = H.endAt e₁ 0
          · simpa [hv0] using hd0
          · exact hoff v hv0 hvne
        rw [← hsingle]
        exact hsumUniv
      exact ⟨hd0, hd1⟩
    · have h1 : H.endAt e₁ 1 ∈ S := by
        by_contra h1
        exact hcross₁ (propext ⟨fun h => (h0 h).elim, fun h => (h1 h).elim⟩)
      have hd1 : d (H.endAt e₁ 1) = 0 := by
        have hsingle : ∑ v ∈ S, d v = d (H.endAt e₁ 1) := by
          apply Finset.sum_eq_single (H.endAt e₁ 1)
          · intro v hv hvne
            exact hoff v (fun h => h0 (h ▸ hv)) hvne
          · intro hnot
            exact (hnot h1).elim
        rw [← hsingle]
        exact hsumS
      have hd0 : d (H.endAt e₁ 0) = 0 := by
        have hsingle : ∑ v : V, d v = d (H.endAt e₁ 0) := by
          apply Fintype.sum_eq_single
          intro v hvne
          by_cases hv1 : v = H.endAt e₁ 1
          · simpa [hv1] using hd1
          · exact hoff v hvne hv1
        rw [← hsingle]
        exact hsumUniv
      exact ⟨hd0, hd1⟩
  refine ⟨⟨φ, ?_, ?_⟩⟩
  · intro v
    change d v = 0
    by_cases hv0 : v = H.endAt e₁ 0
    · simpa [hv0] using hendsZero.1
    · by_cases hv1 : v = H.endAt e₁ 1
      · simpa [hv1] using hendsZero.2
      · exact hoff v hv0 hv1
  · intro e
    dsimp [φ]
    split
    · exact ψ.nowhereZero _
    · exact ha


omit [DecidableEq V] in
/-- Four-edge-connectivity gives the Nash-Williams–Tutte condition for two spanning trees. -/
theorem satisfiesTreePackingCondition_two_of_fourEdgeConnected [Nonempty V]
    (h4 : IsFourEdgeConnected H) : H.SatisfiesTreePackingCondition 2 := by
  intro P
  by_cases hsub : Subsingleton (Quotient P)
  · have hcard : Nat.card (Quotient P) ≤ 1 := by
      simpa [Nat.card_eq_fintype_card] using
        (Fintype.card_le_one_iff_subsingleton.mpr hsub)
    omega
  · let : Nontrivial (Quotient P) := not_subsingleton_iff_nontrivial.mp hsub
    have hsum : (∑ _q : Quotient P, 4) ≤
        ∑ q : Quotient P, (H.cut (classFinset P q)).card := by
      apply Finset.sum_le_sum
      intro q _
      exact h4 (classFinset P q) (classFinset_nonempty P q)
        (classFinset_ne_univ P q)
    have hleft : (∑ _q : Quotient P, 4) = 4 * Nat.card (Quotient P) := by
      simp [Nat.card_eq_fintype_card, Nat.mul_comm]
    rw [hleft, H.sum_card_cut_classFinset P] at hsum
    omega

/-- Jaeger's construction in the four-edge-connected case. -/
theorem nowhereZeroKleinFlow_of_fourEdgeConnected [Nonempty V]
    (h4 : IsFourEdgeConnected H) : Nonempty (H.NowhereZeroFlow Klein) := by
  classical
  obtain ⟨T, hT, hdisj⟩ :=
    (H.nashWilliamsTutte 2).mpr (satisfiesTreePackingCondition_two_of_fourEdgeConnected H h4)
  choose F hEven hsup using fun i => H.exists_even_superset_compl_of_spanningTree (T i) (hT i)
  apply nowhereZeroKleinFlow_of_evenCover H F hEven
  intro e
  by_cases h0 : e ∈ T 0
  · have h1 : e ∉ T 1 := Finset.disjoint_left.mp (hdisj 0 1 (by decide)) h0
    exact ⟨1, hsup 1 e h1⟩
  · exact ⟨0, hsup 0 e h0⟩

omit [DecidableEq V] [DecidableEq E] in
/-- Contracting an edge does not change the sizes of the cuts that survive. -/
theorem card_cut_contractEdge (e : E) (A : Finset (Quotient (H.contractEdgeSetoid e))) :
    ((H.contractEdge e).cut A).card = (H.cut (H.contractionPullback e A)).card := by
  classical
  apply Finset.card_bij (fun f _ ↦ f.1)
  · intro f hf
    exact (H.mem_contractEdge_cut_iff A f).1 hf
  · intro f _ g _ h
    exact Subtype.ext h
  · intro g hg
    have hcross : H.Crosses (H.contractionPullback e A) g := (Finset.mem_filter.mp hg).2
    have hsurv : H.SurvivesContraction e g := by
      intro hnot
      exact (H.not_crosses_contractionPullback_of_not_survives A (fun hs => hs hnot)) hcross
    exact ⟨⟨g, hsurv⟩, (H.mem_contractEdge_cut_iff A ⟨g, hsurv⟩).2 hg, rfl⟩

omit [DecidableEq V] [DecidableEq E] in
theorem contractEdge_noOddSmallCut (e : E) (h : NoOddSmallCut H) :
    NoOddSmallCut (H.contractEdge e) := by
  intro A
  rw [card_cut_contractEdge H e A]
  exact h _

omit [DecidableEq E] in
/-- The cuts of a component are cuts of the whole graph. -/
theorem card_cut_componentGraph (q : Quotient (H.componentSetoid Finset.univ))
    (A : Finset (H.ComponentVertex q)) :
    ((H.componentGraph q).cut A).card = (H.cut (A.image Subtype.val)).card := by
  classical
  apply Finset.card_bij (fun f _ ↦ f.1)
  · intro f hf
    exact (H.mem_componentGraph_cut_iff q A f).1 hf
  · intro f _ g _ h
    exact Subtype.ext h
  · intro f hf
    let S : Finset V := A.image Subtype.val
    have hcross : H.Crosses S f := (Finset.mem_filter.mp hf).2
    have h0or1 : H.endAt f 0 ∈ S ∨ H.endAt f 1 ∈ S := by
      unfold Crosses at hcross
      by_cases h0 : H.endAt f 0 ∈ S <;> by_cases h1 : H.endAt f 1 ∈ S <;>
        simp [h0, h1] at hcross ⊢
    have hfq : Quotient.mk (H.componentSetoid Finset.univ) (H.endAt f 0) = q := by
      rcases h0or1 with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨v, _, hv⟩
        simpa [hv] using v.2
      · rcases Finset.mem_image.mp h1 with ⟨v, _, hv⟩
        have hEq : Quotient.mk (H.componentSetoid Finset.univ) (H.endAt f 0) =
            Quotient.mk (H.componentSetoid Finset.univ) (H.endAt f 1) :=
          Quotient.sound (H.endpoints_componentSetoid_rel f)
        exact hEq.trans (by simpa [hv] using v.2)
    exact ⟨⟨f, hfq⟩, (H.mem_componentGraph_cut_iff q A ⟨f, hfq⟩).2 hf, rfl⟩

omit [DecidableEq E] in
theorem componentGraph_noOddSmallCut (q : Quotient (H.componentSetoid Finset.univ))
    (h : NoOddSmallCut H) : NoOddSmallCut (H.componentGraph q) := by
  intro A
  rw [card_cut_componentGraph H q A]
  exact h _

/-- Connected graphs without cuts of size one or three have a nowhere-zero `Klein`-flow.  A
two-edge cut is contracted recursively; when no such cut remains, the graph is
four-edge-connected and the two-tree packing above applies. -/
theorem kleinFlow_connected
    {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    (K : FiniteGraph W F) [Nonempty W]
    (hconn : K.Connects Finset.univ) (hb : NoOddSmallCut K) :
    Nonempty (K.NowhereZeroFlow Klein) := by
  classical
  by_cases h3 : IsFourEdgeConnected K
  · exact nowhereZeroKleinFlow_of_fourEdgeConnected K h3
  · unfold IsFourEdgeConnected at h3
    push Not at h3
    obtain ⟨S, hS, hSne, hlt⟩ := h3
    have hcutne : (K.cut S).Nonempty := K.cut_nonempty_of_connects hconn S hS hSne
    have hcardne : (K.cut S).card ≠ 1 := (hb S).1
    have hcardne3 : (K.cut S).card ≠ 3 := (hb S).2
    have hcard : (K.cut S).card = 2 := by
      have hpos := hcutne.card_pos
      omega
    obtain ⟨e₁, e₂, he₁₂, hcut⟩ := Finset.card_eq_two.mp hcard
    have he₁ : e₁ ∈ K.cut S := by simp [hcut]
    have he₂ : e₂ ∈ K.cut S := by simp [hcut]
    let : Nonempty (Quotient (K.contractEdgeSetoid e₁)) :=
      Nonempty.map (Quotient.mk (K.contractEdgeSetoid e₁)) inferInstance
    have hrec : Nonempty ((K.contractEdge e₁).NowhereZeroFlow Klein) :=
      kleinFlow_connected (K.contractEdge e₁)
        (K.contractEdge_connects_univ e₁ hconn) (contractEdge_noOddSmallCut K e₁ hb)
    exact nowhereZeroKleinFlow_of_contractEdge_of_twoCut K S hcut he₁ he₁₂ hrec
termination_by Fintype.card W
decreasing_by
  exact K.card_contractEdge_lt e₁

/-- The nonempty-vertex case: the components are treated separately. -/
theorem kleinFlow_of_nonempty [Nonempty V] (hb : NoOddSmallCut H) :
    Nonempty (H.NowhereZeroFlow Klein) := by
  classical
  let P := H.componentSetoid Finset.univ
  have hcomp : ∀ q : Quotient P,
      Nonempty ((H.componentGraph q).NowhereZeroFlow Klein) := by
    intro q
    let : Nonempty (H.ComponentVertex q) := by
      induction q using Quotient.inductionOn with
      | _ v => exact ⟨⟨v, rfl⟩⟩
    apply kleinFlow_connected (H.componentGraph q)
    · exact H.componentGraph_connects_univ q
    · exact componentGraph_noOddSmallCut H q hb
  let ψ : ∀ q : Quotient P, (H.componentGraph q).NowhereZeroFlow Klein :=
    fun q => Classical.choice (hcomp q)
  let φ : E → Klein := fun e =>
    let q : Quotient P := Quotient.mk P (H.endAt e 0)
    (ψ q).val ⟨e, rfl⟩
  refine ⟨⟨φ, ?_, ?_⟩⟩
  · intro v
    let q : Quotient P := Quotient.mk P v
    have hsum (j : Fin 2) :
        (∑ e : E, if H.endAt e j = v then φ e else 0) =
          ∑ e : H.ComponentEdge q,
            if (H.componentGraph q).endAt e j = (⟨v, rfl⟩ : H.ComponentVertex q)
              then (ψ q).val e else 0 := by
      let g : E → Klein := fun e =>
        if heq : Quotient.mk P (H.endAt e 0) = q then
          if H.endAt e j = v then (ψ q).val ⟨e, heq⟩ else 0
        else 0
      calc
        (∑ e : E, if H.endAt e j = v then φ e else 0) =
            ∑ e : E, g e := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases hev : H.endAt e j = v
          · have heq : Quotient.mk P (H.endAt e 0) = q := by
              exact H.component_eq_of_endAt_eq j hev
            have hφ : φ e = (ψ q).val ⟨e, heq⟩ := by
              have hφ_of_eq : ∀ (q' : Quotient P)
                  (heq' : Quotient.mk P (H.endAt e 0) = q'),
                  φ e = (ψ q').val ⟨e, heq'⟩ := by
                intro q' heq'
                subst q'
                rfl
              exact hφ_of_eq q heq
            simp [g, heq, hev, hφ]
          · simp [g, hev]
        _ = ∑ e : H.ComponentEdge q, g e.1 := by
          calc
            (∑ e : E, g e) =
                ∑ e ∈ (Finset.univ.filter fun e =>
                  Quotient.mk P (H.endAt e 0) = q), g e := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro e _
              by_cases heq : Quotient.mk P (H.endAt e 0) = q <;>
                simp [g, heq]
            _ = ∑ e : H.ComponentEdge q, g e.1 := by
              symm
              simpa [P] using (Finset.sum_subtype_eq_sum_filter
                (s := (Finset.univ : Finset E))
                (p := fun e => Quotient.mk P (H.endAt e 0) = q) g)
        _ = ∑ e : H.ComponentEdge q,
            if (H.componentGraph q).endAt e j = (⟨v, rfl⟩ : H.ComponentVertex q)
              then (ψ q).val e else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          have hval : ((H.componentGraph q).endAt e j).1 = H.endAt e.1 j := by
            fin_cases j <;> simp [componentGraph]
          have hiff : H.endAt e.1 j = v ↔
              (H.componentGraph q).endAt e j =
                (⟨v, rfl⟩ : H.ComponentVertex q) := by
            constructor
            · intro h
              apply Subtype.ext
              exact hval.trans h
            · intro h
              exact hval.symm.trans (congrArg Subtype.val h)
          change (if heq : Quotient.mk P (H.endAt e.1 0) = q then
              if H.endAt e.1 j = v then (ψ q).val ⟨e.1, heq⟩ else 0
            else 0) =
            if (H.componentGraph q).endAt e j =
                (⟨v, rfl⟩ : H.ComponentVertex q) then (ψ q).val e else 0
          rw [dite_eq_left e.2]
          simp [hiff]
    rw [hsum 0, hsum 1]
    exact (ψ q).conservation ⟨v, rfl⟩
  · intro e
    dsimp [φ]
    exact (ψ (Quotient.mk P (H.endAt e 0))).nowhereZero _

/-- **Jaeger.** A graph without edge cuts of size one or three has a nowhere-zero
`ℤ₂ × ℤ₂`-flow. -/
theorem kleinFlow_of_noOddSmallCut (hb : NoOddSmallCut H) :
    Nonempty (H.NowhereZeroFlow Klein) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
      let := hV
      let : IsEmpty E := ⟨fun e => isEmptyElim (H.endAt e 0)⟩
      refine ⟨⟨fun e => isEmptyElim e, ?_, ?_⟩⟩
      · intro v
        exact isEmptyElim v
      · intro e
        exact isEmptyElim e
  | inr hV =>
      let := hV
      exact kleinFlow_of_nonempty H hb

end GraphPuzzles.GroupColourings
