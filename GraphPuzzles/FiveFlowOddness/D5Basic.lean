module

public import GraphPuzzles.FiveFlowOddness.D5AMain
public import GraphPuzzles.FiveFlowOddness.D5BMain
public import GraphPuzzles.FiveFlowOddness.D23Main

@[expose] public section

/-!
# Lane `d5`: the two shores of a cyclic cut of five edges

`A` and `B` are the two shores (in either order). A pair of cut edges, or two disjoint pairs,
cannot separate the flows of `A` from the flows of `B`, and three cut edges exist whose pairs are
realised on both shores.
-/

namespace GraphPuzzles.FiveFlowOddness.D5

open LoopMultigraph SixFlow D5B

universe u v

section Count

variable {a b m c d : Prop} [Decidable a] [Decidable b] [Decidable m] [Decidable c] [Decidable d]

/-- The number of true statements among five. -/
abbrev count5 (a b m c d : Prop) [Decidable a] [Decidable b] [Decidable m] [Decidable c]
    [Decidable d] : ℕ :=
  (if a then 1 else 0) + ((if b then 1 else 0) + ((if m then 1 else 0) +
    ((if c then 1 else 0) + if d then 1 else 0)))

theorem count_two (h : 2 = count5 a b m c d) :
    (¬a ∧ ¬b) ∨ (¬c ∧ ¬d) ∨ (¬m ∧ ¬d) ∨ (¬m ∧ ¬c) := by
  by_cases a <;> by_cases b <;> by_cases m <;> by_cases c <;> by_cases d <;> simp_all [count5]

theorem count_four_in (h : 4 = count5 a b m c d) (ha : a) (hb : b) :
    (m ∧ (c ↔ ¬d)) ∨ (c ∧ (m ↔ ¬d)) := by
  by_cases m <;> by_cases c <;> by_cases d <;> simp_all [count5]

theorem count_four_out (h : 4 = count5 a b m c d) (hab : ¬(a ∧ b)) : m ∧ c ∧ d := by
  by_cases a <;> by_cases b <;> by_cases m <;> by_cases c <;> by_cases d <;> simp_all [count5]

theorem count_two_two (h : 2 = count5 a b m c d) (hab : ¬(¬a ∧ ¬b)) (hcd : ¬(¬c ∧ ¬d)) :
    (a ↔ ¬b) ∧ (c ↔ ¬d) ∧ ¬m := by
  by_cases a <;> by_cases b <;> by_cases m <;> by_cases c <;> by_cases d <;> simp_all [count5]

theorem count_four_two (h : 4 = count5 a b m c d) (hk : ¬((a ∧ b) ∧ c ∧ d)) :
    m ∧ ((a ∧ b ∧ (c ↔ ¬d)) ∨ (c ∧ d ∧ (a ↔ ¬b))) := by
  by_cases a <;> by_cases b <;> by_cases m <;> by_cases c <;> by_cases d <;> simp_all [count5]

end Count

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {A B : Finset V}

/-- Two shores of a cut of five edges. -/
structure Shores (G : LoopMultigraph V E) (F : Finset E) (A B : Finset V) : Prop where
  left : CutCtx G F A 5
  right : CutCtx G F B 5
  ports : ports G B = ports G A
  odd : fullOdd G F A + fullOdd G F B ≤ 4

omit [DecidableEq E] in
theorem Shores.symm (h : Shores G F A B) : Shores G F B A :=
  ⟨h.right, h.left, h.ports.symm, by have := h.odd; omega⟩

theorem Shores.fports (h : Shores G F A B) : fports G F B = fports G F A := by
  unfold FiveFlowOddness.fports
  rw [h.ports]

omit [DecidableEq E] in
theorem Shores.card (h : Shores G F A B) : (FiveFlowOddness.ports G A).card = 5 := h.left.card

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The other three elements of a set of five. -/
theorem exists_three {P : Finset E} (hP : P.card = 5) {a b : E} (ha : a ∈ P) (hb : b ∈ P)
    (hab : a ≠ b) : ∃ r s t, P = {a, b, r, s, t} ∧ Distinct5 a b r s t := by
  have hb' : b ∈ P.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h3 : ((P.erase a).erase b).card = 3 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hP]
  obtain ⟨r, s, t, hrs, hrt, hst, h⟩ := Finset.card_eq_three.1 h3
  have hm : ∀ x ∈ ({r, s, t} : Finset E), a ≠ x ∧ b ≠ x := fun x hx ↦ by
    rw [← h] at hx
    simp only [Finset.mem_erase] at hx
    exact ⟨hx.2.1.symm, hx.1.symm⟩
  have hr := hm r (by simp)
  have hs := hm s (by simp)
  have ht := hm t (by simp)
  refine ⟨r, s, t, ?_, hab, hr.1, hs.1, ht.1, hr.2, hs.2, ht.2, hrs, hrt, hst⟩
  rw [← h, Finset.insert_erase hb', Finset.insert_erase ha]

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The fifth element. -/
theorem exists_fifth {P : Finset E} (hP : P.card = 5) {a b c d : E} (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (hd : d ∈ P) (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : ∃ m, P = {a, b, m, c, d} ∧ Distinct5 a b m c d := by
  have h4 : ({a, b, c, d} : Finset E).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hsub : ({a, b, c, d} : Finset E) ⊆ P := by
    simp [Finset.insert_subset_iff, ha, hb, hc, hd]
  obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b, c, d} : Finset E)) (t := P) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
  have hD : Distinct5 a b m c d := ⟨hab, Ne.symm hm'.1, hac, had, Ne.symm hm'.2.1, hbc, hbd,
    hm'.2.2.1, hm'.2.2.2, hcd⟩
  refine ⟨m, (Finset.eq_of_subset_of_card_le ?_ ?_).symm, hD⟩
  · simp [Finset.insert_subset_iff, ha, hb, hc, hd, hm]
  · have := card_five hD (fun _ ↦ True)
    simp only [Finset.filter_true, ite_true] at this
    omega

omit [DecidableEq V] in
/-- Two disjoint pairs of the five cut edges are not both opposite. -/
theorem not_both [DecidableEq V] {a b m c d : E} (hP : ports G A = {a, b, m, c, d})
    (h : Distinct5 a b m c d) {x : E → ZMod 5} (hx : Realizes G A x)
    (h1 : outVal G A x a + outVal G A x b = 0) (h2 : outVal G A x c + outVal G A x d = 0) :
    False := by
  have ht := ShoreFlow.portTupleStatement V E G A x hx
  have hs := ht.2
  rw [hP, sum_five h, ← add_assoc, h1, h2, zero_add, add_zero] at hs
  exact D23.outVal_ne_zero ht (by rw [hP]; simp) hs

/-- The number of cut edges in `F`. -/
theorem card_fports {a b m c d : E} (hP : ports G A = {a, b, m, c, d}) (h : Distinct5 a b m c d) :
    (fports G F A).card =
      (if a ∈ F then 1 else 0) + ((if b ∈ F then 1 else 0) + ((if m ∈ F then 1 else 0) +
        ((if c ∈ F then 1 else 0) + if d ∈ F then 1 else 0))) := by
  unfold fports
  rw [hP, card_five h]

theorem Shores.cases (h : Shores G F A B) : (FiveFlowOddness.fports G F A).card = 0 ∨
    (FiveFlowOddness.fports G F A).card = 2 ∨ (FiveFlowOddness.fports G F A).card = 4 := by
  have h1 : Even (FiveFlowOddness.fports G F A).card :=
    Forest.factorPortsEvenStatement V E G F A h.left.even
  have h2 : (FiveFlowOddness.fports G F A).card ≤ (FiveFlowOddness.ports G A).card :=
    Finset.card_filter_le _ _
  rw [h.card] at h2
  obtain ⟨r, hr⟩ := h1
  omega

/-- A pair in `F` that `B` does not realise: `A` contains no odd component. -/
theorem Shores.zero_of_not (h : Shores G F A B) {p q : E} (hp : p ∈ FiveFlowOddness.ports G A)
    (hq : q ∈ FiveFlowOddness.ports G A) (hpq : p ≠ q) (hF : p ∈ F ↔ q ∈ F)
    (hno : ¬ RealizesPair G B p q) : fullOdd G F A = 0 := by
  have h4 := (D5A.odd_of_not_realizes h.right (h.ports ▸ hp) (h.ports ▸ hq) hpq hF hno).1
  have := h.odd
  omega

/-- The path cap on `A` with an unrealised pair of `B` at one end. -/
theorem Shores.path (h : Shores G F A B) {a b m c d : E}
    (hP : FiveFlowOddness.ports G A = {a, b, m, c, d}) (hD : Distinct5 a b m c d)
    (h4 : (FiveFlowOddness.fports G F A).card = 4) (ha : a ∈ F) (hb : b ∈ F) (hm : m ∈ F)
    (hcd : c ∈ F ↔ d ∉ F) (hno : ¬ RealizesPair G B a b) :
    ∃ x, Realizes G A x ∧ outVal G A x a + outVal G A x b ≠ 0 ∧
      outVal G A x c + outVal G A x d ≠ 0 :=
  D5B.path5Statement V E G F A h.left a b m c d hP hD.ab hD.am hD.ac hD.ad hD.bm hD.bc hD.bd
    hD.mc hD.md hD.cd (Or.inr ⟨h4, ha, hb, hm, hcd, h.zero_of_not (by rw [hP]; simp)
      (by rw [hP]; simp) hD.ab (by tauto) hno⟩)

/-- One pair does not separate the two shores. -/
theorem Shores.one_pair (h : Shores G F A B) {a b : E} (ha : a ∈ FiveFlowOddness.ports G A)
    (hb : b ∈ FiveFlowOddness.ports G A) (hab : a ≠ b)
    (hit : ∀ x, Realizes G A x → outVal G A x a + outVal G A x b = 0)
    (hno : ¬ RealizesPair G B a b) : False := by
  obtain ⟨r, s, t, hP, hD⟩ := exists_three h.card ha hb hab
  have hc := card_fports (F := F) hP hD
  have hr : r ∈ FiveFlowOddness.ports G A := by rw [hP]; simp
  have hs : s ∈ FiveFlowOddness.ports G A := by rw [hP]; simp
  have ht : t ∈ FiveFlowOddness.ports G A := by rw [hP]; simp
  have hP1 : FiveFlowOddness.ports G A = {a, b, s, r, t} := by
    rw [hP, Finset.insert_comm r s]
  have hP2 : FiveFlowOddness.ports G A = {a, b, t, r, s} := by
    rw [hP, Finset.pair_comm s t, Finset.insert_comm r t]
  have hD1 : Distinct5 a b s r t :=
    ⟨hD.ab, hD.ac, hD.am, hD.ad, hD.bc, hD.bm, hD.bd, hD.mc.symm, hD.cd, hD.md⟩
  have hD2 : Distinct5 a b t r s :=
    ⟨hD.ab, hD.ad, hD.am, hD.ac, hD.bd, hD.bm, hD.bc, hD.md.symm, hD.cd.symm, hD.mc⟩
  -- a pair disjoint from `{a, b}` is not realised by `A`
  have nst : ¬ RealizesPair G A s t := fun ⟨x, hx, h0⟩ ↦ not_both hP hD hx (hit x hx) h0
  have nrt : ¬ RealizesPair G A r t := fun ⟨x, hx, h0⟩ ↦ not_both hP1 hD1 hx (hit x hx) h0
  have nrs : ¬ RealizesPair G A r s := fun ⟨x, hx, h0⟩ ↦ not_both hP2 hD2 hx (hit x hx) h0
  obtain ⟨hA1, hA2⟩ := D5A.pair5Statement V E G F A h.left
  obtain ⟨hB1, -⟩ := D5A.pair5Statement V E G F B h.right
  rw [h.ports, h.fports] at hB1
  rcases h.cases with h0 | h2 | h4
  · exact hno (hB1 a b ha hb hab (Or.inl h0))
  · have k1 : ¬ (a ∉ F ∧ b ∉ F) := fun k ↦ hno (hB1 a b ha hb hab (Or.inr (Or.inl ⟨h2, k⟩)))
    have k2 : ¬ (s ∉ F ∧ t ∉ F) := fun k ↦ nst (hA1 s t hs ht hD.cd (Or.inr (Or.inl ⟨h2, k⟩)))
    have k3 : ¬ (r ∉ F ∧ t ∉ F) := fun k ↦ nrt (hA1 r t hr ht hD.md (Or.inr (Or.inl ⟨h2, k⟩)))
    have k4 : ¬ (r ∉ F ∧ s ∉ F) := fun k ↦ nrs (hA1 r s hr hs hD.mc (Or.inr (Or.inl ⟨h2, k⟩)))
    rw [h2] at hc
    exact (count_two hc).elim k1 fun k ↦ k.elim k2 fun k ↦ k.elim k3 k4
  · by_cases hF : a ∈ F ∧ b ∈ F
    · obtain ⟨haF, hbF⟩ := hF
      rw [h4] at hc
      rcases count_four_in hc haF hbF with ⟨hm, hcd⟩ | ⟨hm, hcd⟩
      · obtain ⟨x, hx, hx1, -⟩ := h.path hP hD h4 haF hbF hm hcd hno
        exact hx1 (hit x hx)
      · obtain ⟨x, hx, hx1, -⟩ := h.path hP1 hD1 h4 haF hbF hm hcd hno
        exact hx1 (hit x hx)
    · rw [h4] at hc
      have key := count_four_out hc hF
      have m : ∀ e ∈ FiveFlowOddness.ports G A, e ∈ F → e ∈ FiveFlowOddness.fports G F A :=
        fun e he heF ↦ Finset.mem_filter.2 ⟨he, heF⟩
      have hr' := m r hr key.1
      have hset := hA2 h4 r s r t hr' (m s hs key.2.1) hr' (m t ht key.2.2) hD.mc hD.md nrs nrt
      have hmem : s ∈ ({r, t} : Finset E) := hset ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim hD.mc.symm hD.cd

/-- Two disjoint pairs do not separate the two shores. -/
theorem Shores.two_pairs (h : Shores G F A B) {a b m c d : E}
    (hP : FiveFlowOddness.ports G A = {a, b, m, c, d}) (hD : Distinct5 a b m c d)
    (hit : ∀ x, Realizes G A x → outVal G A x a + outVal G A x b = 0 ∨
      outVal G A x c + outVal G A x d = 0)
    (hno : ¬ RealizesPair G B a b) (hno' : ¬ RealizesPair G B c d) : False := by
  have hc := card_fports (F := F) hP hD
  have ha : a ∈ FiveFlowOddness.ports G A := by rw [hP]; simp
  have hb : b ∈ FiveFlowOddness.ports G A := by rw [hP]; simp
  have hc1 : c ∈ FiveFlowOddness.ports G A := by rw [hP]; simp
  have hd : d ∈ FiveFlowOddness.ports G A := by rw [hP]; simp
  obtain ⟨hB1, hB2⟩ := D5A.pair5Statement V E G F B h.right
  rw [h.ports, h.fports] at hB1
  rw [h.fports] at hB2
  rcases h.cases with h0 | h2 | h4
  · exact hno (hB1 a b ha hb hD.ab (Or.inl h0))
  · have k1 : ¬ (a ∉ F ∧ b ∉ F) := fun k ↦ hno (hB1 a b ha hb hD.ab (Or.inr (Or.inl ⟨h2, k⟩)))
    have k2 : ¬ (c ∉ F ∧ d ∉ F) := fun k ↦ hno' (hB1 c d hc1 hd hD.cd (Or.inr (Or.inl ⟨h2, k⟩)))
    rw [h2] at hc
    have key := count_two_two hc k1 k2
    obtain ⟨x, hx, hx1, hx2⟩ := D5B.path5Statement V E G F A h.left a b m c d hP hD.ab hD.am hD.ac
      hD.ad hD.bm hD.bc hD.bd hD.mc hD.md hD.cd (Or.inl ⟨h2, key⟩)
    exact (hit x hx).elim hx1 hx2
  · have k : ¬ ((a ∈ F ∧ b ∈ F) ∧ c ∈ F ∧ d ∈ F) := by
      rintro ⟨⟨h1, h2⟩, h3, h5⟩
      have hset := hB2 h4 a b c d (Finset.mem_filter.2 ⟨ha, h1⟩) (Finset.mem_filter.2 ⟨hb, h2⟩)
        (Finset.mem_filter.2 ⟨hc1, h3⟩) (Finset.mem_filter.2 ⟨hd, h5⟩) hD.ab hD.cd hno hno'
      have hmem : a ∈ ({c, d} : Finset E) := hset ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim hD.ac hD.ad
    rw [h4] at hc
    obtain ⟨hm, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := count_four_two hc k
    · obtain ⟨x, hx, hx1, hx2⟩ := h.path hP hD h4 h1 h2 hm h3 hno
      exact (hit x hx).elim hx1 hx2
    · have hP' : FiveFlowOddness.ports G A = {c, d, m, a, b} := by
        rw [hP]
        ext e
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hD' : Distinct5 c d m a b := ⟨hD.cd, hD.mc.symm, hD.ac.symm, hD.bc.symm, hD.md.symm,
        hD.ad.symm, hD.bd.symm, hD.am.symm, hD.bm.symm, hD.ab⟩
      obtain ⟨x, hx, hx1, hx2⟩ := h.path hP' hD' h4 h1 h2 hm h3 hno'
      exact (hit x hx).elim hx2 hx1

/-- All pairs of `T` are realised on both shores. -/
def Common (G : LoopMultigraph V E) (A B : Finset V) (T : Finset E) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → RealizesPair G A p q ∧ RealizesPair G B p q

/-- Four cut edges in `F` and an unrealised pair of `A`. -/
theorem Shores.triangle_four (h : Shores G F A B)
    (h4 : (FiveFlowOddness.fports G F A).card = 4) {p q : E}
    (hp : p ∈ FiveFlowOddness.fports G F A) (hq : q ∈ FiveFlowOddness.fports G F A) (hpq : p ≠ q)
    (hno : ¬ RealizesPair G A p q) :
    ∃ T ⊆ FiveFlowOddness.ports G A, T.card = 3 ∧ Common G A B T := by
  have hpP := Finset.mem_filter.1 hp
  have hqP := Finset.mem_filter.1 hq
  have h0 : fullOdd G F B = 0 := h.symm.zero_of_not (h.ports ▸ hpP.1) (h.ports ▸ hqP.1) hpq
    (by tauto) hno
  obtain ⟨-, hA2⟩ := D5A.pair5Statement V E G F A h.left
  obtain ⟨hB1, -⟩ := D5A.pair5Statement V E G F B h.right
  rw [h.ports, h.fports] at hB1
  refine ⟨(FiveFlowOddness.fports G F A).erase p,
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _),
    by rw [Finset.card_erase_of_mem hp, h4], fun r hr s hs hrs ↦ ?_⟩
  obtain ⟨hrp, hr⟩ := Finset.mem_erase.1 hr
  obtain ⟨hsp, hs⟩ := Finset.mem_erase.1 hs
  have hrP := Finset.mem_filter.1 hr
  have hsP := Finset.mem_filter.1 hs
  refine ⟨?_, hB1 r s hrP.1 hsP.1 hrs (Or.inr (Or.inr ⟨h4, hrP.2, hsP.2, by omega⟩))⟩
  by_contra hno'
  have hset := hA2 h4 p q r s hp hq hr hs hpq hrs hno hno'
  have hmem : p ∈ ({r, s} : Finset E) := hset ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.elim hrp.symm hsp.symm

/-- Three cut edges whose pairs are realised on both shores. -/
theorem Shores.triangle (h : Shores G F A B) :
    ∃ T ⊆ FiveFlowOddness.ports G A, T.card = 3 ∧ Common G A B T := by
  obtain ⟨hA1, -⟩ := D5A.pair5Statement V E G F A h.left
  obtain ⟨hB1, -⟩ := D5A.pair5Statement V E G F B h.right
  rw [h.ports, h.fports] at hB1
  rcases h.cases with h0 | h2 | h4
  · obtain ⟨T, hT, h3⟩ := Finset.exists_subset_card_eq
      (s := FiveFlowOddness.ports G A) (n := 3) (by rw [h.card]; omega)
    exact ⟨T, hT, h3, fun p hp q hq hpq ↦ ⟨hA1 p q (hT hp) (hT hq) hpq (Or.inl h0),
      hB1 p q (hT hp) (hT hq) hpq (Or.inl h0)⟩⟩
  · refine ⟨(FiveFlowOddness.ports G A).filter fun e ↦ e ∉ F, Finset.filter_subset _ _, ?_,
      fun p hp q hq hpq ↦ ?_⟩
    · have hsum := Finset.card_filter_add_card_filter_not
        (s := FiveFlowOddness.ports G A) (fun e ↦ e ∈ F)
      have h2' : ((FiveFlowOddness.ports G A).filter fun e ↦ e ∈ F).card = 2 := h2
      rw [h2', h.card] at hsum
      omega
    · obtain ⟨hp, hpF⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq, hqF⟩ := Finset.mem_filter.1 hq
      exact ⟨hA1 p q hp hq hpq (Or.inr (Or.inl ⟨h2, hpF, hqF⟩)),
        hB1 p q hp hq hpq (Or.inr (Or.inl ⟨h2, hpF, hqF⟩))⟩
  · by_cases hall : Common G A B (FiveFlowOddness.fports G F A)
    · obtain ⟨T, hT, h3⟩ := Finset.exists_subset_card_eq
        (s := FiveFlowOddness.fports G F A) (n := 3) (by omega)
      exact ⟨T, hT.trans (Finset.filter_subset _ _), h3,
        fun p hp q hq hpq ↦ hall p (hT hp) q (hT hq) hpq⟩
    · unfold Common at hall
      push Not at hall
      obtain ⟨p, hp, q, hq, hpq, hno⟩ := hall
      by_cases hA : RealizesPair G A p q
      · obtain ⟨T, hT, h3, hC⟩ := h.symm.triangle_four (by rw [h.fports, h4])
          (by rwa [h.fports]) (by rwa [h.fports]) hpq (hno hA)
        exact ⟨T, h.ports ▸ hT, h3, fun p hp q hq hpq ↦ (hC p hp q hq hpq).symm⟩
      · exact h.triangle_four h4 hp hq hpq hA

end GraphPuzzles.FiveFlowOddness.D5
