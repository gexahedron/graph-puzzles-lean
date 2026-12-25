module

public import GraphPuzzles.EvenCycles.AlgoStepSupp1

@[expose] public section

/-!
# Steps `supp` and `theta`: subdividing an edge, and cyclic chains of digons

* `subdivOut`: restoring a suppressed vertex of degree two (`HasECD.subdivide`): the cycle
  through the edge `ab` is re-routed through the vertex.
* `orient`: exchange the two signs of some digons of a chain containing an odd digon so that
  the first signs add up to a prescribed value (`exists_orient`).
* `cycChainOut`: the even-cycle decomposition of a cyclic chain of digons of parity `0`
  (Lemma 2.3, `hasECD_cyclic_chain`): the two paths through the oriented chain if it contains
  an odd digon, its digons otherwise.
-/

namespace GraphPuzzles.EvenCycles.Algo.Supp

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {α : Type*}

/-! ### Assembling outputs -/

theorem OutECD.add {H K : SGraph α} {o o' : List (List (α × F₂))} (h : OutECD H o)
    (h' : OutECD K o') : OutECD (H + K) (o ++ o') := by
  obtain ⟨cs, rfl, hcs, hcs0⟩ := h
  obtain ⟨ds, rfl, hds, hds0⟩ := h'
  refine ⟨cs ++ ds, by simp, ?_, ?_⟩
  · simp only [IsDecomp, List.map_append, List.sum_append] at hcs hds ⊢
    rw [hcs, hds]
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hcs0 c h
    · exact hds0 c h

theorem outECD_zero : OutECD (0 : SGraph α) [] := ⟨[], rfl, by simp [IsDecomp], by simp⟩

theorem outECD_cycle (c : SCycle α) (hc : c.parity = 0) : OutECD c.edges [c.steps] :=
  ⟨[c], rfl, by simp [IsDecomp], by simp [hc]⟩

variable [DecidableEq α]

/-! ### Subdividing an edge -/

/-- **Restoring a vertex `p` of degree two** on the edge `ab` (signs `t₁` on `ap`, `t₂` on
`pb`): the first cycle through the edge `ab` of sign `t₁ + t₂` is re-routed through `p`. -/
def subdivOut (a b p : α) (t₁ t₂ : F₂) (o : List (List (α × F₂))) : List (List (α × F₂)) :=
  match pick (hasE a b (t₁ + t₂)) o with
  | some (x, o') => replEdge a b (t₁ + t₂) [(a, t₁), (p, t₂)] x :: o'
  | none => o

/-- **Restoring a vertex of degree two** (the computable form of `HasECD.subdivide`). -/
theorem OutECD.subdivide {H : SGraph α} {a b p : α} {t₁ t₂ : F₂} {o : List (List (α × F₂))}
    (h : OutECD ((s(a, b), t₁ + t₂) ::ₘ H) o) (hp : ¬ VMem p H) (hpa : p ≠ a) (hpb : p ≠ b) :
    OutECD ((s(a, p), t₁) ::ₘ (s(p, b), t₂) ::ₘ H) (subdivOut a b p t₁ t₂ o) := by
  obtain ⟨cs, rfl, hcs⟩ := h
  obtain ⟨c₀, hc₀, hxc₀⟩ := hcs.1.exists_mem (Multiset.mem_cons_self _ _)
  cases hpk : pick (hasE a b (t₁ + t₂)) (cs.map SCycle.steps) with
  | none =>
    have := pick_cycles_none hpk c₀ hc₀
    rw [(hasE_iff c₀ a b _).mpr hxc₀] at this
    exact absurd this (by decide)
  | some q =>
    obtain ⟨x, o'⟩ := q
    obtain ⟨c, cs', rfl, rfl, hcE, hperm⟩ := pick_cycles hpk
    have hxc := (hasE_iff c a b _).mp hcE
    have hcs' := IsECD.perm' hcs hperm
    have hpc : p ∉ c.verts := by
      intro hpv
      obtain ⟨y, hy, hpy⟩ := c.exists_edge_of_mem_verts hpv
      rcases Multiset.mem_cons.mp (Multiset.mem_of_le (hcs'.1.le List.mem_cons_self) hy)
        with rfl | hyH
      · rcases Sym2.mem_iff.mp hpy with h | h
        · exact hpa h
        · exact hpb h
      · exact hp ⟨y, hyH, hpy⟩
    obtain ⟨c', hc's, he, hpar, -⟩ := replEdge_spec c hxc [(a, t₁), (p, t₂)] (by simp) rfl
      (by simp) (by simpa using hpc)
    refine ⟨c' :: cs', by simp [hc's, subdivOut, hpk], ?_⟩
    refine IsECD.replace1 hcs' c' ?_ (X := (s(a, b), t₁ + t₂) ::ₘ 0)
      (Y := (s(a, p), t₁) ::ₘ (s(p, b), t₂) ::ₘ 0) ?_ ?_
    · have h0 := hcs'.2 c List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h0] at hpar
      have := congrArg (· + (t₁ + t₂)) hpar
      simpa [add_assoc] using this
    · simp only [Multiset.cons_add, zero_add]
      rw [he]; rfl
    · simp only [Multiset.cons_add, zero_add]
      rw [Multiset.cons_swap _ (s(a, p), t₁)]
      congr 1
      exact Multiset.cons_swap _ _ _

/-! ### Orienting a chain -/

/-- Does a chain contain an odd digon. -/
def hasOddB (L : List (F₂ × F₂ × α)) : Bool := L.any fun d => d.1 != d.2.1

theorem hasOddB_iff (L : List (F₂ × F₂ × α)) : hasOddB L = true ↔ HasOddDigon L := by
  simp [hasOddB, HasOddDigon]

/-- Exchange the two signs of some digons of a chain so that the first signs add up to `t₀`
(the construction in the proof of `exists_orient`). -/
def orient : List (F₂ × F₂ × α) → F₂ → List (F₂ × F₂ × α)
  | [], _ => []
  | (s, t, w) :: L, t₀ =>
    if hasOddB L then (s, t, w) :: orient L (t₀ + s)
    else if s + chainFirst L = t₀ then (s, t, w) :: L else (t, s, w) :: L

/-- **The oriented chain** (the computable form of `exists_orient`). -/
theorem orient_spec : ∀ (L : List (F₂ × F₂ × α)), HasOddDigon L → ∀ t₀ : F₂,
    (∀ x, chainFrom x (orient L t₀) = chainFrom x L) ∧
      chainTail (orient L t₀) = chainTail L ∧ (∀ x, chainEnd x (orient L t₀) = chainEnd x L) ∧
      chainParity (orient L t₀) = chainParity L ∧ HasOddDigon (orient L t₀) ∧
      chainFirst (orient L t₀) = t₀
  | [], hodd, _ => absurd hodd (by simp [HasOddDigon])
  | (s, t, w) :: L, hodd, t₀ => by
    by_cases hL : HasOddDigon L
    · have hb : hasOddB L = true := (hasOddB_iff L).mpr hL
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := orient_spec L hL (t₀ + s)
      simp only [orient, hb, ite_true]
      refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], ?_, ?_⟩
      · obtain ⟨d, hd, hne⟩ := h5; exact ⟨d, List.mem_cons_of_mem _ hd, hne⟩
      · rw [chainFirst_cons, h6]; abel_nf; simp [F₂_two]
    · have hb : hasOddB L = false := by
        cases h : hasOddB L
        · rfl
        · exact absurd ((hasOddB_iff L).mp h) hL
      have hst : s ≠ t := by
        obtain ⟨d, hd, hne⟩ := hodd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hne
        · exact absurd ⟨d, hd, hne⟩ hL
      simp only [orient, hb, Bool.false_eq_true, ite_false]
      by_cases h0 : s + chainFirst L = t₀
      · rw [ite_eq_left h0]
        exact ⟨fun _ ↦ rfl, rfl, fun _ ↦ rfl, rfl, hodd, by simpa using h0⟩
      · rw [ite_eq_right h0]
        refine ⟨fun x ↦ by simp [digon_comm], rfl, fun _ ↦ rfl,
          by simp [add_comm], ⟨(t, s, w), List.mem_cons_self, Ne.symm hst⟩, ?_⟩
        rw [chainFirst_cons]
        have := F₂_eq_add_one_of_ne _ _ h0
        rw [F₂_eq_add_one_of_ne t s (Ne.symm hst)]
        linear_combination (norm := f2norm) this

/-! ### Cyclic chains of digons (Lemma 2.3) -/

/-- The digons of a chain, as cycles. -/
def evenChainOut : α → List (F₂ × F₂ × α) → List (List (α × F₂))
  | _, [] => []
  | x, (s, _, w) :: L => [(x, s), (w, s)] :: evenChainOut w L

/-- **The even-cycle decomposition of a cyclic chain of digons** (Lemma 2.3): the two paths
through the chain oriented to first sign sum `0`, or the digons if all are even. -/
def cycChainOut (A : α) (L : List (F₂ × F₂ × α)) : List (List (α × F₂)) :=
  if hasOddB L then [chainSteps A (orient L 0), chainSteps A (chainSwap (orient L 0))]
  else evenChainOut A L

theorem outECD_even_chain : ∀ {x : α} {L : List (F₂ × F₂ × α)}, (∀ d ∈ L, d.1 = d.2.1) →
    (x :: chainTail L).IsChain (· ≠ ·) → OutECD (chainFrom x L) (evenChainOut x L)
  | _, [], _, _ => outECD_zero
  | x, (s, t, w) :: L, he, hc => by
    have hst : s = t := he _ List.mem_cons_self
    subst hst
    simp only [chainTail_cons, List.isChain_cons_cons] at hc
    rw [chainFrom_cons]
    refine OutECD.add (o := [[(x, s), (w, s)]]) ?_
      (outECD_even_chain (fun d hd ↦ he d (List.mem_cons_of_mem _ hd)) hc.2)
    let c : SCycle α :=
      { steps := [(x, s), (w, s)]
        two_le := by simp
        nodup := by simpa using hc.1 }
    have := outECD_cycle c (by simp [c, SCycle.parity, F₂_add_self])
    refine this.congr ?_
    simp only [c, SCycle.edges, cycEdges, pathEdges, firstOr_cons, firstOr_nil, digon]
    rw [Sym2.eq_swap (a := w)]
    rfl

/-- **Lemma 2.3**, computably (the form of `hasECD_cyclic_chain`). -/
theorem outECD_cyclic_chain {A : α} {L : List (F₂ × F₂ × α)} (h2 : 2 ≤ L.length)
    (hend : chainEnd A L = A) (hnd : (chainTail L).Nodup) (hpar : chainParity L = 0) :
    OutECD (chainFrom A L) (cycChainOut A L) := by
  have hL : L ≠ [] := by rintro rfl; simp at h2
  have htl : chainTail L ≠ [] := by simpa [chainTail] using hL
  have hlast : (chainTail L).getLast htl = A := by
    rw [← hend, chainEnd_eq_getLast, List.getLast_cons htl]
  have hrot : (A :: (chainTail L).dropLast).Nodup := by
    have := nodup_rotate_last htl hnd
    rwa [hlast] at this
  by_cases hodd : HasOddDigon L
  · have hb : hasOddB L = true := (hasOddB_iff L).mpr hodd
    obtain ⟨h1, h2', h3, h4, -, h6⟩ := orient_spec L hodd 0
    set L₀ := orient L 0 with hL₀def
    have hL₀ : L₀ ≠ [] := by
      rintro h
      have : chainTail L = [] := by rw [← h2', h]; rfl
      exact htl this
    have hlen₀ : L₀.length = L.length := by
      have := congrArg List.length h2'
      simpa [chainTail] using this
    have mk : ∀ (L' : List (F₂ × F₂ × α)), chainTail L' = chainTail L → L' ≠ [] →
        L'.length = L.length → chainFirst L' = 0 →
        ∃ c : SCycle α, c.steps = chainSteps A L' ∧
          c.edges = (pathEdges (chainSteps A L') A : SGraph α) ∧ c.parity = 0 := by
      intro L' hL' hne hlen hfirst
      have htwo : 2 ≤ (chainSteps A L').length := by rw [length_chainSteps, hlen]; exact h2
      have hnodup : ((chainSteps A L').map Prod.fst).Nodup := by
        rw [chainSteps_fst, hL', List.dropLast_cons_of_ne_nil htl]; exact hrot
      refine ⟨⟨chainSteps A L', htwo, hnodup⟩, rfl, ?_, ?_⟩
      · simp only [SCycle.edges]
        rw [cycEdges_eq _ A, firstOr_chainSteps_of_ne A hne]
      · simp only [SCycle.parity, chainSteps_snd_sum, hfirst]
    obtain ⟨c₁, hs₁, hc₁, hp₁⟩ := mk L₀ h2' hL₀ hlen₀ h6
    have hsec : chainSecond L₀ = 0 := by
      have := chainFirst_add_chainSecond L₀
      rw [h6, h4, hpar, zero_add] at this
      exact this
    obtain ⟨c₂, hs₂, hc₂, hp₂⟩ := mk (chainSwap L₀) (by simp [h2'])
      (by simpa [chainSwap] using hL₀) (by simp [hlen₀]) (by simp [hsec])
    refine ⟨[c₁, c₂], ?_, ?_, ?_⟩
    · simp [cycChainOut, hb, hs₁, hs₂, hL₀def]
    · simp only [IsDecomp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hc₁, hc₂]
      have := chainSteps_edges A L₀
      rw [h3, hend] at this
      rw [this, h1]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp₁
      · exact hp₂
  · have hb : hasOddB L = false := by
      cases h : hasOddB L
      · rfl
      · exact absurd ((hasOddB_iff L).mp h) hodd
    rw [cycChainOut, hb, ite_eq_right (by decide)]
    refine outECD_even_chain (fun d hd ↦ ?_) ?_
    · by_contra h; exact hodd ⟨d, hd, h⟩
    · have hpw : (chainTail L).Pairwise (· ≠ ·) := hnd
      refine List.isChain_cons.mpr ⟨?_, hpw.isChain⟩
      intro y hy
      have hlen2 : 2 ≤ (chainTail L).length := by simpa [chainTail] using h2
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil htl
      have hy' : y = a := by rw [hal] at hy; simpa [eq_comm] using hy
      subst hy'
      have hl : l ≠ [] := by rintro rfl; rw [hal] at hlen2; simp at hlen2
      have key : ∀ (m : List α) (hm : m ≠ []), m = y :: l → m.getLast hm ∈ l := by
        rintro m hm rfl; rw [List.getLast_cons hl]; exact List.getLast_mem hl
      have hA : A ∈ l := hlast ▸ key _ htl hal
      rw [hal] at hnd
      intro h
      exact (List.nodup_cons.mp hnd).1 (h ▸ hA)

end GraphPuzzles.EvenCycles.Algo.Supp
