module

public import GraphPuzzles.SignedFlowSix.Statements

@[expose] public section

/-!
# Proposition 6.1 (ii): the flows of `G^H` and of `G`

A flow of `G^H` restricts to a flow of `G`, and a flow of `G` extends to `G^H` by a proper
3-edge-colouring and a bipartition of `H`. Both constructions keep the set of absolute values.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace ReplFlow

/-- `sumAt` as a double sum over edges and their ends. -/
theorem sumAt_eq (S : SG) (φ : S.E → Fin 2 → ℝ) (v : S.V) :
    S.sumAt φ v = ∑ e, ∑ i, if S.graph.endAt e i = v then φ e i else 0 := by
  unfold SG.sumAt
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- `if_congr` with free decidability instances. -/
theorem ite_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) (x : ℝ) :
    (if p then x else 0) = if q then x else 0 := by
  by_cases hq : q
  · rw [ite_eq_left (h.2 hq), ite_eq_left hq]
  · rw [ite_eq_right (mt h.1 hq), ite_eq_right hq]

/-- At a cubic vertex, numbers which differ on different edge ends run through `Fin 3`. -/
theorem image_eq_univ (S : SG) (hS : S.IsCubic) (f : S.E × Fin 2 → Fin 3)
    (hf : S.IsNumbering f) (v : S.V) :
    Set.InjOn f ((Finset.univ.filter fun h : S.E × Fin 2 ↦ S.graph.endAt h.1 h.2 = v :
      Finset (S.E × Fin 2)) : Set (S.E × Fin 2)) ∧
    (Finset.univ.filter fun h : S.E × Fin 2 ↦ S.graph.endAt h.1 h.2 = v).image f =
      Finset.univ := by
  have hinj : Set.InjOn f ((Finset.univ.filter fun h : S.E × Fin 2 ↦
      S.graph.endAt h.1 h.2 = v : Finset (S.E × Fin 2)) : Set (S.E × Fin 2)) := by
    intro h hh h' hh' heq
    by_contra hne
    have h1 : S.graph.endAt h.1 h.2 = v := by simpa using hh
    have h2 : S.graph.endAt h'.1 h'.2 = v := by simpa using hh'
    exact hf h h' hne (h1.trans h2.symm) heq
  refine ⟨hinj, ?_⟩
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn hinj, Fintype.card_fin, ← hS v]
  unfold LoopMultigraph.degree
  exact (Fintype.card_subtype _).symm

/-- Summing over the edge ends at a cubic vertex is summing over their numbers. -/
theorem sum_numbers (S : SG) (hS : S.IsCubic) (f : S.E × Fin 2 → Fin 3)
    (hf : S.IsNumbering f) (v : S.V) (g : Fin 3 → ℝ) :
    (∑ e, ∑ i, if S.graph.endAt e i = v then g (f (e, i)) else 0) = ∑ q, g q := by
  obtain ⟨hinj, him⟩ := image_eq_univ S hS f hf v
  rw [← him, Finset.sum_image hinj, Finset.sum_filter, Fintype.sum_prod_type]

/-- The value of `φ` on the edge end number `q` at `v`. -/
def val (S : SG) (num : S.E × Fin 2 → Fin 3) (φ : S.E → Fin 2 → ℝ) (v : S.V) (q : Fin 3) : ℝ :=
  ∑ e, ∑ i, if S.graph.endAt e i = v ∧ num (e, i) = q then φ e i else 0

theorem val_eq (S : SG) (hS : S.IsCubic) (num : S.E × Fin 2 → Fin 3)
    (hnum : S.IsNumbering num) (φ : S.E → Fin 2 → ℝ) (v : S.V) (q : Fin 3) :
    ∃ e i, val S num φ v q = φ e i := by
  have hq : q ∈ (Finset.univ.filter fun h : S.E × Fin 2 ↦
      S.graph.endAt h.1 h.2 = v).image num := by
    rw [(image_eq_univ S hS num hnum v).2]; exact Finset.mem_univ _
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hq
  have hv : S.graph.endAt h.1 h.2 = v := by simpa using hh
  refine ⟨h.1, h.2, ?_⟩
  unfold val
  rw [← Fintype.sum_prod_type (f := fun x : S.E × Fin 2 ↦
    if S.graph.endAt x.1 x.2 = v ∧ num (x.1, x.2) = num h then φ x.1 x.2 else 0)]
  rw [Finset.sum_eq_single h]
  · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hv, rfl⟩)
  · intro x _ hne
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨hx, hn⟩
    exact hnum x h hne (hx.trans hv.symm) hn
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Sums over the ends at `v`, weighted by a condition on the number, in terms of `val`. -/
theorem sum_val (S : SG) (num : S.E × Fin 2 → Fin 3) (φ : S.E → Fin 2 → ℝ) (v : S.V)
    (P : Fin 3 → Prop) [DecidablePred P] :
    (∑ q, if P q then val S num φ v q else 0) =
      ∑ e, ∑ i, if S.graph.endAt e i = v ∧ P (num (e, i)) then φ e i else 0 := by
  have h1 : ∀ q, (if P q then val S num φ v q else 0) =
      ∑ e, ∑ i, if P q ∧ S.graph.endAt e i = v ∧ num (e, i) = q then φ e i else 0 := by
    intro q
    by_cases h : P q <;> simp [h, val]
  rw [Finset.sum_congr rfl fun q _ ↦ h1 q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (num (e, i))]
  · by_cases h : P (num (e, i)) <;> by_cases h' : S.graph.endAt e i = v <;> simp [h, h']
  · intro q _ hne
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne h.2.2.symm)
  · intro hn; exact absurd (Finset.mem_univ _) hn

variable (G H : SG) (o : H.V) (b : Fin 3 → H.E × Fin 2) (hb : H.IsStar o b)
  (num : G.E × Fin 2 → Fin 3)

/-- The sum at a vertex of `G^H`: the attached edges and the edges of the copy. -/
theorem sumAt_replace (φ : (replace G H o b hb num).E → Fin 2 → ℝ) (v : G.V)
    (w : {w : H.V // w ≠ o}) :
    (replace G H o b hb num).sumAt φ (v, w) =
      (∑ e, ∑ i, if G.graph.endAt e i = v ∧ H.otherEnd (b (num (e, i))) = w.1
        then φ (.inl e) i else 0) +
      ∑ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o}, ∑ i,
        if H.graph.endAt e.1 i = w.1 then φ (.inr (v, e)) i else 0 := by
  refine (sumAt_eq (replace G H o b hb num) φ (v, w)).trans ?_
  refine (Fintype.sum_sum_type _).trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    refine ite_iff ?_ _
    exact Prod.ext_iff.trans (and_congr Iff.rfl Subtype.ext_iff)
  · refine (Fintype.sum_prod_type _).trans ?_
    rw [Finset.sum_eq_single v]
    · refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      refine ite_iff ?_ _
      exact Prod.ext_iff.trans ((and_iff_right rfl).trans Subtype.ext_iff)
    · intro v' _ hne
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne (Prod.ext_iff.1 h).1)
    · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Restriction of a flow of `G^H` to `G`. -/
theorem restrict {φ : (replace G H o b hb num).E → Fin 2 → ℝ}
    (hφ : (replace G H o b hb num).IsFlow φ) : G.IsFlow fun e i ↦ φ (.inl e) i := by
  refine ⟨fun e ↦ hφ.ends (.inl e), fun v ↦ ?_⟩
  have h0 : ∑ w : {w : H.V // w ≠ o}, (replace G H o b hb num).sumAt φ (v, w) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ hφ.vertex (v, w)
  simp_rw [sumAt_replace] at h0
  rw [Finset.sum_add_distrib] at h0
  have h2 : ∑ w : {w : H.V // w ≠ o}, ∑ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o}, ∑ i,
      (if H.graph.endAt e.1 i = w.1 then φ (.inr (v, e)) i else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Finset.sum_comm]
    have h3 : ∀ i, (∑ w : {w : H.V // w ≠ o},
        if H.graph.endAt e.1 i = w.1 then φ (.inr (v, e)) i else 0) = φ (.inr (v, e)) i := by
      intro i
      rw [Finset.sum_eq_single ⟨H.graph.endAt e.1 i, e.2 i⟩]
      · simp
      · intro w _ hne
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne (Subtype.ext h.symm))
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [Fin.sum_univ_two, h3, h3]
    have h4 := hφ.ends (.inr (v, e))
    have h5 : (replace G H o b hb num).sgn (.inr (v, e)) = 1 := by simp [SG.sgn, replace]
    rw [h5] at h4
    linarith
  rw [h2, add_zero, Finset.sum_comm] at h0
  refine (sumAt_eq _ _ v).trans (Eq.trans ?_ h0)
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single ⟨H.otherEnd (b (num (e, i))), hb.noLoop _⟩]
  · simp
  · intro w _ hne
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne (Subtype.ext h.2.symm))
  · intro hn; exact absurd (Finset.mem_univ _) hn

include hb in
/-- At a vertex `w ≠ o` of `H`, a sum over all edge ends is the sum over the edges of `H - o`
plus the sum over the edges `o w`. -/
theorem sum_split (g : H.E → ℝ) (w : H.V) (hw : w ≠ o) :
    (∑ e, ∑ i, if H.graph.endAt e i = w then g e else 0) =
      (∑ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o}, ∑ i,
        if H.graph.endAt e.1 i = w then g e.1 else 0) +
      ∑ q, if H.otherEnd (b q) = w then g (b q).1 else 0 := by
  have h1 : (∑ q, if H.otherEnd (b q) = w then g (b q).1 else 0) =
      ∑ e, ∑ i, if H.graph.endAt e i = o ∧ H.graph.endAt e (Fin.rev i) = w
        then g e else 0 := by
    rw [← Fintype.sum_prod_type (f := fun x : H.E × Fin 2 ↦
      if H.graph.endAt x.1 x.2 = o ∧ H.graph.endAt x.1 (Fin.rev x.2) = w then g x.1 else 0)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image b)),
      Finset.sum_image hb.inj.injOn]
    · refine Finset.sum_congr rfl fun q _ ↦ if_congr ?_ rfl rfl
      exact (and_iff_right (hb.atVertex q)).symm
    · intro x _ hx
      refine ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx ?_)
      obtain ⟨q, hq⟩ := hb.all x h.1
      exact Finset.mem_image.2 ⟨q, Finset.mem_univ _, hq⟩
  have h2 : (∑ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o}, ∑ i,
        if H.graph.endAt e.1 i = w then g e.1 else 0) =
      ∑ e, if ∀ i, H.graph.endAt e i ≠ o then
        ∑ i, (if H.graph.endAt e i = w then g e else 0) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun e ↦
      ∑ i, if H.graph.endAt e i = w then g e else 0).symm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp only [Fin.sum_univ_two, Fin.forall_fin_two, r0, r1]
  by_cases a0 : H.graph.endAt e 0 = o <;> by_cases a1 : H.graph.endAt e 1 = o <;>
    simp [a0, a1, hw.symm]

/-- Extension of a flow of `G` to `G^H`; `p q` is the colour of the edge `b q`. -/
def extend (c : H.V → Bool) (col : H.E → Fin 3) (p : Fin 3 ≃ Fin 3) (φ : G.E → Fin 2 → ℝ) :
    (replace G H o b hb num).E → Fin 2 → ℝ := fun e i ↦ match e with
  | .inl e => φ e i
  | .inr (v, e) => (if c (H.graph.endAt e.1 i) = c o then -1 else 1) *
      val G num φ v (p.symm (col e.1))

theorem extend_isFlow (c : H.V → Bool) (col : H.E → Fin 3) (p : Fin 3 ≃ Fin 3)
    (hp : ∀ q, p q = col (b q).1) (hH : H.IsCubic)
    (hc : ∀ e, c (H.graph.endAt e 0) ≠ c (H.graph.endAt e 1))
    (hcol : H.IsProperEdgeColouring col) {φ : G.E → Fin 2 → ℝ} (hφ : G.IsFlow φ) :
    (replace G H o b hb num).IsFlow (extend G H o b hb num c col p φ) := by
  constructor
  · rintro (e | ⟨v, e⟩)
    · exact hφ.ends e
    · have h5 : (replace G H o b hb num).sgn (.inr (v, e)) = 1 := by simp [SG.sgn, replace]
      rw [h5]
      have := hc e.1
      simp only [extend]
      cases h0 : c (H.graph.endAt e.1 0) <;> cases h1 : c (H.graph.endAt e.1 1) <;>
        cases h2 : c o <;> simp_all
  · rintro ⟨v, w⟩
    rw [sumAt_replace]
    have hsum : ∑ q, val G num φ v q = 0 := by
      have h := sum_val G num φ v (fun _ ↦ True)
      simp only [ite_true, and_true] at h
      rw [h, ← sumAt_eq]; exact hφ.vertex v
    have hall := sum_numbers H hH (fun h ↦ col h.1) hcol w.1
      (fun q ↦ val G num φ v (p.symm q))
    rw [Equiv.sum_comp p.symm (val G num φ v), hsum,
      sum_split H o b hb (fun e ↦ val G num φ v (p.symm (col e))) w.1 w.2] at hall
    have hback : ∀ q, p.symm (col (b q).1) = q := fun q ↦ by rw [← hp, p.symm_apply_apply]
    simp only [hback] at hall
    have hfirst := sum_val G num φ v (fun q ↦ H.otherEnd (b q) = w.1)
    have hin : (∑ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o}, ∑ i,
        if H.graph.endAt e.1 i = w.1 then
          extend G H o b hb num c col p φ (.inr (v, e)) i else 0) =
        (if c w.1 = c o then -1 else 1) *
        ∑ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o}, ∑ i,
          if H.graph.endAt e.1 i = w.1 then val G num φ v (p.symm (col e.1)) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : H.graph.endAt e.1 i = w.1
      · rw [ite_eq_left h, ite_eq_left h, ← h]; rfl
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [hin]
    change (∑ e, ∑ i, if G.graph.endAt e i = v ∧ H.otherEnd (b (num (e, i))) = w.1
        then φ e i else 0) + _ = 0
    rw [← hfirst]
    by_cases hcw : c w.1 = c o
    · have hz : (∑ q, if H.otherEnd (b q) = w.1 then val G num φ v q else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ?_)
        have h1 := hb.atVertex q
        have h2 := hc (b q).1
        rw [← h, ← h1] at hcw
        unfold SG.otherEnd at hcw
        generalize (b q).2 = i at hcw
        fin_cases i
        · exact h2 hcw.symm
        · exact h2 hcw
      rw [hz] at hall ⊢
      rw [ite_eq_left hcw]; linarith
    · rw [ite_eq_right hcw]; linarith

/-- The transfer of flows, for any set of values closed under negation. -/
theorem transfer (c : H.V → Bool) (col : H.E → Fin 3) (hG : G.IsCubic)
    (hnum : G.IsNumbering num) (hH : H.IsCubic)
    (hc : ∀ e, c (H.graph.endAt e 0) ≠ c (H.graph.endAt e 1))
    (hcol : H.IsProperEdgeColouring col) (P : ℝ → Prop) (hP : ∀ x, P x → P (-x)) :
    (∃ φ, (replace G H o b hb num).IsFlow φ ∧ ∀ e, P (φ e 0)) ↔
      ∃ φ, G.IsFlow φ ∧ ∀ e, P (φ e 0) := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    exact ⟨_, restrict G H o b hb num hφ, fun e ↦ h (.inl e)⟩
  · rintro ⟨φ, hφ, h⟩
    have hinj : Function.Injective fun q ↦ col (b q).1 := by
      intro q q' heq
      by_contra hne
      exact hcol (b q) (b q') (fun h ↦ hne (hb.inj h))
        ((hb.atVertex q).trans (hb.atVertex q').symm) heq
    let p : Fin 3 ≃ Fin 3 := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    refine ⟨_, extend_isFlow G H o b hb num c col p (fun _ ↦ rfl) hH hc hcol hφ, ?_⟩
    have hends : ∀ e i, P (φ e i) := by
      intro e i
      fin_cases i
      · exact h e
      · change P (φ e 1)
        rw [hφ.ends e]
        unfold SG.sgn
        split
        · simpa using h e
        · simpa using hP _ (h e)
    rintro (e | ⟨v, e⟩)
    · exact h e
    · obtain ⟨e', i, hv⟩ := val_eq G hG num hnum φ v (p.symm (col e.1))
      change P ((if c (H.graph.endAt e.1 0) = c o then -1 else 1) *
        val G num φ v (p.symm (col e.1)))
      rw [hv]
      split
      · simpa using hP _ (hends e' i)
      · simpa using hends e' i

/-- Proposition 6.1 (ii). -/
theorem replFlow : ReplFlowStatement := by
  intro G H o b hb num c col hG hnum hH hc hcol
  refine ⟨fun k ↦ and_congr Iff.rfl ?_, fun r ↦ and_congr Iff.rfl ?_⟩
  · refine transfer G H o b hb num c col hG hnum hH hc hcol
      (fun x ↦ (∃ z : ℤ, x = z) ∧ 1 ≤ |x| ∧ |x| ≤ (k : ℝ) - 1) ?_
    rintro x ⟨⟨z, rfl⟩, h⟩
    exact ⟨⟨-z, by push_cast; rfl⟩, by rwa [abs_neg]⟩
  · refine transfer G H o b hb num c col hG hnum hH hc hcol
      (fun x ↦ 1 ≤ |x| ∧ |x| ≤ r - 1) ?_
    intro x h
    rwa [abs_neg]

end ReplFlow
end SignedFlowSix
end GraphPuzzles
