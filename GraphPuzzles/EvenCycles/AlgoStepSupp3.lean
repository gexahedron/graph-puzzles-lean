module

public import GraphPuzzles.EvenCycles.AlgoStepSupp2

@[expose] public section

/-!
# Steps `supp`: two tracks, and replacing a mark by a chain (Lemma 2.1)

`TTO R A B t t' x₁ x₂ rest` is the computable form of `TwoTrack R A B t t'`: `x₁, x₂` are
the step lists of the two cycles through the two parallel edges `AB` (of signs `t, t'`), and
`rest` those of the other cycles.

* `ofOdd`: an odd digon lies on two distinct cycles (`twoTrack_of_odd`);
* `TTO.merge`: contracting the middle vertex of two consecutive digons of the tracks
  (`TwoTrack.merge`);
* `TTO.expand`: the tracks are extended along a chain, each through one edge of every digon
  (`TwoTrack.expand`, at once);
* `chainRestoreOut`: the mark of one or two digons created in case A of Lemma 2.4 is replaced
  by the chain of digons of the path `u v w` (`HasECD.chain_restore`).
-/

namespace GraphPuzzles.EvenCycles.Algo.Supp

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

/-- **Two tracks**, computably: `x₁, x₂, rest` are the step lists of an even-cycle
decomposition `c₁ :: c₂ :: cs` of `R` plus two parallel edges `AB` of signs `t, t'`, where
`c₁` contains the first and `c₂` the second. -/
def TTO (R : SGraph α) (A B : α) (t t' : F₂) (x₁ x₂ : List (α × F₂))
    (rest : List (List (α × F₂))) : Prop :=
  ∃ (c₁ c₂ : SCycle α) (cs : List (SCycle α)) (R₁ R₂ : SGraph α),
    c₁.steps = x₁ ∧ c₂.steps = x₂ ∧ cs.map SCycle.steps = rest ∧
    IsECD ((s(A, B), t) ::ₘ (s(A, B), t') ::ₘ R) (c₁ :: c₂ :: cs) ∧
    c₁.edges = (s(A, B), t) ::ₘ R₁ ∧ c₂.edges = (s(A, B), t') ::ₘ R₂

theorem TTO.symm {R : SGraph α} {A B : α} {t t' : F₂} {x₁ x₂ : List (α × F₂)}
    {rest : List (List (α × F₂))} (h : TTO R A B t t' x₁ x₂ rest) : TTO R B A t t' x₁ x₂ rest := by
  obtain ⟨c₁, c₂, cs, R₁, R₂, h1, h2, h3, hE, h₁, h₂⟩ := h
  refine ⟨c₁, c₂, cs, R₁, R₂, h1, h2, h3, ?_, ?_, ?_⟩
  · rw [Sym2.eq_swap]; exact hE
  · rw [Sym2.eq_swap]; exact h₁
  · rw [Sym2.eq_swap]; exact h₂

/-- The two tracks of an odd digon: the first cycle through its first edge, and the first
other cycle through its second edge. -/
def ofOdd (A B : α) (t : F₂) (o : List (List (α × F₂))) :
    Option (List (α × F₂) × List (α × F₂) × List (List (α × F₂))) :=
  match pick (hasE A B t) o with
  | some (x₁, o₁) =>
    match pick (hasE A B (t + 1)) o₁ with
    | some (x₂, o₂) => some (x₁, x₂, o₂)
    | none => none
  | none => none

theorem pick_cycles_some {p : List (α × F₂) → Bool} {cs : List (SCycle α)} {c₀ : SCycle α}
    (hc₀ : c₀ ∈ cs) (hp : p c₀.steps = true) :
    ∃ (c : SCycle α) (cs' : List (SCycle α)),
      pick p (cs.map SCycle.steps) = some (c.steps, cs'.map SCycle.steps) ∧
      p c.steps = true ∧ cs.Perm (c :: cs') := by
  cases hpk : pick p (cs.map SCycle.steps) with
  | none =>
    have := pick_cycles_none hpk c₀ hc₀
    rw [hp] at this
    exact absurd this (by decide)
  | some q =>
    obtain ⟨x, o'⟩ := q
    obtain ⟨c, cs', rfl, rfl, hcE, hperm⟩ := pick_cycles hpk
    exact ⟨c, cs', rfl, hcE, hperm⟩

/-- **An odd digon is traversed by two distinct cycles** (the computable form of
`twoTrack_of_odd`). -/
theorem ofOdd_spec {R : SGraph α} {A B : α} {t : F₂} {o : List (List (α × F₂))}
    (h : OutECD (digon A B t (t + 1) + R) o) :
    ∃ x₁ x₂ rest, ofOdd A B t o = some (x₁, x₂, rest) ∧ TTO R A B t (t + 1) x₁ x₂ rest := by
  obtain ⟨cs, rfl, hcs⟩ := h
  have hne : ((s(A, B), t) : SEdge α) ≠ (s(A, B), t + 1) := by simp
  have hmem : (s(A, B), t) ∈ digon A B t (t + 1) + R := by simp [digon]
  obtain ⟨c₀, hc₀, he₀⟩ := hcs.1.exists_mem hmem
  obtain ⟨c₁, cs₁, hpk, hc₁E, hperm₁⟩ := pick_cycles_some hc₀ ((hasE_iff c₀ A B t).mpr he₀)
  have he₁ := (hasE_iff c₁ A B t).mp hc₁E
  have hcs₁ := IsECD.perm' hcs hperm₁
  have hnot : (s(A, B), t + 1) ∉ c₁.edges := by
    intro he₂
    have hle : (s(A, B), t) ::ₘ (s(A, B), t + 1) ::ₘ 0 ≤ c₁.edges := by
      rw [Multiset.le_iff_count]
      intro e
      by_cases h1 : e = (s(A, B), t)
      · subst h1
        simp [hne]
        exact Multiset.count_pos.mpr he₁
      · by_cases h2 : e = (s(A, B), t + 1)
        · subst h2
          simp [hne.symm]
          exact Multiset.count_pos.mpr he₂
        · simp [h1, h2]
    have := (c₁.eq_digon_of_two_parallel hle).2
    rw [hcs₁.2 c₁ List.mem_cons_self, ← add_assoc, F₂_add_self, zero_add] at this
    exact zero_ne_one this
  have hH : digon A B t (t + 1) + R = c₁.edges + (cs₁.map SCycle.edges).sum := by
    have := hcs₁.1
    simp only [IsDecomp, List.map_cons, List.sum_cons] at this
    exact this.symm
  have hmem₂ : (s(A, B), t + 1) ∈ (cs₁.map SCycle.edges).sum := by
    have : (s(A, B), t + 1) ∈ digon A B t (t + 1) + R := by simp [digon]
    rw [hH] at this
    rcases Multiset.mem_add.mp this with h | h
    · exact absurd h hnot
    · exact h
  obtain ⟨m, hm, hem⟩ := mem_list_sum.mp hmem₂
  obtain ⟨c₀', hc₀', rfl⟩ := List.mem_map.mp hm
  obtain ⟨c₂, cs₂, hpk₂, hc₂E, hperm₂⟩ :=
    pick_cycles_some hc₀' ((hasE_iff c₀' A B _).mpr hem)
  have he₂ := (hasE_iff c₂ A B _).mp hc₂E
  refine ⟨c₁.steps, c₂.steps, cs₂.map SCycle.steps, by simp [ofOdd, hpk, hpk₂],
    c₁, c₂, cs₂, c₁.edges.erase (s(A, B), t), c₂.edges.erase (s(A, B), t + 1),
    rfl, rfl, rfl, ?_, (Multiset.cons_erase he₁).symm, (Multiset.cons_erase he₂).symm⟩
  have hcs₂ := IsECD.perm' hcs₁ (List.Perm.cons c₁ hperm₂)
  exact ⟨hcs₂.1.trans (by simp [digon]), hcs₂.2⟩

/-- The decomposition of the graph minus the two parallel edges. -/
theorem TTO.R_eq {R : SGraph α} {A B : α} {t t' : F₂} {c₁ c₂ : SCycle α}
    {cs : List (SCycle α)} {R₁ R₂ : SGraph α}
    (h : IsECD ((s(A, B), t) ::ₘ (s(A, B), t') ::ₘ R) (c₁ :: c₂ :: cs))
    (h₁ : c₁.edges = (s(A, B), t) ::ₘ R₁) (h₂ : c₂.edges = (s(A, B), t') ::ₘ R₂) :
    R = R₁ + R₂ + (cs.map SCycle.edges).sum :=
  TwoTrack.R_eq h h₁ h₂

theorem isECD_of_two {R : SGraph α} {A B : α} {t t' : F₂} (c₁ c₂ : SCycle α)
    (cs : List (SCycle α)) (R₁ R₂ : SGraph α) (h₁ : c₁.edges = (s(A, B), t) ::ₘ R₁)
    (h₂ : c₂.edges = (s(A, B), t') ::ₘ R₂) (hR : R₁ + R₂ + (cs.map SCycle.edges).sum = R)
    (hp₁ : c₁.parity = 0) (hp₂ : c₂.parity = 0) (hrest : ∀ c ∈ cs, c.parity = 0) :
    IsECD ((s(A, B), t) ::ₘ (s(A, B), t') ::ₘ R) (c₁ :: c₂ :: cs) := by
  refine ⟨?_, ?_⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons, h₁, h₂, ← hR]
    mabel
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp₁
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp₂
    · exact hrest c hc

/-- **Merging two consecutive digons of the two tracks** (the computable form of
`TwoTrack.merge`): the middle vertex `w` is contracted on both cycles. -/
theorem TTO.merge {R : SGraph α} {A w B : α} {x y t t' : F₂} {x₁ x₂ : List (α × F₂)}
    {rest : List (List (α × F₂))} (h : TTO (digon A w x y + R) w B t t' x₁ x₂ rest)
    (hw : ¬ VMem w R) (hAB : A ≠ B) :
    TTO R A B (wsum w x₁) (wsum w x₂) (contr w x₁) (contr w x₂) rest ∧
      wsum w x₁ + wsum w x₂ = x + y + t + t' := by
  obtain ⟨c₁, c₂, cs, R₁, R₂, rfl, rfl, rfl, hE, h₁, h₂⟩ := h
  have hR := TTO.R_eq hE h₁ h₂
  have hwR : ∀ e ∈ R, w ∉ e.1 := fun e he hwe ↦ hw ⟨e, he, hwe⟩
  have hstG : star ((s(w, B), t) ::ₘ (s(w, B), t') ::ₘ (digon A w x y + R)) w =
      (s(w, B), t) ::ₘ (s(w, B), t') ::ₘ (s(A, w), x) ::ₘ (s(A, w), y) ::ₘ 0 := by
    simp only [digon, Multiset.cons_add, zero_add]
    rw [star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_right _ _),
      star_eq_zero_of_forall hwR]
  have hsum := hE.1.star w
  rw [hstG] at hsum
  simp only [List.map_cons, List.sum_cons] at hsum
  obtain ⟨e₁, he₁⟩ := star_pair_of_mem c₁ (by rw [h₁]; exact Multiset.mem_cons_self _ _)
    (Sym2.mem_mk_left w B)
  obtain ⟨e₂, he₂⟩ := star_pair_of_mem c₂ (by rw [h₂]; exact Multiset.mem_cons_self _ _)
    (Sym2.mem_mk_left w B)
  rw [he₁, he₂] at hsum
  have hc4 : e₁ ::ₘ e₂ ::ₘ (cs.map fun c ↦ star c.edges w).sum =
      (s(A, w), x) ::ₘ (s(A, w), y) ::ₘ 0 := by
    have := hsum.symm
    simp only [Multiset.cons_add, zero_add] at this
    rw [Multiset.cons_inj_right, Multiset.cons_swap, Multiset.cons_inj_right] at this
    exact this
  have hS : (cs.map fun c ↦ star c.edges w).sum = 0 := by
    have := congrArg Multiset.card hc4
    simp only [Multiset.card_cons, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.mp (by omega)
  rw [hS] at hc4
  have hfin : ∀ (u v : F₂), star c₁.edges w = (s(w, B), t) ::ₘ (s(A, w), u) ::ₘ 0 →
      star c₂.edges w = (s(w, B), t') ::ₘ (s(A, w), v) ::ₘ 0 →
      (s(A, w), u) ::ₘ (s(A, w), v) ::ₘ R = digon A w x y + R →
      TTO R A B (wsum w c₁.steps) (wsum w c₂.steps) (contr w c₁.steps) (contr w c₂.steps)
        (cs.map SCycle.steps) ∧ wsum w c₁.steps = u + t ∧ wsum w c₂.steps = v + t' := by
    intro u v hs₁ hs₂ hd
    obtain ⟨d₁, R₁', hd₁s, hR₁, hd₁, hp₁, hw₁⟩ := contr_spec c₁ h₁ hs₁ hAB
    obtain ⟨d₂, R₂', hd₂s, hR₂, hd₂, hp₂, hw₂⟩ := contr_spec c₂ h₂ hs₂ hAB
    refine ⟨⟨d₁, d₂, cs, R₁', R₂', hd₁s, hd₂s, rfl, ?_, ?_, ?_⟩, hw₁, hw₂⟩
    · rw [hw₁, hw₂]
      refine isECD_of_two d₁ d₂ cs R₁' R₂' hd₁ hd₂ ?_ (hp₁.trans (hE.2 _ (by simp)))
        (hp₂.trans (hE.2 _ (by simp))) (fun c hc ↦ hE.2 c (by simp [hc]))
      have : (s(A, w), u) ::ₘ (s(A, w), v) ::ₘ R =
          (s(A, w), u) ::ₘ (s(A, w), v) ::ₘ (R₁' + R₂' + (cs.map SCycle.edges).sum) := by
        rw [hd, hR, hR₁, hR₂]; mabel
      exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp this)).symm
    · rw [hw₁]; exact hd₁
    · rw [hw₂]; exact hd₂
  rcases pair_eq_pair hc4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hfin x y he₁ he₂ (by simp only [digon, Multiset.cons_add, zero_add])
    refine ⟨h1, ?_⟩
    rw [h2, h3]; abel
  · obtain ⟨h1, h2, h3⟩ := hfin y x he₁ he₂ (by
      rw [digon, Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.cons_swap])
    refine ⟨h1, ?_⟩
    rw [h2, h3]; abel

/-- **Extending the two tracks along a chain** (the computable form of
`TwoTrack.expand`): the edge `AB` of the first cycle is replaced by the path through the
first edges of the digons, that of the second cycle by the path through the second edges. -/
theorem TTO.expand {R : SGraph α} {A B : α} {t t' : F₂} {x₁ x₂ : List (α × F₂)}
    {rest : List (List (α × F₂))} (h : TTO R A B t t' x₁ x₂ rest)
    (L : List (F₂ × F₂ × α)) (hL : L ≠ []) (hend : chainEnd A L = B)
    (hnd : (A :: chainTail L).Nodup) (hint : ∀ v ∈ (chainTail L).dropLast, ¬ VMem v R)
    (h1 : chainFirst L = t) (h2 : chainSecond L = t') :
    OutECD (chainFrom A L + R) (replEdge A B t (chainSteps A L) x₁ ::
      replEdge A B t' (chainSteps A (chainSwap L)) x₂ :: rest) := by
  obtain ⟨c₁, c₂, cs, R₁, R₂, rfl, rfl, rfl, hE, h₁, h₂⟩ := h
  have hR := TTO.R_eq hE h₁ h₂
  have hlast : B = (chainTail L).getLast (by simpa [chainTail] using hL) := by
    rw [← hend, chainEnd_eq_getLast, List.getLast_cons]
  have hfresh : ∀ (c : SCycle α) (u : F₂) (R' : SGraph α), c.edges = (s(A, B), u) ::ₘ R' →
      R' ≤ R → ∀ v ∈ (chainTail L).dropLast, v ∉ c.verts := by
    intro c u R' hc hle v hv hvc
    obtain ⟨e, he, hve⟩ := c.exists_edge_of_mem_verts hvc
    rw [hc] at he
    rcases Multiset.mem_cons.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact (List.nodup_cons.mp hnd).1 (List.dropLast_subset _ hv)
      · exact List.ne_getLast_of_mem_dropLast (List.nodup_cons.mp hnd).2 _ hv hlast
    · exact hint v hv ⟨e, Multiset.mem_of_le hle he, hve⟩
  have hle₁ : R₁ ≤ R := by rw [hR, add_assoc]; exact Multiset.le_add_right _ _
  have hle₂ : R₂ ≤ R := by
    rw [hR, add_comm R₁, add_assoc]; exact Multiset.le_add_right _ _
  have hP : ∀ L' : List (F₂ × F₂ × α), L' ≠ [] → chainTail L' = chainTail L →
      chainSteps A L' ≠ [] ∧ firstOr (chainSteps A L') B = A ∧
        ((chainSteps A L').map Prod.fst).tail.Nodup ∧
        ((chainSteps A L').map Prod.fst).tail = (chainTail L).dropLast := by
    intro L' hne ht
    have htail : ((chainSteps A L').map Prod.fst).tail = (chainTail L).dropLast := by
      rw [chainSteps_fst, ht]
      obtain ⟨d, L'', h'⟩ := List.exists_cons_of_ne_nil (by simpa [chainTail] using hL :
        chainTail L ≠ [])
      rw [h']; rfl
    refine ⟨?_, firstOr_chainSteps_of_ne A hne B, ?_, htail⟩
    · intro h0; have := congrArg List.length h0
      rw [length_chainSteps] at this
      exact hne (List.eq_nil_of_length_eq_zero this)
    · rw [htail]
      exact (List.nodup_cons.mp hnd).2.sublist (List.dropLast_sublist _)
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hP L hL rfl
  obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := hP (chainSwap L) (by simpa [chainSwap] using hL) (by simp)
  obtain ⟨d₁, hd₁s, hd₁e, hd₁p, -⟩ := replEdge_spec c₁ (by rw [h₁]; exact Multiset.mem_cons_self _ _)
    (chainSteps A L) hP1 hP2 hP3 (by rw [hP4]; exact hfresh c₁ t R₁ h₁ hle₁)
  obtain ⟨d₂, hd₂s, hd₂e, hd₂p, -⟩ := replEdge_spec c₂ (by rw [h₂]; exact Multiset.mem_cons_self _ _)
    (chainSteps A (chainSwap L)) hQ1 hQ2 hQ3 (by rw [hQ4]; exact hfresh c₂ t' R₂ h₂ hle₂)
  refine ⟨d₁ :: d₂ :: cs, by simp [hd₁s, hd₂s], ?_, ?_⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons]
    rw [h₁, Multiset.add_cons] at hd₁e
    rw [h₂, Multiset.add_cons] at hd₂e
    rw [(Multiset.cons_inj_right _).mp hd₁e, (Multiset.cons_inj_right _).mp hd₂e, hR]
    have := chainSteps_edges A L
    rw [hend] at this
    rw [← this]
    abel
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have hp := hE.2 c₁ List.mem_cons_self
      rw [hp, chainSteps_snd_sum, h1] at hd₁p
      linear_combination (norm := f2norm) hd₁p
    rcases List.mem_cons.mp hc with rfl | hc
    · have hp := hE.2 c₂ (by simp)
      rw [hp, chainSteps_snd_sum, chainFirst_chainSwap, h2] at hd₂p
      linear_combination (norm := f2norm) hd₂p
    · exact hE.2 c (by simp [hc])

/-! ### Replacing the new mark by the chain of the path -/

/-- **Replacing the mark of case A of Lemma 2.4** (one digon `AB` of signs `0, 1` if
`par = 1`, two digons `A p B` of signs `0, 1` if `par = 0`) by the chain `L'` of the same
parity: the two cycles through the mark are found (`ofOdd`; for two digons `p` is contracted),
and their paths through the mark are replaced by the two paths through the oriented
chain. -/
def chainRestoreOut (A B p : α) (par : F₂) (L' : List (F₂ × F₂ × α))
    (o : List (List (α × F₂))) : List (List (α × F₂)) :=
  if par = 1 then
    match ofOdd A B 0 o with
    | some (x₁, x₂, rest) =>
      replEdge A B 0 (chainSteps A (orient L' 0)) x₁ ::
        replEdge A B 1 (chainSteps A (chainSwap (orient L' 0))) x₂ :: rest
    | none => o
  else
    match ofOdd A p 0 o with
    | some (x₁, x₂, rest) =>
      replEdge A B (wsum p x₁) (chainSteps A (orient L' (wsum p x₁))) (contr p x₁) ::
        replEdge A B (wsum p x₂) (chainSteps A (chainSwap (orient L' (wsum p x₁))))
          (contr p x₂) :: rest
    | none => o

theorem chain_hyps {A : α} {L' : List (F₂ × F₂ × α)} (hodd : HasOddDigon L') (t₀ : F₂)
    {R : SGraph α} (hnd : (A :: chainTail L').Nodup)
    (hint : ∀ v ∈ (chainTail L').dropLast, ¬ VMem v R) :
    orient L' t₀ ≠ [] ∧ chainEnd A (orient L' t₀) = chainEnd A L' ∧
      (A :: chainTail (orient L' t₀)).Nodup ∧
      (∀ v ∈ (chainTail (orient L' t₀)).dropLast, ¬ VMem v R) ∧
      chainFirst (orient L' t₀) = t₀ ∧
      chainSecond (orient L' t₀) = chainParity L' + t₀ := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := orient_spec L' hodd t₀
  refine ⟨?_, h3 A, by rw [h2]; exact hnd, by rw [h2]; exact hint, h6, ?_⟩
  · intro h
    obtain ⟨d, hd, -⟩ := hodd
    have : chainTail L' = [] := by rw [← h2, h]; rfl
    simp [chainTail] at this
    subst this
    simp at hd
  · have := chainFirst_add_chainSecond (orient L' t₀)
    rw [h4, h6] at this
    rw [← this]
    abel_nf; simp [F₂_two]

/-- **Lemma 2.1 for the mark of one digon** (`par = 1`). -/
theorem chainRestore_one {R : SGraph α} {A B p : α} {L' : List (F₂ × F₂ × α)}
    {o : List (List (α × F₂))} (h : OutECD (chainFrom A [(0, 1, B)] + R) o)
    (hodd : HasOddDigon L') (hnd : (A :: chainTail L').Nodup)
    (hint : ∀ v ∈ (chainTail L').dropLast, ¬ VMem v R) (hend : chainEnd A L' = B)
    (hpar : chainParity L' = 1) :
    OutECD (chainFrom A L' + R) (chainRestoreOut A B p 1 L' o) := by
  have h' : OutECD (digon A B 0 (0 + 1) + R) o := h.congr (by simp)
  obtain ⟨x₁, x₂, rest, hof, hT⟩ := ofOdd_spec h'
  simp only [chainRestoreOut, ite_true, hof]
  obtain ⟨hne, hend', hnd', hint', hf, hs⟩ := chain_hyps hodd 0 hnd hint
  have := TTO.expand hT (orient L' 0) hne (by rw [hend', hend]) hnd' hint' hf
    (by rw [hs, hpar]; rfl)
  refine this.congr ?_
  rw [(orient_spec L' hodd 0).1 A]

/-- **Lemma 2.1 for the mark of two digons** (`par = 0`). -/
theorem chainRestore_two {R : SGraph α} {A B p : α} {L' : List (F₂ × F₂ × α)}
    {o : List (List (α × F₂))} (h : OutECD (chainFrom A [(0, 1, p), (0, 1, B)] + R) o)
    (hp : ¬ VMem p R) (hAB : A ≠ B)
    (hodd : HasOddDigon L') (hnd : (A :: chainTail L').Nodup)
    (hint : ∀ v ∈ (chainTail L').dropLast, ¬ VMem v R) (hend : chainEnd A L' = B)
    (hpar : chainParity L' = 0) :
    OutECD (chainFrom A L' + R) (chainRestoreOut A B p 0 L' o) := by
  have h' : OutECD (digon A p 0 (0 + 1) + (digon B p 0 1 + R)) o :=
    h.congr (by simp [chainFrom, digon_swap B p, add_assoc])
  obtain ⟨x₁, x₂, rest, hof, hT⟩ := ofOdd_spec h'
  simp only [chainRestoreOut, zero_ne_one, ite_false, hof]
  obtain ⟨hT', hsum⟩ := TTO.merge hT.symm hp (Ne.symm hAB)
  have hT'' := hT'.symm
  have ht : wsum p x₂ = wsum p x₁ := by
    have : wsum p x₁ + wsum p x₂ = 0 := by rw [hsum]; decide
    linear_combination (norm := f2norm) this
  obtain ⟨hne, hend', hnd', hint', hf, hs⟩ := chain_hyps hodd (wsum p x₁) hnd hint
  have := TTO.expand hT'' (orient L' (wsum p x₁)) hne (by rw [hend', hend]) hnd' hint' hf
    (by rw [hs, hpar, ht, zero_add])
  refine this.congr ?_
  rw [(orient_spec L' hodd _).1 A]

end GraphPuzzles.EvenCycles.Algo.Supp
