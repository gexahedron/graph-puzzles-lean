module

public import GraphPuzzles.EvenCycles.AlgoStepSupp3

@[expose] public section

/-!
# Step `supp`: Operation II, restoration (case B of Lemma 2.4)

`unsplitOut` is the computable form of `HasECD.unsplit`: of the even-cycle decomposition of
the graph with `Y` identified with `x`, the first cycle through the edge `xa` and the first
other cycle through `x` share the four edges at `x`; the pairing is read off the star of the
first cycle at `x`, and both cycles are re-routed through `Y` (and the digon `xY` added when
the pairing is `{xa, xb}, {xa', xb'}`).
-/

namespace GraphPuzzles.EvenCycles.Algo.Supp

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

/-- The edges at `x` of the cycle with step list `l`. -/
def starL (x : α) (l : List (α × F₂)) : List (SEdge α) :=
  (cycEdges l).filter fun e ↦ decide (x ∈ e.1)

theorem starL_eq (c : SCycle α) (x : α) :
    ((starL x c.steps : List (SEdge α)) : Multiset (SEdge α)) = star c.edges x := by
  simp [starL, star, SCycle.edges]

/-- The two re-routed cycles, by the pairing of the four edges at `x`. -/
def unsplitPair (x Y a b a' b' : α) (α₁ β₁ γ δ c : F₂) (x₁ x₂ : List (α × F₂))
    (o₂ : List (List (α × F₂))) : List (List (α × F₂)) :=
  if ((starL x x₁ : List (SEdge α)) : Multiset (SEdge α)) =
      (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ 0 then
    orientRe x (s(x, a), α₁ + c) [(a, α₁), (x, β₁)] b x₁ ::
      orientRe x (s(x, a'), γ) [(a', γ), (Y, δ)] b' x₂ :: [(x, c), (Y, c)] :: o₂
  else if ((starL x x₁ : List (SEdge α)) : Multiset (SEdge α)) =
      (s(x, a), α₁ + c) ::ₘ (s(x, a'), γ) ::ₘ 0 then
    orientRe x (s(x, a), α₁ + c) [(a, α₁), (x, c), (Y, γ)] a' x₁ ::
      orientRe x (s(x, b), β₁ + c) [(b, β₁), (x, c), (Y, δ)] b' x₂ :: o₂
  else
    orientRe x (s(x, a), α₁ + c) [(a, α₁), (x, c), (Y, δ)] b' x₁ ::
      orientRe x (s(x, b), β₁ + c) [(b, β₁), (x, c), (Y, γ)] a' x₂ :: o₂

/-- **Operation II, restoration**, computably. -/
def unsplitOut (x Y a b a' b' : α) (α₁ β₁ γ δ c : F₂) (o : List (List (α × F₂))) :
    List (List (α × F₂)) :=
  match pick (hasE x a (α₁ + c)) o with
  | some (x₁, o₁) =>
    match pick (hasV x) o₁ with
    | some (x₂, o₂) => unsplitPair x Y a b a' b' α₁ β₁ γ δ c x₁ x₂ o₂
    | none => o
  | none => o

/-- **Operation II, restoration** (the computable form of `HasECD.unsplit`). -/
theorem OutECD.unsplit {R : SGraph α} {x Y a b a' b' : α} {α₁ β₁ γ δ c : F₂}
    {o : List (List (α × F₂))}
    (h : OutECD ((s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
      (s(x, b'), δ) ::ₘ R) o)
    (hxR : ¬ VMem x R) (hYR : ¬ VMem Y R) (hYx : Y ≠ x)
    (hYa : Y ≠ a) (hYb : Y ≠ b) (hYa' : Y ≠ a') (hYb' : Y ≠ b') :
    OutECD ((s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
      (digon x Y c c + R)) (unsplitOut x Y a b a' b' α₁ β₁ γ δ c o) := by
  obtain ⟨cs, rfl, hcs⟩ := h
  have hxR' : ∀ e ∈ R, x ∉ e.1 := fun e he hxe ↦ hxR ⟨e, he, hxe⟩
  have hst : star ((s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
      (s(x, b'), δ) ::ₘ R) x = (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
      (s(x, b'), δ) ::ₘ 0 := by
    rw [star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_eq_zero_of_forall hxR']
  -- the first cycle through `xa`
  obtain ⟨c₀, hc₀, he₀⟩ := hcs.1.exists_mem (Multiset.mem_cons_self _ _)
  obtain ⟨c₁, cs₁, hpk, hc₁E, hperm₁⟩ := pick_cycles_some hc₀ ((hasE_iff c₀ _ _ _).mpr he₀)
  have he₁ := (hasE_iff c₁ _ _ _).mp hc₁E
  obtain ⟨f, hf⟩ := star_pair_of_mem c₁ he₁ (Sym2.mem_mk_left x a)
  have hdec₁ := (IsECD.perm' hcs hperm₁).1
  have hS : f ::ₘ star (cs₁.map SCycle.edges).sum x =
      (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0 := by
    have := hdec₁.star x
    rw [hst] at this
    simp only [List.map_cons, List.sum_cons, hf, ← star_sum_edges] at this
    simp only [Multiset.cons_add, zero_add] at this
    exact ((Multiset.cons_inj_right _).mp this).symm
  have hcard : Multiset.card (star (cs₁.map SCycle.edges).sum x) = 2 := by
    have := congrArg Multiset.card hS
    simp only [Multiset.card_cons, Multiset.card_zero] at this
    omega
  obtain ⟨g, hg⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card
    (star (cs₁.map SCycle.edges).sum x))
  have hgx : x ∈ g.1 := (Multiset.mem_filter.mp hg).2
  obtain ⟨m, hm, hgm⟩ := mem_list_sum.mp (Multiset.mem_of_le (star_le _ _) hg)
  obtain ⟨c₀', hc₀', rfl⟩ := List.mem_map.mp hm
  -- the first other cycle through `x`
  obtain ⟨c₂, cs₂, hpk₂, hc₂V, hperm₂⟩ :=
    pick_cycles_some hc₀' ((hasV_iff c₀' x).mpr (c₀'.verts_mem_of_mem_edges hgm hgx))
  have hxc₂ := (hasV_iff c₂ x).mp hc₂V
  have hperm : cs.Perm (c₁ :: c₂ :: cs₂) := hperm₁.trans (List.Perm.cons _ hperm₂)
  have hS₂ : f ::ₘ star c₂.edges x =
      (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0 := by
    have h1 : star (cs₁.map SCycle.edges).sum x =
        star c₂.edges x + star (cs₂.map SCycle.edges).sum x := by
      rw [(hperm₂.map SCycle.edges).sum_eq]
      simp
    have hc₂card : Multiset.card (star c₂.edges x) = 2 := by
      rw [c₂.card_star_edges, ite_eq_left hxc₂]
    have h2 : Multiset.card (star (cs₂.map SCycle.edges).sum x) = 0 := by
      have := congrArg Multiset.card h1
      rw [Multiset.card_add, hcard, hc₂card] at this
      omega
    rw [← hS, h1, Multiset.card_eq_zero.mp h2, add_zero]
  have hcs' := IsECD.perm' hcs hperm
  have hp : ∀ d ∈ c₁ :: c₂ :: cs₂, d.parity = 0 := hcs'.2
  have hYv : ∀ d ∈ c₁ :: c₂ :: cs₂, Y ∉ d.verts := by
    intro d hd
    refine not_vmem_cycle hcs'.1 hd ?_
    simp only [vmem_cons, Sym2.mem_iff, not_or]
    exact ⟨⟨hYx, hYa⟩, ⟨hYx, hYb⟩, ⟨hYx, hYa'⟩, ⟨hYx, hYb'⟩, hYR⟩
  have hsum : (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ R =
      c₁.edges + c₂.edges + (cs₂.map SCycle.edges).sum := by
    have := hcs'.1
    unfold IsDecomp at this
    rw [← this]
    simp [add_assoc]
  have hout : unsplitOut x Y a b a' b' α₁ β₁ γ δ c (cs.map SCycle.steps) =
      unsplitPair x Y a b a' b' α₁ β₁ γ δ c c₁.steps c₂.steps (cs₂.map SCycle.steps) := by
    simp only [unsplitOut, hpk, hpk₂]
  rw [hout]
  -- the digon `x Y` as a cycle
  let dg : SCycle α :=
    { steps := [(x, c), (Y, c)]
      two_le := by simp
      nodup := by simpa using hYx.symm }
  have hdg : dg.edges = digon x Y c c := by
    simp only [dg, SCycle.edges, cycEdges, pathEdges, firstOr_cons, firstOr_nil, digon]
    rw [Sym2.eq_swap (a := Y)]; rfl
  have hdgp : dg.parity = 0 := by simp [dg, SCycle.parity, F₂_add_self]
  have hfin : ∀ (d₁ d₂ : SCycle α) (extra : List (SCycle α)), d₁.parity = 0 → d₂.parity = 0 →
      (∀ d ∈ extra, d.parity = 0) →
      d₁.edges + d₂.edges + (extra.map SCycle.edges).sum + (s(x, a), α₁ + c) ::ₘ
        (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0 =
        c₁.edges + c₂.edges + (s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ
          (s(Y, b'), δ) ::ₘ digon x Y c c →
      OutECD ((s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
        (digon x Y c c + R))
        (d₁.steps :: d₂.steps :: (extra.map SCycle.steps ++ cs₂.map SCycle.steps)) := by
    intro d₁ d₂ extra hd₁ hd₂ hex heq
    refine ⟨d₁ :: d₂ :: (extra ++ cs₂), by simp, ?_, ?_⟩
    · simp only [IsDecomp, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      apply add_left_cancel (a := (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
        (s(x, b'), δ) ::ₘ (0 : SGraph α))
      have e1 : (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ
          (0 : SGraph α) + ((s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ
            (s(Y, b'), δ) ::ₘ (digon x Y c c + R)) =
          (s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
            digon x Y c c + ((s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
            (s(x, b'), δ) ::ₘ R) := by mabel
      rw [e1, hsum]
      calc (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0 +
            (d₁.edges + (d₂.edges + ((extra.map SCycle.edges).sum +
              (cs₂.map SCycle.edges).sum)))
          = (d₁.edges + d₂.edges + (extra.map SCycle.edges).sum + (s(x, a), α₁ + c) ::ₘ
              (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0) +
              (cs₂.map SCycle.edges).sum := by abel
        _ = _ := by rw [heq]; abel
    · intro d hd
      simp only [List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | rfl | hd | hd
      · exact hd₁
      · exact hd₂
      · exact hex d hd
      · exact hp d (by simp [hd])
  have hSL := starL_eq c₁ x
  unfold unsplitPair
  by_cases h12 : ((starL x c₁.steps : List (SEdge α)) : Multiset (SEdge α)) =
      (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ 0
  · -- one cycle uses both edges `xa, xb`, the other both edges `xa', xb'`
    rw [ite_eq_left h12]
    have h₁ : star c₁.edges x = (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ 0 := hSL ▸ h12
    have h₂ : star c₂.edges x = (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0 := by
      rw [h₁] at hf
      have hfe : (s(x, b), β₁ + c) = f := by simpa using (Multiset.cons_inj_right _).mp hf
      subst hfe
      exact (Multiset.cons_inj_right _).mp hS₂
    obtain ⟨d₁, R₁, hs₁, hc₁, hd₁, hp₁⟩ := orientRe_spec c₁ h₁ [(a, α₁), (x, β₁)] (by simp) rfl
      (by simp) (by simp) (by simp)
    obtain ⟨d₂, R₂, hs₂, hc₂, hd₂, hp₂⟩ := orientRe_spec c₂ h₂ [(a', γ), (Y, δ)] (by simp) rfl
      (by simp) (by simp [hYv c₂ (by simp)]) (by simp)
    rw [← hs₁, ← hs₂]
    refine hfin d₁ d₂ [dg] ?_ ?_ (by simp [hdgp]) ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₁
      rw [hp c₁ (by simp)] at hp₁
      linear_combination (norm := f2norm) hp₁
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₂
      rw [hp c₂ (by simp)] at hp₂
      linear_combination (norm := f2norm) hp₂
    · rw [hc₁, hc₂, hd₁, hd₂]
      simp only [pathEdges, firstOr_cons, firstOr_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hdg]
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := a')]
      mabel
  rw [ite_eq_right h12]
  by_cases h13 : ((starL x c₁.steps : List (SEdge α)) : Multiset (SEdge α)) =
      (s(x, a), α₁ + c) ::ₘ (s(x, a'), γ) ::ₘ 0
  · -- `xa, xa'` on one cycle, `xb, xb'` on the other
    rw [ite_eq_left h13]
    have h₁ : star c₁.edges x = (s(x, a), α₁ + c) ::ₘ (s(x, a'), γ) ::ₘ 0 := hSL ▸ h13
    have h₂ : star c₂.edges x = (s(x, b), β₁ + c) ::ₘ (s(x, b'), δ) ::ₘ 0 := by
      rw [h₁] at hf
      have hfe : (s(x, a'), γ) = f := by simpa using (Multiset.cons_inj_right _).mp hf
      subst hfe
      rw [Multiset.cons_swap (s(x, b), β₁ + c) (s(x, a'), γ)] at hS₂
      exact (Multiset.cons_inj_right _).mp hS₂
    obtain ⟨d₁, R₁, hs₁, hc₁, hd₁, hp₁⟩ := orientRe_spec c₁ h₁ [(a, α₁), (x, c), (Y, γ)]
      (by simp) rfl (by simpa using hYx.symm) (by simp [hYv c₁ (by simp)]) (by simp)
    obtain ⟨d₂, R₂, hs₂, hc₂, hd₂, hp₂⟩ := orientRe_spec c₂ h₂ [(b, β₁), (x, c), (Y, δ)]
      (by simp) rfl (by simpa using hYx.symm) (by simp [hYv c₂ (by simp)]) (by simp)
    rw [← hs₁, ← hs₂]
    refine hfin d₁ d₂ [] ?_ ?_ (by simp) ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₁
      rw [hp c₁ (by simp)] at hp₁
      linear_combination (norm := f2norm) hp₁
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₂
      rw [hp c₂ (by simp)] at hp₂
      linear_combination (norm := f2norm) hp₂
    · rw [hc₁, hc₂, hd₁, hd₂]
      simp only [pathEdges, firstOr_cons, firstOr_nil, digon]
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b)]
      mabel
  · -- `xa, xb'` on one cycle, `xb, xa'` on the other
    rw [ite_eq_right h13]
    have h12' : star c₁.edges x ≠ (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ 0 := hSL ▸ h12
    have h13' : star c₁.edges x ≠ (s(x, a), α₁ + c) ::ₘ (s(x, a'), γ) ::ₘ 0 := hSL ▸ h13
    have hfm : f ∈ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ (0 : SGraph α) := by
      rw [← hS₂]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hfm
    rcases hfm with rfl | rfl | rfl
    · exact absurd hf h12'
    · exact absurd hf h13'
    have h₁ : star c₁.edges x = (s(x, a), α₁ + c) ::ₘ (s(x, b'), δ) ::ₘ 0 := hf
    have h₂ : star c₂.edges x = (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ 0 := by
      rw [Multiset.cons_swap (s(x, a'), γ) (s(x, b'), δ),
        Multiset.cons_swap (s(x, b), β₁ + c) (s(x, b'), δ)] at hS₂
      exact (Multiset.cons_inj_right _).mp hS₂
    obtain ⟨d₁, R₁, hs₁, hc₁, hd₁, hp₁⟩ := orientRe_spec c₁ h₁ [(a, α₁), (x, c), (Y, δ)]
      (by simp) rfl (by simpa using hYx.symm) (by simp [hYv c₁ (by simp)]) (by simp)
    obtain ⟨d₂, R₂, hs₂, hc₂, hd₂, hp₂⟩ := orientRe_spec c₂ h₂ [(b, β₁), (x, c), (Y, γ)]
      (by simp) rfl (by simpa using hYx.symm) (by simp [hYv c₂ (by simp)]) (by simp)
    rw [← hs₁, ← hs₂]
    refine hfin d₁ d₂ [] ?_ ?_ (by simp) ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₁
      rw [hp c₁ (by simp)] at hp₁
      linear_combination (norm := f2norm) hp₁
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₂
      rw [hp c₂ (by simp)] at hp₂
      linear_combination (norm := f2norm) hp₂
    · rw [hc₁, hc₂, hd₁, hd₂]
      simp only [pathEdges, firstOr_cons, firstOr_nil, digon]
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b)]
      mabel

end GraphPuzzles.EvenCycles.Algo.Supp
