module

public import GraphPuzzles.EvenCycles.Chains

@[expose] public section

/-!
# Local reductions at a vertex of degree four

* `IsDecomp.deg_four`: the four edges at a vertex of degree four are shared by two distinct
  cycles of a decomposition, in one of three pairings.
* `HasECD.unsplit`: **Operation II** of LWCY21 (Section 3), in the form used in the proof of
  Lemma 2.4 and in §6, Case 2: an even digon `xY` of sign `c` whose ends have two further
  edges each is deleted and `Y` is identified with `x`, after adding `c` to the signs of the
  two other edges at `x`; an even-cycle decomposition of the result gives one of the original
  graph.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Re-route a cycle whose star at `x` is known. -/
theorem SCycle.reroute_star (c : SCycle α) {x p q : α} {u₁ u₂ : F₂}
    (hst : star c.edges x = (s(x, p), u₁) ::ₘ (s(x, q), u₂) ::ₘ 0)
    (P : List (α × F₂)) (hP : P ≠ []) (ha : firstOr P q = p)
    (hnd : (P.map Prod.fst).tail.Nodup)
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, v ∉ c.verts ∨ v = x)
    (hlen : P.length = 1 → p ≠ q) :
    ∃ (c' : SCycle α) (Rc : SGraph α), c.edges = (s(x, p), u₁) ::ₘ (s(x, q), u₂) ::ₘ Rc ∧
      c'.edges = (pathEdges P q : Multiset _) + Rc ∧
      c'.parity + u₁ + u₂ = (P.map Prod.snd).sum + c.parity := by
  obtain ⟨Rc, hRc, hx⟩ := c.split_star hst
  have hc' : c.edges = (s(p, x), u₁) ::ₘ (s(x, q), u₂) ::ₘ Rc := by
    rw [hRc, Sym2.eq_swap (a := x) (b := p)]
  obtain ⟨c', h1, h2, -⟩ := c.reroute hc' hx P hP ha hnd hfresh hlen
  exact ⟨c', Rc, hRc, h1, h2⟩

/-- **A vertex of degree four** lies on exactly two cycles of a decomposition, which share
its four edges in one of three ways. -/
theorem IsDecomp.deg_four {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs) {x : α}
    {e₁ e₂ e₃ e₄ : SEdge α} (hst : EvenCycles.star H x = e₁ ::ₘ e₂ ::ₘ e₃ ::ₘ e₄ ::ₘ 0) :
    ∃ (c₁ c₂ : SCycle α) (rest : List (SCycle α)), cs.Perm (c₁ :: c₂ :: rest) ∧
      ((EvenCycles.star c₁.edges x = e₁ ::ₘ e₂ ::ₘ 0 ∧ EvenCycles.star c₂.edges x = e₃ ::ₘ e₄ ::ₘ 0) ∨
       (EvenCycles.star c₁.edges x = e₁ ::ₘ e₃ ::ₘ 0 ∧ EvenCycles.star c₂.edges x = e₂ ::ₘ e₄ ::ₘ 0) ∨
       (EvenCycles.star c₁.edges x = e₁ ::ₘ e₄ ::ₘ 0 ∧ EvenCycles.star c₂.edges x = e₂ ::ₘ e₃ ::ₘ 0)) := by
  have he₁H : e₁ ∈ H := by
    have : e₁ ∈ EvenCycles.star H x := by rw [hst]; exact Multiset.mem_cons_self _ _
    exact Multiset.mem_of_le (EvenCycles.star_le _ _) this
  have hx₁ : x ∈ e₁.1 := by
    have : e₁ ∈ EvenCycles.star H x := by rw [hst]; exact Multiset.mem_cons_self _ _
    exact (Multiset.mem_filter.mp this).2
  obtain ⟨c₁, hc₁, he₁⟩ := h.exists_mem he₁H
  obtain ⟨f, hf⟩ := star_pair_of_mem c₁ he₁ hx₁
  obtain ⟨rest₀, hperm₀, hH₀⟩ := h.pick hc₁
  have hdec₀ : IsDecomp ((rest₀.map SCycle.edges).sum) rest₀ := rfl
  have hS : f ::ₘ EvenCycles.star (rest₀.map SCycle.edges).sum x = e₂ ::ₘ e₃ ::ₘ e₄ ::ₘ 0 := by
    have := congrArg (EvenCycles.star · x) hH₀
    simp only [star_add] at this
    rw [hst, hf] at this
    simp only [Multiset.cons_add, zero_add] at this
    exact ((Multiset.cons_inj_right _).mp this).symm
  have hcard : Multiset.card (EvenCycles.star (rest₀.map SCycle.edges).sum x) = 2 := by
    have := congrArg Multiset.card hS
    simp only [Multiset.card_cons, Multiset.card_zero] at this
    omega
  obtain ⟨g, hg⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card
    (EvenCycles.star (rest₀.map SCycle.edges).sum x))
  have hgx : x ∈ g.1 := (Multiset.mem_filter.mp hg).2
  obtain ⟨c₂, hc₂, hgc₂⟩ := hdec₀.exists_mem (Multiset.mem_of_le (EvenCycles.star_le _ _) hg)
  obtain ⟨rest, hperm, hrest⟩ := hdec₀.pick hc₂
  have hc₂card : Multiset.card (EvenCycles.star c₂.edges x) = 2 := by
    rw [c₂.card_star_edges, ite_eq_left (c₂.verts_mem_of_mem_edges hgc₂ hgx)]
  have hS' : EvenCycles.star (rest₀.map SCycle.edges).sum x = EvenCycles.star c₂.edges x := by
    have h1 : EvenCycles.star (rest₀.map SCycle.edges).sum x =
        EvenCycles.star c₂.edges x + EvenCycles.star (rest.map SCycle.edges).sum x := by
      conv_lhs => rw [hrest]
      exact star_add _ _ _
    have h2 : Multiset.card (EvenCycles.star (rest.map SCycle.edges).sum x) = 0 := by
      have := congrArg Multiset.card h1
      rw [Multiset.card_add, hcard, hc₂card] at this
      omega
    rw [h1, Multiset.card_eq_zero.mp h2, add_zero]
  rw [hS'] at hS
  refine ⟨c₁, c₂, rest, hperm₀.trans (List.Perm.cons _ hperm), ?_⟩
  have hfm : f ∈ e₂ ::ₘ e₃ ::ₘ e₄ ::ₘ (0 : SGraph α) := by
    rw [← hS]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hfm
  rcases hfm with rfl | rfl | rfl
  · exact Or.inl ⟨hf, (Multiset.cons_inj_right _).mp hS⟩
  · refine Or.inr (Or.inl ⟨hf, ?_⟩)
    rw [Multiset.cons_swap e₂] at hS
    exact (Multiset.cons_inj_right _).mp hS
  · refine Or.inr (Or.inr ⟨hf, ?_⟩)
    rw [Multiset.cons_swap e₃, Multiset.cons_swap e₂] at hS
    exact (Multiset.cons_inj_right _).mp hS

/-- **Operation II, restoration** (LWCY21, Section 3 and proof of Lemma 3.3; paper, proof of
Lemma 2.4 and §6 Case 2). -/
theorem HasECD.unsplit {R : SGraph α} {x Y a b a' b' : α} {α₁ β₁ γ δ c : F₂}
    (h : HasECD ((s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
      (s(x, b'), δ) ::ₘ R))
    (hxR : ¬ VMem x R) (hYR : ¬ VMem Y R) (hYx : Y ≠ x)
    (_ha : a ≠ x) (_hb : b ≠ x) (_ha' : a' ≠ x) (_hb' : b' ≠ x)
    (hYa : Y ≠ a) (hYb : Y ≠ b) (hYa' : Y ≠ a') (hYb' : Y ≠ b') :
    HasECD ((s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
      (digon x Y c c + R)) := by
  obtain ⟨cs, hcs⟩ := h
  have hxR' : ∀ e ∈ R, x ∉ e.1 := fun e he hxe ↦ hxR ⟨e, he, hxe⟩
  have hst : star ((s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
      (s(x, b'), δ) ::ₘ R) x = (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
      (s(x, b'), δ) ::ₘ 0 := by
    rw [star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_eq_zero_of_forall hxR']
  obtain ⟨c₁, c₂, rest, hperm, hcases⟩ := hcs.1.deg_four hst
  have hmem : ∀ c ∈ c₁ :: c₂ :: rest, c ∈ cs := fun c hc ↦ hperm.symm.subset hc
  have hp : ∀ c ∈ c₁ :: c₂ :: rest, c.parity = 0 := fun c hc ↦ hcs.2 c (hmem c hc)
  have hYv : ∀ c ∈ c₁ :: c₂ :: rest, Y ∉ c.verts := by
    intro c hc
    refine not_vmem_cycle hcs.1 (hmem c hc) ?_
    simp only [vmem_cons, Sym2.mem_iff, not_or]
    exact ⟨⟨hYx, hYa⟩, ⟨hYx, hYb⟩, ⟨hYx, hYa'⟩, ⟨hYx, hYb'⟩, hYR⟩
  have hsum : (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ R =
      c₁.edges + c₂.edges + (rest.map SCycle.edges).sum := by
    have := hcs.1
    unfold IsDecomp at this
    rw [← this, (hperm.map SCycle.edges).sum_eq]
    simp [add_assoc]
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
      HasECD ((s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
        (digon x Y c c + R)) := by
    intro d₁ d₂ extra hd₁ hd₂ hex heq
    refine ⟨d₁ :: d₂ :: (extra ++ rest), ?_, ?_⟩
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
      have e2 := heq
      calc (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0 +
            (d₁.edges + (d₂.edges + ((extra.map SCycle.edges).sum +
              (rest.map SCycle.edges).sum)))
          = (d₁.edges + d₂.edges + (extra.map SCycle.edges).sum + (s(x, a), α₁ + c) ::ₘ
              (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0) +
              (rest.map SCycle.edges).sum := by abel
        _ = _ := by rw [e2]; abel
    · intro d hd
      simp only [List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | rfl | hd | hd
      · exact hd₁
      · exact hd₂
      · exact hex d hd
      · exact hp d (by simp [hd])
  rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · -- one cycle uses both edges `xa, xb`, the other both edges `xa', xb'`
    obtain ⟨d₁, R₁, hc₁, hd₁, hp₁⟩ := c₁.reroute_star h₁ [(a, α₁), (x, β₁)] (by simp) rfl
      (by simp) (by simp) (by simp)
    obtain ⟨d₂, R₂, hc₂, hd₂, hp₂⟩ := c₂.reroute_star h₂ [(a', γ), (Y, δ)] (by simp) rfl
      (by simp) (by simp [hYv c₂ (by simp)]) (by simp)
    refine hfin d₁ d₂ [dg] ?_ ?_ (by simp [hdgp]) ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₁
      rw [hp (c₁) (by simp)] at hp₁
      linear_combination (norm := f2norm) hp₁
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₂
      rw [hp (c₂) (by simp)] at hp₂
      linear_combination (norm := f2norm) hp₂
    · rw [hc₁, hc₂, hd₁, hd₂]
      simp only [pathEdges, firstOr_cons, firstOr_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hdg]
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := a')]
      mabel
  · -- `xa, xa'` on one cycle, `xb, xb'` on the other
    obtain ⟨d₁, R₁, hc₁, hd₁, hp₁⟩ := c₁.reroute_star h₁ [(a, α₁), (x, c), (Y, γ)] (by simp) rfl
      (by simpa using hYx.symm) (by simp [hYv c₁ (by simp)]) (by simp)
    obtain ⟨d₂, R₂, hc₂, hd₂, hp₂⟩ := c₂.reroute_star h₂ [(b, β₁), (x, c), (Y, δ)] (by simp) rfl
      (by simpa using hYx.symm) (by simp [hYv c₂ (by simp)]) (by simp)
    refine hfin d₁ d₂ [] ?_ ?_ (by simp) ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₁
      rw [hp (c₁) (by simp)] at hp₁
      linear_combination (norm := f2norm) hp₁
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₂
      rw [hp (c₂) (by simp)] at hp₂
      linear_combination (norm := f2norm) hp₂
    · rw [hc₁, hc₂, hd₁, hd₂]
      simp only [pathEdges, firstOr_cons, firstOr_nil, digon]
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b)]
      mabel
  · -- `xa, xb'` on one cycle, `xb, xa'` on the other
    obtain ⟨d₁, R₁, hc₁, hd₁, hp₁⟩ := c₁.reroute_star h₁ [(a, α₁), (x, c), (Y, δ)] (by simp) rfl
      (by simpa using hYx.symm) (by simp [hYv c₁ (by simp)]) (by simp)
    obtain ⟨d₂, R₂, hc₂, hd₂, hp₂⟩ := c₂.reroute_star h₂ [(b, β₁), (x, c), (Y, γ)] (by simp) rfl
      (by simpa using hYx.symm) (by simp [hYv c₂ (by simp)]) (by simp)
    refine hfin d₁ d₂ [] ?_ ?_ (by simp) ?_
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₁
      rw [hp (c₁) (by simp)] at hp₁
      linear_combination (norm := f2norm) hp₁
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₂
      rw [hp (c₂) (by simp)] at hp₂
      linear_combination (norm := f2norm) hp₂
    · rw [hc₁, hc₂, hd₁, hd₂]
      simp only [pathEdges, firstOr_cons, firstOr_nil, digon]
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b)]
      mabel

end GraphPuzzles.EvenCycles
