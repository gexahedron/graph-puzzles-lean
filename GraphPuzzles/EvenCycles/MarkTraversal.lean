module

public import GraphPuzzles.EvenCycles.General

@[expose] public section

/-!
# Lemma 2.1 (`lem:mark-traversal`) in the paper's form

Let `(H, σ)` be a signed marked line graph over `(S, M)` and let `e = uv ∈ M` have mark `D`
(a chain of `k_e` odd digons) of parity `s = k_e mod 2`.

* (i) In **every** even-cycle decomposition `𝒞` of `(H, σ)`, the edges of `D` are partitioned
  between two distinct cycles `C₁, C₂ ∈ 𝒞`, whose intersections with `D` are edge-disjoint
  `(u,e)`–`(v,e)` paths `Q₁, Q₂` with `σ(Q₁) + σ(Q₂) = s` (`chain_traversal`, and over the
  frame model `Pres.mark_traversal`).
* (ii) For every pair `(s₁, s₂)` with `s₁ + s₂ = s`, the mark `D` is the union of two
  edge-disjoint `(u,e)`–`(v,e)` paths of parities `s₁` and `s₂` (`chain_paths`,
  `Pres.mark_paths`).

A path from `A` to `B` is given by its step list `Q` (`IsPath Q A B`: the steps `(x, t)` list
the vertices `x` of the path other than `B`, starting with `A`, and the sign `t` of the edge
from `x` to the next vertex); its edges are `pathEdges Q B` and its parity is `pathParity Q`.
"`C₁` and `C₂` are distinct members of `𝒞`" is `cs.Perm (c₁ :: c₂ :: rest)`. "The intersection
of `C_i` with `D` is `Q_i`" is `c_i.edges = pathEdges Q_i B + R_i` together with
`R = R₁ + R₂ + ∑ rest`, where `H = D + R`: the cycles other than `C₁, C₂` and the parts `R_i`
lie in `R`.

The proof of (i) is the paper's: the first digon is odd, so its two edges lie on distinct
cycles; at an internal vertex `w_j` the four edges are those of `D_j` and `D_{j+1}`, so each of
the two cycles leaves `w_j` along an edge of `D_{j+1}`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

variable {α : Type*}

/-- `Q` is the step list of a path from `A` to `B`: it is nonempty, starts at `A`, and the
vertices of its steps together with `B` are distinct. -/
def IsPath (Q : List (α × F₂)) (A B : α) : Prop :=
  Q ≠ [] ∧ firstOr Q B = A ∧ (Q.map Prod.fst ++ [B]).Nodup

/-- The parity `σ(Q)` of a path: the sum of the signs of its edges. -/
def pathParity (Q : List (α × F₂)) : F₂ := (Q.map Prod.snd).sum

@[simp] theorem pathParity_cons (p : α × F₂) (Q : List (α × F₂)) :
    pathParity (p :: Q) = p.2 + pathParity Q := by simp [pathParity]

theorem sgn_pathEdges (Q : List (α × F₂)) (B : α) :
    sgn (pathEdges Q B : SGraph α) = pathParity Q := by
  simp only [sgn, Multiset.map_coe, Multiset.sum_coe, pathParity, map_snd_pathEdges]

theorem chainTail_ne_nil {L : List (F₂ × F₂ × α)} (h : L ≠ []) : chainTail L ≠ [] := by
  simpa [chainTail] using h

/-- The vertices of a chain, the last one written separately. -/
theorem dropLast_append_chainEnd (A : α) (L : List (F₂ × F₂ × α)) :
    (A :: chainTail L).dropLast ++ [chainEnd A L] = A :: chainTail L := by
  rw [chainEnd_eq_getLast]
  exact List.dropLast_append_getLast _

/-- A step list through the vertices of a chain is a path from its first to its last vertex. -/
theorem isPath_of_fst {Q : List (α × F₂)} {A : α} {L : List (F₂ × F₂ × α)} (hL : L ≠ [])
    (hnd : (A :: chainTail L).Nodup) (hQ : Q.map Prod.fst = (A :: chainTail L).dropLast) :
    IsPath Q A (chainEnd A L) := by
  have ht := chainTail_ne_nil hL
  rw [List.dropLast_cons_of_ne_nil ht] at hQ
  cases Q with
  | nil => simp at hQ
  | cons q Q' =>
    simp only [List.map_cons, List.cons.injEq] at hQ
    refine ⟨List.cons_ne_nil _ _, by simp [hQ.1], ?_⟩
    have : (q :: Q').map Prod.fst = (A :: chainTail L).dropLast := by
      rw [List.dropLast_cons_of_ne_nil ht, List.map_cons, hQ.1, hQ.2]
    rw [this, dropLast_append_chainEnd]
    exact hnd

/-- The parity of a mark of `k` odd digons is `k mod 2`. -/
theorem chainParity_of_odd : ∀ {L : List (F₂ × F₂ × α)}, (∀ d ∈ L, d.1 + d.2.1 = 1) →
    chainParity L = (L.length : F₂)
  | [], _ => by simp
  | (s, t, w) :: L, h => by
    rw [chainParity_cons, h _ List.mem_cons_self,
      chainParity_of_odd (fun d hd ↦ h d (List.mem_cons_of_mem _ hd)), List.length_cons,
      Nat.cast_succ]
    ring

theorem hasOddDigon_of_odd {L : List (F₂ × F₂ × α)} (hL : L ≠ [])
    (h : ∀ d ∈ L, d.1 + d.2.1 = 1) : HasOddDigon L := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hL
  refine ⟨d, hd, fun heq ↦ ?_⟩
  have h1 := h d hd
  rw [heq] at h1
  revert h1
  generalize d.2.1 = a
  revert a
  decide

/-! ### Lemma 2.1(i): every decomposition traverses a mark along two paths -/

variable [DecidableEq α]

/-! ### Lemma 2.1(ii): the two paths of a mark -/

/-- **Lemma 2.1(ii)** for a chain of digons containing an odd digon: for all `s₁ + s₂` equal to
the parity of the chain, the chain is the union of two paths from its first to its last
vertex, of parities `s₁` and `s₂`. -/
theorem chain_paths {L : List (F₂ × F₂ × α)} {A : α} (hodd : HasOddDigon L)
    (hnd : (A :: chainTail L).Nodup) (s₁ s₂ : F₂) (hs : s₁ + s₂ = chainParity L) :
    ∃ Q₁ Q₂ : List (α × F₂), IsPath Q₁ A (chainEnd A L) ∧ IsPath Q₂ A (chainEnd A L) ∧
      (pathEdges Q₁ (chainEnd A L) : SGraph α) + pathEdges Q₂ (chainEnd A L) = chainFrom A L ∧
      pathParity Q₁ = s₁ ∧ pathParity Q₂ = s₂ := by
  obtain ⟨L₀, h1, h2, h3, h4, h5, h6⟩ := exists_orient L hodd s₁
  have hL₀ : L₀ ≠ [] := by
    obtain ⟨d, hd, -⟩ := h5
    exact List.ne_nil_of_mem hd
  have hnd₀ : (A :: chainTail L₀).Nodup := by rw [h2]; exact hnd
  have hsec : chainSecond L₀ = s₂ := by
    have := chainFirst_add_chainSecond L₀
    rw [h4, h6, ← hs] at this
    linear_combination (norm := f2norm) this
  refine ⟨chainSteps A L₀, chainSteps A (chainSwap L₀), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h3]
    exact isPath_of_fst hL₀ hnd₀ (chainSteps_fst A L₀)
  · rw [← h3, ← chainEnd_chainSwap]
    refine isPath_of_fst (by simpa [chainSwap] using hL₀) (by simpa using hnd₀) ?_
    exact chainSteps_fst A _
  · have := chainSteps_edges A L₀
    rw [h3, h1] at this
    exact this
  · simp only [pathParity, chainSteps_snd_sum, h6]
  · simp only [pathParity, chainSteps_snd_sum, chainFirst_chainSwap, hsec]

theorem star_digon_left (x y : α) (s t : F₂) : star (digon x y s t) x = digon x y s t := by
  simp only [digon]
  rw [star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
    star_zero]

theorem star_digon_right (x y : α) (s t : F₂) : star (digon x y s t) y = digon x y s t := by
  simp only [digon]
  rw [star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_right _ _),
    star_zero]

theorem star_eq_zero_of_not_vmem {R : SGraph α} {x : α} (h : ¬ VMem x R) : star R x = 0 :=
  star_eq_zero_of_forall fun e he hx ↦ h ⟨e, he, hx⟩

/-- Cancelling two edges. -/
theorem cancel_two {x y : SEdge α} {E₁ E₂ S R : SGraph α}
    (h : x ::ₘ E₁ + y ::ₘ E₂ + S = x ::ₘ y ::ₘ 0 + R) : R = E₁ + E₂ + S := by
  have h' : (x ::ₘ y ::ₘ 0) + (E₁ + E₂ + S) = (x ::ₘ y ::ₘ 0) + R := by
    rw [← h]; mabel
  exact (add_left_cancel h').symm

/-- The induction along the chain in the proof of Lemma 2.1(i): if the two edges of the first
digon lie on the distinct cycles `c₁` and `c₂`, then `c₁` and `c₂` contain one edge of every
digon, and no other cycle meets the chain. -/
theorem traverse_aux (c₁ c₂ : SCycle α) (rest : List (SCycle α)) :
    ∀ (L : List (F₂ × F₂ × α)) (A : α) (R : SGraph α), L ≠ [] →
    c₁.edges + c₂.edges + (rest.map SCycle.edges).sum = chainFrom A L + R →
    (A :: chainTail L).Nodup → (∀ v ∈ (chainTail L).dropLast, ¬ VMem v R) →
    (∀ s t w L', L = (s, t, w) :: L' →
      ((s(A, w), s) ∈ c₁.edges ∧ (s(A, w), t) ∈ c₂.edges) ∨
        ((s(A, w), t) ∈ c₁.edges ∧ (s(A, w), s) ∈ c₂.edges)) →
    ∃ (Q₁ Q₂ : List (α × F₂)) (R₁ R₂ : SGraph α),
      Q₁.map Prod.fst = (A :: chainTail L).dropLast ∧
      Q₂.map Prod.fst = (A :: chainTail L).dropLast ∧
      (pathEdges Q₁ (chainEnd A L) : SGraph α) + pathEdges Q₂ (chainEnd A L) = chainFrom A L ∧
      c₁.edges = pathEdges Q₁ (chainEnd A L) + R₁ ∧
      c₂.edges = pathEdges Q₂ (chainEnd A L) + R₂ ∧
      R = R₁ + R₂ + (rest.map SCycle.edges).sum ∧
      pathParity Q₁ + pathParity Q₂ = chainParity L
  | [], _, _, h, _, _, _, _ => absurd rfl h
  | (s, t, w) :: L', A, R, _, hsum, hnd, hint, hhead => by
    obtain ⟨a, b, hdig, hab, ha, hb⟩ : ∃ a b : F₂, digon A w a b = digon A w s t ∧
        a + b = s + t ∧ (s(A, w), a) ∈ c₁.edges ∧ (s(A, w), b) ∈ c₂.edges := by
      rcases hhead s t w L' rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨s, t, rfl, rfl, h1, h2⟩
      · exact ⟨t, s, digon_comm _ _ _ _, add_comm _ _, h1, h2⟩
    have hnd' := hnd
    simp only [chainTail_cons, List.nodup_cons, List.mem_cons, not_or] at hnd'
    obtain ⟨⟨hAw, hAL⟩, hwL, hL⟩ := hnd'
    rw [chainFrom_cons, ← hdig] at hsum
    have hpar : chainParity ((s, t, w) :: L') = a + b + chainParity L' := by
      rw [chainParity_cons, hab]
    cases L' with
    | nil =>
      simp only [chainFrom_nil, add_zero] at hsum
      have h1 := Multiset.cons_erase ha
      have h2 := Multiset.cons_erase hb
      refine ⟨[(A, a)], [(A, b)], c₁.edges.erase (s(A, w), a), c₂.edges.erase (s(A, w), b),
        by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [chainEnd_cons, chainEnd_nil, pathEdges_cons, firstOr_nil, pathEdges_nil]
        rw [chainFrom_cons, chainFrom_nil, add_zero, ← hdig, digon]
        mabel
      · simp only [chainEnd_cons, chainEnd_nil, pathEdges_cons, firstOr_nil, pathEdges_nil]
        exact h1.symm.trans (by mabel)
      · simp only [chainEnd_cons, chainEnd_nil, pathEdges_cons, firstOr_nil, pathEdges_nil]
        exact h2.symm.trans (by mabel)
      · rw [← h1, ← h2] at hsum
        exact cancel_two (by rw [hsum]; rfl)
      · simp [pathParity, hpar]
    | cons d L'' =>
      obtain ⟨s', t', w'⟩ := d
      simp only [chainTail_cons, List.mem_cons, not_or] at hwL hAL
      have hwR : ¬ VMem w R := hint w (by simp [chainTail_cons])
      have hwL'' : ¬ VMem w (chainFrom w' L'') := by
        intro h
        rcases vmem_chainFrom h with h | h
        · exact hwL.1 h
        · exact hwL.2 h
      -- the star of the graph at `w`
      have hstH : star (digon A w a b + chainFrom w ((s', t', w') :: L'') + R) w =
          digon A w a b + digon w w' s' t' := by
        rw [chainFrom_cons, star_add, star_add, star_add, star_digon_right, star_digon_left,
          star_eq_zero_of_not_vmem hwL'', star_eq_zero_of_not_vmem hwR]
        simp
      have hst := congrArg (star · w) hsum
      rw [hstH, star_add, star_add, star_sum_edges] at hst
      obtain ⟨x, hx⟩ := star_pair_of_mem c₁ ha (Sym2.mem_mk_right A w)
      obtain ⟨y, hy⟩ := star_pair_of_mem c₂ hb (Sym2.mem_mk_right A w)
      rw [hx, hy] at hst
      have hS : (rest.map fun c ↦ star c.edges w).sum = 0 := by
        have := congrArg Multiset.card hst
        simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero, digon] at this
        exact Multiset.card_eq_zero.mp (by omega)
      rw [hS, add_zero] at hst
      have hxy : x ::ₘ y ::ₘ (0 : SGraph α) = (s(w, w'), s') ::ₘ (s(w, w'), t') ::ₘ 0 := by
        have h' : ((s(A, w), a) ::ₘ (s(A, w), b) ::ₘ 0) + (x ::ₘ y ::ₘ 0) =
            ((s(A, w), a) ::ₘ (s(A, w), b) ::ₘ 0) +
              ((s(w, w'), s') ::ₘ (s(w, w'), t') ::ₘ 0) := by
          have := hst
          simp only [digon] at this
          rw [← this]; mabel
        exact add_left_cancel h'
      have hxc : x ∈ c₁.edges :=
        Multiset.mem_of_le (star_le _ _) (by rw [hx]; simp)
      have hyc : y ∈ c₂.edges :=
        Multiset.mem_of_le (star_le _ _) (by rw [hy]; simp)
      have hhead' : ∀ s₀ t₀ w₀ L₀, (s', t', w') :: L'' = (s₀, t₀, w₀) :: L₀ →
          ((s(w, w₀), s₀) ∈ c₁.edges ∧ (s(w, w₀), t₀) ∈ c₂.edges) ∨
            ((s(w, w₀), t₀) ∈ c₁.edges ∧ (s(w, w₀), s₀) ∈ c₂.edges) := by
        intro s₀ t₀ w₀ L₀ heq
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq
        rcases pair_eq_pair hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hxc, hyc⟩
        · exact Or.inr ⟨hxc, hyc⟩
      have hsum' : c₁.edges + c₂.edges + (rest.map SCycle.edges).sum =
          chainFrom w ((s', t', w') :: L'') + (digon A w a b + R) := by
        rw [hsum]; abel
      have hnd'' : (w :: chainTail ((s', t', w') :: L'')).Nodup := by
        simp only [chainTail_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨hwL, by simpa using hL⟩
      have hint'' : ∀ v ∈ (chainTail ((s', t', w') :: L'')).dropLast,
          ¬ VMem v (digon A w a b + R) := by
        intro v hv
        have hv' : v ∈ chainTail ((s', t', w') :: L'') := List.mem_of_mem_dropLast hv
        simp only [chainTail_cons, List.mem_cons] at hv'
        rw [vmem_add]
        rintro (h | h)
        · rcases vmem_digon h with rfl | rfl
          · rcases hv' with h' | h'
            · exact hAL.1 h'
            · exact hAL.2 h'
          · rcases hv' with h' | h'
            · exact hwL.1 h'
            · exact hwL.2 h'
        · refine hint v ?_ h
          simp only [chainTail_cons, dropLast_cons_cons] at hv ⊢
          exact List.mem_cons_of_mem _ hv
      obtain ⟨Q₁, Q₂, R₁, R₂, hQ₁, hQ₂, hpart, hc₁, hc₂, hR, hpp⟩ :=
        traverse_aux c₁ c₂ rest ((s', t', w') :: L'') w (digon A w a b + R)
          (List.cons_ne_nil _ _) hsum' hnd'' hint'' hhead'
      set B := chainEnd w ((s', t', w') :: L'') with hB
      -- the edges at `A` are not on the rest of the chain
      have hnotA : ∀ u : F₂, (s(A, w), u) ∉ (chainFrom w ((s', t', w') :: L'')) := by
        intro u hu
        rcases vmem_chainFrom ⟨_, hu, Sym2.mem_mk_left A w⟩ with h | h
        · exact hAw h
        · simp only [chainTail_cons, List.mem_cons] at h
          rcases h with h | h
          · exact hAL.1 h
          · exact hAL.2 h
      have hmem₁ : (s(A, w), a) ∈ R₁ := by
        rw [hc₁] at ha
        rcases Multiset.mem_add.mp ha with h | h
        · exact absurd (by rw [← hpart]; exact Multiset.mem_add.mpr (Or.inl h)) (hnotA a)
        · exact h
      have hmem₂ : (s(A, w), b) ∈ R₂ := by
        rw [hc₂] at hb
        rcases Multiset.mem_add.mp hb with h | h
        · exact absurd (by rw [← hpart]; exact Multiset.mem_add.mpr (Or.inr h)) (hnotA b)
        · exact h
      obtain ⟨R₁', rfl⟩ := Multiset.exists_cons_of_mem hmem₁
      obtain ⟨R₂', rfl⟩ := Multiset.exists_cons_of_mem hmem₂
      have hf : ∀ Q : List (α × F₂),
          Q.map Prod.fst = (w :: chainTail ((s', t', w') :: L'')).dropLast → firstOr Q B = w := by
        intro Q hQ
        rw [List.dropLast_cons_of_ne_nil (by simp)] at hQ
        cases Q with
        | nil => simp at hQ
        | cons q Q' =>
          simp only [List.map_cons, List.cons.injEq] at hQ
          exact hQ.1
      have hpe₁ : pathEdges ((A, a) :: Q₁) B = (s(A, w), a) :: pathEdges Q₁ B := by
        rw [pathEdges_cons, hf Q₁ hQ₁]
      have hpe₂ : pathEdges ((A, b) :: Q₂) B = (s(A, w), b) :: pathEdges Q₂ B := by
        rw [pathEdges_cons, hf Q₂ hQ₂]
      refine ⟨(A, a) :: Q₁, (A, b) :: Q₂, R₁', R₂', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, hQ₁]; simp only [chainTail_cons, dropLast_cons_cons]
      · rw [List.map_cons, hQ₂]; simp only [chainTail_cons, dropLast_cons_cons]
      · rw [chainEnd_cons, ← hB, hpe₁, hpe₂, chainFrom_cons, ← hdig, ← hpart, digon]
        mabel
      · rw [chainEnd_cons, ← hB, hpe₁, hc₁]; mabel
      · rw [chainEnd_cons, ← hB, hpe₂, hc₂]; mabel
      · exact cancel_two (by rw [← hR]; rfl)
      · rw [pathParity_cons, pathParity_cons, hpar]
        simp only
        linear_combination (norm := f2norm) hpp

/-- **Lemma 2.1(i)** for a chain of odd digons attached to a graph `R` at its two ends: in every
even-cycle decomposition `cs` of `chainFrom A L + R`, two distinct cycles `c₁, c₂` of `cs` meet
the chain, along two edge-disjoint paths `Q₁, Q₂` from `A` to the last vertex `B` that
partition the chain and whose parities add up to the parity of the chain; the other cycles and
the rest of `c₁, c₂` lie in `R`. -/
theorem chain_traversal {L : List (F₂ × F₂ × α)} {A : α} {R : SGraph α} {cs : List (SCycle α)}
    (hcs : IsECD (chainFrom A L + R) cs) (hL : L ≠ []) (hodd : ∀ d ∈ L, d.1 + d.2.1 = 1)
    (hnd : (A :: chainTail L).Nodup) (hint : ∀ v ∈ (chainTail L).dropLast, ¬ VMem v R) :
    ∃ (c₁ c₂ : SCycle α) (rest : List (SCycle α)), cs.Perm (c₁ :: c₂ :: rest) ∧
    ∃ (Q₁ Q₂ : List (α × F₂)) (R₁ R₂ : SGraph α),
      IsPath Q₁ A (chainEnd A L) ∧ IsPath Q₂ A (chainEnd A L) ∧
      (pathEdges Q₁ (chainEnd A L) : SGraph α) + pathEdges Q₂ (chainEnd A L) = chainFrom A L ∧
      c₁.edges = pathEdges Q₁ (chainEnd A L) + R₁ ∧
      c₂.edges = pathEdges Q₂ (chainEnd A L) + R₂ ∧
      R = R₁ + R₂ + (rest.map SCycle.edges).sum ∧
      pathParity Q₁ + pathParity Q₂ = chainParity L := by
  obtain ⟨⟨s, t, w⟩, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  have hst : s + t = 1 := hodd _ List.mem_cons_self
  have hne : ((s(A, w), s) : SEdge α) ≠ (s(A, w), t) := by
    intro h
    have : s = t := (Prod.mk.inj h).2
    rw [this, F₂_add_self] at hst
    exact zero_ne_one hst
  have hmem : (s(A, w), s) ∈ chainFrom A ((s, t, w) :: L') + R := by simp [digon]
  obtain ⟨c₁, hc₁, he₁⟩ := hcs.1.exists_mem hmem
  have hnot : (s(A, w), t) ∉ c₁.edges := by
    intro he₂
    have hle : (s(A, w), s) ::ₘ (s(A, w), t) ::ₘ 0 ≤ c₁.edges := by
      refine (Multiset.le_iff_subset (by simp [hne])).mpr ?_
      intro z hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl
      · exact he₁
      · exact he₂
    have := (c₁.eq_digon_of_two_parallel hle).2
    rw [hcs.2 c₁ hc₁, hst] at this
    exact zero_ne_one this
  obtain ⟨rest, hperm, hH⟩ := hcs.1.pick hc₁
  have hmem₂ : (s(A, w), t) ∈ (rest.map SCycle.edges).sum := by
    have : (s(A, w), t) ∈ chainFrom A ((s, t, w) :: L') + R := by simp [digon]
    rw [hH] at this
    rcases Multiset.mem_add.mp this with h | h
    · exact absurd h hnot
    · exact h
  obtain ⟨m, hm, hem⟩ := mem_list_sum.mp hmem₂
  obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hm
  obtain ⟨rest', hperm', hH'⟩ := hcs.1.pick₂ hperm hc₂
  refine ⟨c₁, c₂, rest', hperm', ?_⟩
  obtain ⟨Q₁, Q₂, R₁, R₂, hQ₁, hQ₂, hpart, h₁, h₂, hR, hpp⟩ :=
    traverse_aux c₁ c₂ rest' _ A R hL hH'.symm hnd hint (by
      intro s₀ t₀ w₀ L₀ heq
      simp only [List.cons.injEq, Prod.mk.injEq] at heq
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq
      exact Or.inl ⟨he₁, hem⟩)
  exact ⟨Q₁, Q₂, R₁, R₂, isPath_of_fst hL hnd hQ₁, isPath_of_fst hL hnd hQ₂, hpart, h₁, h₂,
    hR, hpp⟩

/-! ### Over the frame model: the mark on a marked edge of a signed marked line graph -/

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N]
variable {F : Frame V} {P : Pres V N} {ch : F.EK → List (F₂ × F₂ × N)}

/-- `H` is the mark on `e` plus the rest. -/
theorem HG_split_mark (e : F.EK) :
    HG F P ch = chainFrom (P.ν e.1) (gch F ch e) + (∑ w : F.VK, tri P w.1 +
      ∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1) (gch F ch e')) := by
  rw [HG, ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  abel

/-- The vertices of the rest of `H`: incidence vertices, and vertices of the other marks. -/
theorem vmem_HG_rest (e : F.EK) {v : N}
    (h : VMem v (∑ w : F.VK, tri P w.1 +
      ∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1) (gch F ch e'))) :
    (∃ d : Dart V, d.1 ∈ F.vs ∧ v = P.ν d) ∨
      ∃ e' : F.EK, e' ≠ e ∧ F.mkd e'.1 = true ∧ v ∈ chainTail (ch e') := by
  rcases vmem_add.mp h with h | h
  · obtain ⟨w, -, hw⟩ := vmem_finset_sum h
    obtain ⟨i, rfl⟩ := vmem_tri hw
    exact Or.inl ⟨(w.1, i), w.2, rfl⟩
  · obtain ⟨e', he', hv⟩ := vmem_finset_sum h
    have hne : e' ≠ e := (Finset.mem_erase.mp he').1
    rcases vmem_chainFrom hv with rfl | hv
    · exact Or.inl ⟨e'.1, e'.2.1, rfl⟩
    · by_cases hm : F.mkd e'.1 = true
      · simp only [gch, hm, ite_true] at hv
        exact Or.inr ⟨e', hne, hm, hv⟩
      · simp [gch, hm] at hv

/-- A marked edge is not dangling, so its two incidence vertices are distinct. -/
theorem ν_ne_of_mkd (hG : GWF F P ch) (e : F.EK) (hm : F.mkd e.1 = true) :
    P.ν e.1 ≠ P.ν (F.mate e.1) := by
  intro h
  rcases (hG.ν_eq e.1 (F.mate e.1) e.2.1 (F.mate_vs _ e.2.1)).mp h with h | ⟨-, -, h⟩
  · exact F.mkd_dangling _ hm h.symm
  · rw [hm] at h; exact Bool.noConfusion h

theorem nodup_mark (hG : GWF F P ch) (e : F.EK) (hm : F.mkd e.1 = true) :
    (P.ν e.1 :: chainTail (ch e)).Nodup := by
  refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hG.nodup e hm⟩
  rcases mem_chainTail_cases (x := P.ν e.1) hmem with h1 | h1
  · exact hG.new_ne e hm _ h1 e.1 e.2.1 rfl
  · rw [hG.chain_end e hm] at h1
    exact ν_ne_of_mkd hG e hm h1

theorem internal_mark (hG : GWF F P ch) (e : F.EK) (hm : F.mkd e.1 = true) :
    ∀ v ∈ (chainTail (ch e)).dropLast, ¬ VMem v (∑ w : F.VK, tri P w.1 +
      ∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1) (gch F ch e')) := by
  intro v hv hvR
  rcases vmem_HG_rest e hvR with ⟨d, hd, rfl⟩ | ⟨e', hne, hm', hv'⟩
  · exact hG.new_ne e hm _ hv d hd rfl
  · exact hG.new_disj e e' hm hm' hne.symm _ hv hv'

/-- **Lemma 2.1(i)** (`lem:mark-traversal`), over the frame model. Let `(H, σ) = HG F P ch` be a
signed marked line graph over a frame `S` (vertices of degree `2` or `3`) and let `e = uv` be a
marked edge, with mark `D = chainFrom (ν(u,e)) (ch e)` of `k_e` odd digons. In every even-cycle
decomposition `cs` of `(H, σ)` the edges of `D` are partitioned between two distinct cycles
`c₁, c₂` of `cs`, whose intersections with `D` are edge-disjoint `(u,e)`–`(v,e)` paths
`Q₁, Q₂` with `σ(Q₁) + σ(Q₂) = k_e mod 2`; the other cycles and the parts `R₁, R₂` of
`c₁, c₂` outside `D` form `H − D`. -/
theorem mark_traversal (hG : GWF F P ch) (e : F.EK) (hm : F.mkd e.1 = true)
    {cs : List (SCycle N)} (hcs : IsECD (HG F P ch) cs) :
    ∃ (c₁ c₂ : SCycle N) (rest : List (SCycle N)), cs.Perm (c₁ :: c₂ :: rest) ∧
    ∃ (Q₁ Q₂ : List (N × F₂)) (R₁ R₂ : SGraph N),
      IsPath Q₁ (P.ν e.1) (P.ν (F.mate e.1)) ∧ IsPath Q₂ (P.ν e.1) (P.ν (F.mate e.1)) ∧
      (pathEdges Q₁ (P.ν (F.mate e.1)) : SGraph N) + pathEdges Q₂ (P.ν (F.mate e.1)) =
        chainFrom (P.ν e.1) (ch e) ∧
      c₁.edges = pathEdges Q₁ (P.ν (F.mate e.1)) + R₁ ∧
      c₂.edges = pathEdges Q₂ (P.ν (F.mate e.1)) + R₂ ∧
      HG F P ch = chainFrom (P.ν e.1) (ch e) + (R₁ + R₂ + (rest.map SCycle.edges).sum) ∧
      pathParity Q₁ + pathParity Q₂ = ((ch e).length : F₂) := by
  have hsplit := HG_split_mark (P := P) (ch := ch) e
  rw [gch, ite_eq_left hm] at hsplit
  rw [hsplit] at hcs
  obtain ⟨c₁, c₂, rest, hperm, Q₁, Q₂, R₁, R₂, hp₁, hp₂, hpart, h₁, h₂, hR, hpp⟩ :=
    chain_traversal hcs (hG.ne_nil e hm) (hG.odd e hm) (nodup_mark hG e hm)
      (internal_mark hG e hm)
  rw [hG.chain_end e hm] at hp₁ hp₂ hpart h₁ h₂
  refine ⟨c₁, c₂, rest, hperm, Q₁, Q₂, R₁, R₂, hp₁, hp₂, hpart, h₁, h₂, ?_, ?_⟩
  · rw [hsplit, hR]
  · rw [hpp, chainParity_of_odd (hG.odd e hm)]

/-- **Lemma 2.1(ii)** (`lem:mark-traversal`), over the frame model: for every pair `(s₁, s₂)`
with `s₁ + s₂ = k_e mod 2`, the mark on the marked edge `e` is the union of two edge-disjoint
`(u,e)`–`(v,e)` paths of parities `s₁` and `s₂`. -/
theorem mark_paths (hG : GWF F P ch) (e : F.EK) (hm : F.mkd e.1 = true) (s₁ s₂ : F₂)
    (hs : s₁ + s₂ = ((ch e).length : F₂)) :
    ∃ Q₁ Q₂ : List (N × F₂),
      IsPath Q₁ (P.ν e.1) (P.ν (F.mate e.1)) ∧ IsPath Q₂ (P.ν e.1) (P.ν (F.mate e.1)) ∧
      (pathEdges Q₁ (P.ν (F.mate e.1)) : SGraph N) + pathEdges Q₂ (P.ν (F.mate e.1)) =
        chainFrom (P.ν e.1) (ch e) ∧
      pathParity Q₁ = s₁ ∧ pathParity Q₂ = s₂ := by
  have h := chain_paths (A := P.ν e.1) (hasOddDigon_of_odd (hG.ne_nil e hm) (hG.odd e hm))
    (nodup_mark hG e hm) s₁ s₂ (by rw [hs, chainParity_of_odd (hG.odd e hm)])
  rwa [hG.chain_end e hm] at h

end Pres

end GraphPuzzles.EvenCycles
