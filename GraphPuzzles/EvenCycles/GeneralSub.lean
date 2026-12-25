module

public import GraphPuzzles.EvenCycles.MarkTraversal

@[expose] public section

/-!
# Marks of arbitrary length over frames with vertices of degree `2` (Lemmas 2.4, 4.1)

`General.lean` reduces Definition 2.1 with marks of any length `k_e ≥ 1` (`HG F P ch`,
conditions `GWF F P ch`) to the marks of `k_e ∈ {1, 2}` digons of the induction (`HH`), one
mark at a time by Lemma 2.1 (`HasECD.chain_restore`), for cubic frames. The same reduction is
done here for frames with vertices of degree `2` or `3` (subcubic frames): only the marked
edges have to be non-dangling, which every frame guarantees (`Frame.mkd_dangling`).

* `Pres.hasECD_HG_of_canon`: the canonical presentation `canon F P ch g` (same frame, marks of
  one or two odd digons of the parities of the chains) is well formed, has the same parity,
  and an even-cycle decomposition of it gives one of `HG F P ch`.
* `Pres.thm22_subcubic_general`: Theorem 2.2 with Lemma 2.4 for subcubic frames, marks of any
  length.
* `Thm22BelowG`, `Pres.lemma_2_4_general`: **Lemma 2.4** as stated in the paper, with
  Theorem 2.2 for smaller cubic graphs (marks of any length) as hypothesis.
* `Pres.lemma_4_1_general`: **Lemma 4.1** with marks of any length.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N]
variable {F : Frame V} {P : Pres V N} {ch : F.EK → List (F₂ × F₂ × N)} {g : F.EK → N}

/-! ### Edges of a frame with dangling darts -/

theorem edgeOf_rep (e : F.EK) : edgeOf e.1 e.2.1 = (e, 0) := by
  unfold edgeOf
  rw [dite_eq_left e.2.2]
  rfl

/-- An edge one of whose darts is not dangling is not dangling. -/
theorem nd_of_ed {x : F.EK} {s : Fin 2} (h : F.mate (F.ed x s) ≠ F.ed x s) :
    F.mate x.1 ≠ x.1 := by
  intro hx
  apply h
  rcases fin2_cases s with rfl | rfl
  · rw [F.ed_zero, hx]
  · rw [F.ed_one, hx, hx]

theorem ed_injective' {e e' : F.EK} {s s' : Fin 2} (hnd : F.mate e.1 ≠ e.1)
    (hnd' : F.mate e'.1 ≠ e'.1) (h : F.ed e s = F.ed e' s') : e = e' ∧ s = s' := by
  have hpos : ∀ x : F.EK, F.mate x.1 ≠ x.1 → ¬ F.IsPos (F.mate x.1) := fun x hx h' ↦
    ((F.isPos_mate_iff hx).mp h') x.2.2
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
    simp only [ed_zero, ed_one] at h
  · exact ⟨Subtype.ext h, rfl⟩
  · exfalso; exact hpos e' hnd' (by rw [← h]; exact e.2.2)
  · exfalso; exact hpos e hnd (by rw [h]; exact e'.2.2)
  · exact ⟨Subtype.ext (F.mate_injective h), rfl⟩

theorem edgeOf_mate' (d : Dart V) (hd : d.1 ∈ F.vs) (hnd : F.mate d ≠ d) :
    (edgeOf (F.mate d) (F.mate_vs d hd)).1 = (edgeOf d hd).1 ∧
      (edgeOf (F.mate d) (F.mate_vs d hd)).2 = Fin.rev (edgeOf d hd).2 := by
  have hp := ed_edgeOf d hd
  have hq := ed_edgeOf (F.mate d) (F.mate_vs d hd)
  have hpnd : F.mate (edgeOf d hd).1.1 ≠ (edgeOf d hd).1.1 :=
    nd_of_ed (s := (edgeOf d hd).2) (by rw [hp]; exact hnd)
  have hqnd : F.mate (edgeOf (F.mate d) (F.mate_vs d hd)).1.1 ≠
      (edgeOf (F.mate d) (F.mate_vs d hd)).1.1 :=
    nd_of_ed (s := (edgeOf (F.mate d) (F.mate_vs d hd)).2)
      (by rw [hq, F.mate_mate]; exact Ne.symm hnd)
  have : F.ed (edgeOf (F.mate d) (F.mate_vs d hd)).1 (edgeOf (F.mate d) (F.mate_vs d hd)).2 =
      F.ed (edgeOf d hd).1 (Fin.rev (edgeOf d hd).2) := by rw [hq, F.ed_rev, hp]
  exact ed_injective' hqnd hpnd this

theorem edgeOf_eq_imp {d d' : Dart V} (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs)
    (h : (edgeOf d hd).1 = (edgeOf d' hd').1) : d' = d ∨ d' = F.mate d := by
  have e1 := ed_edgeOf d hd
  have e2 := ed_edgeOf d' hd'
  rw [h] at e1
  generalize (edgeOf d' hd').1 = E at e1 e2
  generalize (edgeOf d hd).2 = s at e1
  generalize (edgeOf d' hd').2 = s' at e2
  subst e1 e2
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
    simp [ed_zero, ed_one, F.mate_mate]

/-! ### The canonical presentation over a subcubic frame -/

theorem wf_canon' (hG : GWF F P ch) (hg : Function.Injective g)
    (hgν : ∀ e, ∀ d : Dart V, d.1 ∈ F.vs → g e ≠ P.ν d) : WF F (canon F P ch g) where
  ν_eq := hG.ν_eq
  kp_mate d hd hm := by
    simp only [canon, dite_eq_left hd, dite_eq_left (F.mate_vs d hd),
      (edgeOf_mate' d hd (F.mkd_dangling d hm)).1]
  μ_mate d hd hm _ := by
    simp only [canon, dite_eq_left hd, dite_eq_left (F.mate_vs d hd),
      (edgeOf_mate' d hd (F.mkd_dangling d hm)).1]
  μ_eq d d' hd hd' _ _ _ _ h := by
    simp only [canon, dite_eq_left hd, dite_eq_left hd'] at h
    exact edgeOf_eq_imp hd hd' (hg h)
  μ_ne_ν d d' hd hd' _ _ := by
    simp only [canon, dite_eq_left hd]
    exact hgν _ d' hd'
  ε_mate d hd hm _ := by
    simp only [canon, dite_eq_left hd, dite_eq_left (F.mate_vs d hd),
      (edgeOf_mate' d hd (F.mkd_dangling d hm)).2]
    rcases fin2_cases (edgeOf d hd).2 with h | h <;> rw [h] <;> decide

theorem canon_kp' (e : F.EK) : (canon F P ch g).kp e.1 = chainParity (ch e) := by
  simp only [canon, dite_eq_left e.2.1, edgeOf_rep e]

theorem canon_μ' (e : F.EK) : (canon F P ch g).μ e.1 = g e := by
  simp only [canon, dite_eq_left e.2.1, edgeOf_rep e]

theorem edgeChain_canon_cases' (e : F.EK) (hm : F.mkd e.1 = true) :
    (chainParity (ch e) = 0 ∧ edgeChain F (canon F P ch g) e.1 =
        [(0, 1, g e), (0, 1, P.ν (F.mate e.1))]) ∨
      (chainParity (ch e) = 1 ∧
        edgeChain F (canon F P ch g) e.1 = [(0, 1, P.ν (F.mate e.1))]) := by
  have hε0 : (canon F P ch g).ε e.1 = 0 := by
    simp only [canon, dite_eq_left e.2.1, edgeOf_rep e, ite_true]
  have hε1 : (canon F P ch g).ε (F.mate e.1) = 1 := by
    simp only [canon, dite_eq_left (F.mate_vs _ e.2.1),
      (edgeOf_mate' e.1 e.2.1 (F.mkd_dangling _ hm)).2, edgeOf_rep e]
    rfl
  rcases fin2_cases (chainParity (ch e)) with h | h
  · left
    refine ⟨h, ?_⟩
    rw [edgeChain, ite_eq_left hm, canon_kp' e]
    split_ifs with h'
    · rw [canon_μ' e]; rfl
    · exact absurd h h'
  · right
    refine ⟨h, ?_⟩
    rw [edgeChain, ite_eq_left hm, canon_kp' e]
    split_ifs with h'
    · rw [h] at h'; exact absurd h' one_ne_zero
    · rw [hε0, hε1]; rfl

/-- `H` as the triangles plus the marks, edge by edge, for any frame. -/
theorem HH_split' (P : Pres V N) :
    HH F P = ∑ w : F.VK, tri P w.1 + ∑ e : F.EK, (hm F P e.1 + hm F P (F.mate e.1)) := by
  have h1 : HH F P = ∑ v ∈ F.vs, tri P v + ∑ v ∈ F.vs, ∑ i : Fin 3, hm F P (v, i) := by
    rw [HH, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [block, Fin.sum_univ_three]
    abel
  rw [h1, Finset.sum_coe_sort F.vs (fun v ↦ tri P v)]
  congr 1
  rw [← Finset.sum_product']
  have h2 : ∑ e : F.EK, (hm F P e.1 + hm F P (F.mate e.1)) =
      ∑ x : F.EK × Fin 2, hm F P (F.ed x.1 x.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fin.sum_univ_two, ed_zero, ed_one]
  rw [h2]
  symm
  have hmk : ∀ d : Dart V, hm F P d ≠ 0 → F.mate d ≠ d := by
    intro d hd
    refine F.mkd_dangling d ?_
    by_contra h'
    exact hd (hm_of_not_mk P (by simpa using h'))
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ F.ed x.1 x.2) ?_ ?_ ?_ ?_
  · intro x _ _
    exact Finset.mem_product.mpr ⟨F.ed_vs _ _, Finset.mem_univ _⟩
  · intro x _ hx y _ hy h
    obtain ⟨h1, h2⟩ := ed_injective' (nd_of_ed (hmk _ hx)) (nd_of_ed (hmk _ hy)) h
    exact Prod.ext h1 h2
  · intro d hd hnz
    have hdv := (Finset.mem_product.mp hd).1
    exact ⟨edgeOf d hdv, Finset.mem_univ _, by rw [ed_edgeOf]; exact hnz, ed_edgeOf d hdv⟩
  · intro x _ _
    rfl

theorem mixG_empty' (hP' : WF F (canon F P ch g)) :
    mixG F P ch g ∅ = HH F (canon F P ch g) := by
  rw [HH_split', mixG]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [ite_eq_right (Finset.notMem_empty e)]
  by_cases hnd : F.mate e.1 = e.1
  · have hf : F.mkd e.1 = false := by
      by_contra h'
      exact F.mkd_dangling _ (by simpa using h') hnd
    rw [hnd, hm_of_not_mk _ hf]
    simp [edgeChain, hf]
  · exact chainFrom_edgeChain hP' e.2.1 hnd

theorem vmem_rest' (S : Finset F.EK) (e : F.EK) {v : N}
    (h : VMem v (∑ w : F.VK, tri P w.1 + ∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1)
        (if e' ∈ S then gch F ch e' else edgeChain F (canon F P ch g) e'.1))) :
    (∃ d : Dart V, d.1 ∈ F.vs ∧ v = P.ν d) ∨
      ∃ e' : F.EK, e' ≠ e ∧ F.mkd e'.1 = true ∧ (v = g e' ∨ v ∈ chainTail (ch e')) := by
  rcases vmem_add.mp h with h | h
  · obtain ⟨w, -, hw⟩ := vmem_finset_sum h
    obtain ⟨i, rfl⟩ := vmem_tri hw
    exact Or.inl ⟨(w.1, i), w.2, rfl⟩
  · obtain ⟨e', he', hv⟩ := vmem_finset_sum h
    have hne : e' ≠ e := (Finset.mem_erase.mp he').1
    rcases vmem_chainFrom hv with rfl | hv
    · exact Or.inl ⟨e'.1, e'.2.1, rfl⟩
    · by_cases hm : F.mkd e'.1 = true
      · split_ifs at hv with hS
        · simp only [gch, hm, ite_true] at hv
          exact Or.inr ⟨e', hne, hm, Or.inr hv⟩
        · simp only [edgeChain, hm, ite_true] at hv
          split_ifs at hv
          · simp only [chainTail_cons, chainTail_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hv
            rcases hv with rfl | rfl
            · exact Or.inr ⟨e', hne, hm, Or.inl (canon_μ' e')⟩
            · exact Or.inl ⟨_, F.mate_vs _ e'.2.1, rfl⟩
          · simp only [chainTail_cons, chainTail_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hv
            subst hv
            exact Or.inl ⟨_, F.mate_vs _ e'.2.1, rfl⟩
      · have hf : F.mkd e'.1 = false := by simpa using hm
        split_ifs at hv
        · simp [gch, hf] at hv
        · simp [edgeChain, hf] at hv

theorem chainParity_mix' (S : Finset F.EK) (e : F.EK) :
    chainParity (if e ∈ S then gch F ch e else edgeChain F (canon F P ch g) e.1) =
      chainParity (gch F ch e) := by
  split_ifs with hS
  · rfl
  · by_cases hm : F.mkd e.1 = true
    · rw [gch, ite_eq_left hm]
      rcases edgeChain_canon_cases' (ch := ch) (g := g) (P := P) e hm with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h', h]; simp
      · rw [h', h]; simp
    · have hf : F.mkd e.1 = false := by simpa using hm
      simp [gch, edgeChain, hf]

theorem sgn_mixG' (S : Finset F.EK) : sgn (mixG F P ch g S) = sgn (HG F P ch) := by
  simp only [mixG, HG, sgn_add, sgn_finset_sum, sgn_chainFrom, chainParity_mix']

/-- One step: the canonical mark on `e` is replaced by the chain `ch e` (Lemma 2.1). -/
theorem hasECD_mixG_insert' (hG : GWF F P ch) (hg : Fresh F P ch g) {S : Finset F.EK}
    {e : F.EK} (he : e ∉ S) (h : HasECD (mixG F P ch g S)) :
    HasECD (mixG F P ch g (insert e S)) := by
  by_cases hm : F.mkd e.1 = true
  swap
  · have hf : F.mkd e.1 = false := by simpa using hm
    rw [mixG_split S e [] (by simp [he, edgeChain, hf])] at h
    rw [mixG_split (insert e S) e [] (by simp [gch, hf]), rest_insert]
    exact h
  rw [mixG_split S e _ (ite_eq_right he)] at h
  rw [mixG_split (insert e S) e (ch e) (by rw [ite_eq_left (Finset.mem_insert_self _ _), gch,
    ite_eq_left hm]), rest_insert]
  have hrest := fun v hv ↦ vmem_rest' (P := P) (ch := ch) (g := g) S e (v := v) hv
  have hint' : ∀ v ∈ (chainTail (ch e)).dropLast, ¬ VMem v (∑ w : F.VK, tri P w.1 +
      ∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1)
        (if e' ∈ S then gch F ch e' else edgeChain F (canon F P ch g) e'.1)) := by
    intro v hv hvR
    rcases hrest v hvR with ⟨d, hd, rfl⟩ | ⟨e', hne, hm', hv' | hv'⟩
    · exact hG.new_ne e hm _ hv d hd rfl
    · exact hg.2.2 e' e (by rw [← hv']; exact List.dropLast_subset _ hv)
    · exact hG.new_disj e e' hm hm' hne.symm _ hv hv'
  have hnd' := nodup_mark hG e hm
  have hodd' : HasOddDigon (ch e) := hasOddDigon_of_odd (hG.ne_nil e hm) (hG.odd e hm)
  have hmate := F.mate_vs _ e.2.1
  rcases edgeChain_canon_cases' (P := P) (ch := ch) (g := g) e hm with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · rw [hc] at h
    refine h.chain_restore ⟨_, List.mem_cons_self .., zero_ne_one⟩ ?_ ?_ hodd' hnd' hint' ?_ ?_
    · simp only [chainTail_cons, chainTail_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
      exact ⟨⟨(hg.2.1 e e.1 e.2.1).symm, ν_ne_of_mkd hG e hm⟩,
        hg.2.1 e _ hmate, not_false⟩
    · intro v hv hvR
      have hv' : v = g e := by simpa using hv
      subst hv'
      rcases hrest _ hvR with ⟨d, hd, h1⟩ | ⟨e', hne, -, h1 | h1⟩
      · exact hg.2.1 e d hd h1
      · exact hne (hg.1 h1).symm
      · exact hg.2.2 e e' h1
    · rw [hG.chain_end e hm]; rfl
    · rw [hp]; simp
  · rw [hc] at h
    refine h.chain_restore ⟨_, List.mem_cons_self .., zero_ne_one⟩ ?_ ?_ hodd' hnd' hint' ?_ ?_
    · simp only [chainTail_cons, chainTail_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true]
      exact ⟨ν_ne_of_mkd hG e hm, not_false⟩
    · intro v hv
      simp at hv
    · rw [hG.chain_end e hm]; rfl
    · rw [hp]; simp

theorem hasECD_mixG' (hG : GWF F P ch) (hg : Fresh F P ch g)
    (h0 : HasECD (mixG F P ch g ∅)) (S : Finset F.EK) : HasECD (mixG F P ch g S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact h0
  | @insert a S ha ih => exact hasECD_mixG_insert' hG hg ha ih

/-- **The reduction to canonical marks** (Lemma 2.1, mark by mark) over any frame: the
canonical presentation is well formed, has the parity of `HG F P ch`, and an even-cycle
decomposition of it gives one of `HG F P ch`. -/
theorem hasECD_HG_of_canon (hG : GWF F P ch) (hg : Fresh F P ch g) :
    WF F (canon F P ch g) ∧ sgn (HH F (canon F P ch g)) = sgn (HG F P ch) ∧
      (HasECD (HH F (canon F P ch g)) → HasECD (HG F P ch)) := by
  have hP := wf_canon' hG hg.1 hg.2.1
  refine ⟨hP, by rw [← mixG_empty' hP, sgn_mixG'], fun h ↦ ?_⟩
  rw [← mixG_empty' hP] at h
  have := hasECD_mixG' hG hg h Finset.univ
  rwa [mixG_univ] at this

/-! ### Theorem 2.2 for subcubic frames, Lemma 2.4 and Lemma 4.1 with marks of any length -/

/-- **Theorem 2.2 with Lemma 2.4** for frames with vertices of degree `2` or `3` and marks of
any length `k_e ≥ 1`. -/
theorem thm22_subcubic_general [Infinite N] (F : Frame V) (P : Pres V N)
    (ch : F.EK → List (F₂ × F₂ × N)) (hcon : F.Connected) (hbr : F.Bridgeless)
    (hG : GWF F P ch) (hs : sgn (HG F P ch) = 0) : HasECD (HG F P ch) := by
  obtain ⟨g, hg⟩ := exists_freshG F P ch
  obtain ⟨hP, hsg, himp⟩ := hasECD_HG_of_canon hG hg
  exact himp (thm22_subcubic F _ hcon hbr hP (hsg.trans hs))

end Pres

/-- **Theorem 2.2 below `n`, marks of any length**: the hypothesis of Lemma 2.4 as stated in the
paper — Theorem 2.2 holds for every connected bridgeless cubic graph with fewer than `n`
vertices, for all signed marked line graphs (Definition 2.1) over it. -/
def Thm22BelowG (V N : Type*) [DecidableEq V] [DecidableEq N] (n : ℕ) : Prop :=
  ∀ (F : Frame V) (P : Pres V N) (ch : F.EK → List (F₂ × F₂ × N)), F.Cubic → F.Connected →
    F.Bridgeless → F.vs.card < n → Pres.GWF F P ch → sgn (Pres.HG F P ch) = 0 →
    HasECD (Pres.HG F P ch)

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

/-- The marks of `k_e ∈ {1, 2}` digons are instances of Definition 2.1. -/
theorem thm22Below_of_G {n : ℕ} (h : Thm22BelowG V N n) : Thm22Below V N n := by
  intro F P hcub hcon hbr hlt hP hs
  rw [← HG_edgeChain hcub hP] at hs ⊢
  exact h F P _ hcub hcon hbr hlt (gwf_of_wf hcub hP) hs

theorem thm22BelowG_all [Infinite N] (n : ℕ) : Thm22BelowG V N n :=
  fun F P ch hcub hcon hbr _ hG hs ↦ thm22_general F P ch hcub hcon hbr hG hs

/-- **Lemma 2.4** (`lem:subcubic`), as stated in the paper: if Theorem 2.2 (marks of any
length) holds for every connected bridgeless cubic graph with fewer than `n` vertices, then
every signed marked line graph `(H, σ)` with `σ(H) = 0` over a connected bridgeless graph `S`
with vertices of degree `2` or `3`, fewer than `n` of degree `3`, has an even-cycle
decomposition. -/
theorem lemma_2_4_general [Infinite N] {n : ℕ} (hIH : Thm22BelowG V N n) (F : Frame V)
    (P : Pres V N) (ch : F.EK → List (F₂ × F₂ × N)) (hcon : F.Connected) (hbr : F.Bridgeless)
    (h3 : F.deg3.card < n) (hG : GWF F P ch) (hs : sgn (HG F P ch) = 0) :
    HasECD (HG F P ch) := by
  obtain ⟨g, hg⟩ := exists_freshG F P ch
  obtain ⟨hP, hsg, himp⟩ := hasECD_HG_of_canon hG hg
  exact himp (Pres.lemma_2_4 (thm22Below_of_G hIH) _ F _ rfl hcon hbr h3 hP (hsg.trans hs))

/-- **Lemma 4.1** (`lem:all-marked`) with marks of any length: if every edge of the connected
bridgeless cubic graph `K` is marked, every signed marked line graph `(H, σ)` over
`(K, E(K))` with `σ(H) = 0` has an even-cycle decomposition. -/
theorem lemma_4_1_general [Infinite N] (F : Frame V) (P : Pres V N)
    (ch : F.EK → List (F₂ × F₂ × N)) (hcub : F.Cubic) (hcon : F.Connected)
    (hbr : F.Bridgeless) (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true) (hG : GWF F P ch)
    (hs : sgn (HG F P ch) = 0) : HasECD (HG F P ch) := by
  obtain ⟨g, hg⟩ := exists_freshG F P ch
  obtain ⟨hP, hsg, himp⟩ := hasECD_HG_of_canon hG hg
  exact himp (Pres.lemma_4_1 F _ hcub hcon hbr hP hM (hsg.trans hs))

end Pres

end GraphPuzzles.EvenCycles
