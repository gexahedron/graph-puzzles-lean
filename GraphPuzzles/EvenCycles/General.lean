module

public import GraphPuzzles.EvenCycles.Thm22
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Theorem 2.2 for marks of arbitrary length

Definition 2.1 allows a mark of any number `k_e ≥ 1` of odd digons. The induction is run with
`k_e ∈ {1, 2}` (`Pres.thm22`); by Lemma 2.1 only the parity `k_e mod 2` matters
(`HasECD.chain_restore`), which gives Theorem 2.2 as stated in the paper.

A signed marked line graph with arbitrary marks over a cubic frame `F` is given by the names
and triangle signs of a presentation `P` and, for every marked edge `e` (an element of
`F.EK`, oriented from its representative dart `e.1`), the chain `ch e` of digons from
`ν e.1` to `ν (mate e.1)` (`HG F P ch`; `GWF F P ch` collects the conditions of
Definition 2.1: the new vertices of the marks are distinct and new, all digons are odd).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

/-- The mark on the edge `e`: the chain `ch e` if `e` is marked, nothing otherwise. -/
def gch (F : Frame V) (ch : F.EK → List (F₂ × F₂ × N)) (e : F.EK) : List (F₂ × F₂ × N) :=
  if F.mkd e.1 = true then ch e else []

/-- **Definition 2.1** with marks of arbitrary length: the triangles `T_v` and, on every marked
edge `e`, the chain `ch e` of digons. -/
noncomputable def HG (F : Frame V) (P : Pres V N) (ch : F.EK → List (F₂ × F₂ × N)) :
    SGraph N :=
  ∑ w : F.VK, tri P w.1 + ∑ e : F.EK, chainFrom (P.ν e.1) (gch F ch e)

/-- The conditions of Definition 2.1 on the names and on the marks. -/
structure GWF (F : Frame V) (P : Pres V N) (ch : F.EK → List (F₂ × F₂ × N)) : Prop where
  /-- distinct incidence vertices have distinct names, `x_e` for unmarked edges -/
  ν_eq : ∀ d d' : Dart V, d.1 ∈ F.vs → d'.1 ∈ F.vs →
    (P.ν d = P.ν d' ↔ d = d' ∨ (d' = F.mate d ∧ F.mate d ≠ d ∧ F.mkd d = false))
  /-- `k_e ≥ 1` -/
  ne_nil : ∀ e : F.EK, F.mkd e.1 = true → ch e ≠ []
  /-- every digon of a mark is odd -/
  odd : ∀ e : F.EK, F.mkd e.1 = true → ∀ x ∈ ch e, x.1 + x.2.1 = 1
  /-- the mark joins `(u, e)` to `(v, e)` -/
  chain_end : ∀ e : F.EK, F.mkd e.1 = true → chainEnd (P.ν e.1) (ch e) = P.ν (F.mate e.1)
  /-- the vertices `w_1, …, w_{k_e}` are distinct -/
  nodup : ∀ e : F.EK, F.mkd e.1 = true → (chainTail (ch e)).Nodup
  /-- the new vertices are not incidence vertices -/
  new_ne : ∀ e : F.EK, F.mkd e.1 = true → ∀ w ∈ (chainTail (ch e)).dropLast,
    ∀ d : Dart V, d.1 ∈ F.vs → w ≠ P.ν d
  /-- the new vertices of different marks are different -/
  new_disj : ∀ e e' : F.EK, F.mkd e.1 = true → F.mkd e'.1 = true → e ≠ e' →
    ∀ w ∈ (chainTail (ch e)).dropLast, w ∉ chainTail (ch e')

theorem mem_chainTail_cases {x v : N} {L : List (F₂ × F₂ × N)} (h : v ∈ chainTail L) :
    v ∈ (chainTail L).dropLast ∨ v = chainEnd x L := by
  have hne : chainTail L ≠ [] := List.ne_nil_of_mem h
  rw [chainEnd_eq_getLast, List.getLast_cons hne]
  rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at h
  exact h

/-- Injective fresh names. -/
theorem exists_fresh_inj [Infinite N] {ι : Type*} [Fintype ι] (S : Finset N) :
    ∃ g : ι → N, Function.Injective g ∧ ∀ i, g i ∉ S := by
  have hinf : ((Set.univ : Set N) \ (S : Set N)).Infinite :=
    Set.infinite_univ.sdiff S.finite_toSet
  let emb := hinf.natEmbedding
  refine ⟨fun i ↦ (emb (Fintype.equivFin ι i)).1, ?_, fun i ↦ ?_⟩
  · intro i j h
    exact (Fintype.equivFin ι).injective (Fin.ext (emb.injective (Subtype.ext h)))
  · exact ((emb (Fintype.equivFin ι i)).2).2

variable {F : Frame V} (hcub : F.Cubic)

include hcub in
theorem edgeOf_fst_rep (e : F.EK) : (edgeOf e.1 e.2.1).1 = e := by
  have := edgeOf_ed hcub e 0
  rw [edgeOf_congr (F.ed_zero e) (F.ed_vs e 0) e.2.1] at this
  rw [this]

include hcub in
theorem edgeOf_snd_mate (d : Dart V) (hd : d.1 ∈ F.vs) :
    (edgeOf (F.mate d) (F.mate_vs d hd)).2 = Fin.rev (edgeOf d hd).2 := by
  have h1 := ed_edgeOf d hd
  have : F.mate d = F.ed (edgeOf d hd).1 (Fin.rev (edgeOf d hd).2) := by rw [F.ed_rev, h1]
  rw [edgeOf_congr this _ (F.ed_vs _ _), edgeOf_ed hcub]

/-- The canonical presentation: marks of one or two odd digons with the parities of the given
chains, middle vertices `g e`. -/
noncomputable def canon (F : Frame V) (P : Pres V N) (ch : F.EK → List (F₂ × F₂ × N))
    (g : F.EK → N) : Pres V N where
  ν := P.ν
  τ := P.τ
  kp d := if hd : d.1 ∈ F.vs then chainParity (ch (edgeOf d hd).1) else 0
  μ d := if hd : d.1 ∈ F.vs then g (edgeOf d hd).1 else P.μ d
  ε d := if hd : d.1 ∈ F.vs then (if (edgeOf d hd).2 = 0 then 0 else 1) else 0

variable {P : Pres V N} {ch : F.EK → List (F₂ × F₂ × N)} {g : F.EK → N}

include hcub in
theorem wf_canon (hG : GWF F P ch) (hg : Function.Injective g)
    (hgν : ∀ e, ∀ d : Dart V, d.1 ∈ F.vs → g e ≠ P.ν d) : WF F (canon F P ch g) where
  ν_eq := hG.ν_eq
  kp_mate d hd _ := by
    simp only [canon, dite_eq_left hd, dite_eq_left (F.mate_vs d hd), edgeOf_mate hcub d hd]
  μ_mate d hd _ _ := by
    simp only [canon, dite_eq_left hd, dite_eq_left (F.mate_vs d hd), edgeOf_mate hcub d hd]
  μ_eq d d' hd hd' _ _ _ _ h := by
    simp only [canon, dite_eq_left hd, dite_eq_left hd'] at h
    exact (edgeOf_eq_iff hcub hd hd').mp (hg h)
  μ_ne_ν d d' hd hd' _ _ := by
    simp only [canon, dite_eq_left hd]
    exact hgν _ d' hd'
  ε_mate d hd _ _ := by
    simp only [canon, dite_eq_left hd, dite_eq_left (F.mate_vs d hd), edgeOf_snd_mate hcub d hd]
    rcases fin2_cases (edgeOf d hd).2 with h | h <;> rw [h] <;> decide

include hcub in
theorem canon_kp (e : F.EK) : (canon F P ch g).kp e.1 = chainParity (ch e) := by
  simp only [canon, dite_eq_left e.2.1, edgeOf_fst_rep hcub e]

include hcub in
theorem canon_μ (e : F.EK) : (canon F P ch g).μ e.1 = g e := by
  simp only [canon, dite_eq_left e.2.1, edgeOf_fst_rep hcub e]

include hcub in
/-- The canonical chain on `e`. -/
theorem edgeChain_canon_cases (e : F.EK) (hm : F.mkd e.1 = true) :
    (chainParity (ch e) = 0 ∧ edgeChain F (canon F P ch g) e.1 =
        [(0, 1, g e), (0, 1, P.ν (F.mate e.1))]) ∨
      (chainParity (ch e) = 1 ∧
        edgeChain F (canon F P ch g) e.1 = [(0, 1, P.ν (F.mate e.1))]) := by
  have hε0 : (canon F P ch g).ε e.1 = 0 := by
    simp only [canon, dite_eq_left e.2.1]
    have : (edgeOf e.1 e.2.1).2 = 0 := by
      have := edgeOf_ed hcub e 0
      rw [edgeOf_congr (F.ed_zero e) (F.ed_vs e 0) e.2.1] at this
      rw [this]
    rw [ite_eq_left this]
  have hε1 : (canon F P ch g).ε (F.mate e.1) = 1 := by
    simp only [canon, dite_eq_left (F.mate_vs _ e.2.1), edgeOf_snd_mate hcub e.1 e.2.1]
    have : (edgeOf e.1 e.2.1).2 = 0 := by
      have := edgeOf_ed hcub e 0
      rw [edgeOf_congr (F.ed_zero e) (F.ed_vs e 0) e.2.1] at this
      rw [this]
    rw [this, ite_eq_right (by decide)]
  rcases fin2_cases (chainParity (ch e)) with h | h
  · left
    refine ⟨h, ?_⟩
    rw [edgeChain, ite_eq_left hm, canon_kp hcub e]
    split_ifs with h'
    · rw [canon_μ hcub e]; rfl
    · exact absurd h h'
  · right
    refine ⟨h, ?_⟩
    rw [edgeChain, ite_eq_left hm, canon_kp hcub e]
    split_ifs with h'
    · rw [h] at h'; exact absurd h' one_ne_zero
    · rw [hε0, hε1]; rfl

/-- The graph in which the marks on the edges of `S` are the given chains and the other marks
are canonical. -/
noncomputable def mixG (F : Frame V) (P : Pres V N) (ch : F.EK → List (F₂ × F₂ × N))
    (g : F.EK → N) (S : Finset F.EK) : SGraph N :=
  ∑ w : F.VK, tri P w.1 + ∑ e : F.EK, chainFrom (P.ν e.1)
    (if e ∈ S then gch F ch e else edgeChain F (canon F P ch g) e.1)

include hcub in
theorem mixG_empty (hP' : WF F (canon F P ch g)) :
    mixG F P ch g ∅ = HH F (canon F P ch g) := by
  rw [HH_split hcub, mixG]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [ite_eq_right (Finset.notMem_empty e)]
  exact chainFrom_edgeChain hP' e.2.1 (hcub _ e.2.1)

theorem mixG_univ : mixG F P ch g Finset.univ = HG F P ch := by
  simp only [mixG, HG, Finset.mem_univ, ite_true]

theorem mixG_split (S : Finset F.EK) (e : F.EK) (L : List (F₂ × F₂ × N))
    (hL : (if e ∈ S then gch F ch e else edgeChain F (canon F P ch g) e.1) = L) :
    mixG F P ch g S = chainFrom (P.ν e.1) L + (∑ w : F.VK, tri P w.1 +
      ∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1)
        (if e' ∈ S then gch F ch e' else edgeChain F (canon F P ch g) e'.1)) := by
  rw [mixG, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), hL]
  abel

include hcub in
/-- The vertices of the rest of the graph. -/
theorem vmem_rest (S : Finset F.EK) (e : F.EK) {v : N}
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
            · refine Or.inr ⟨e', hne, hm, Or.inl ?_⟩
              simp only [canon, dite_eq_left e'.2.1, edgeOf_fst_rep hcub e']
            · exact Or.inl ⟨_, F.mate_vs _ e'.2.1, rfl⟩
          · simp only [chainTail_cons, chainTail_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hv
            subst hv
            exact Or.inl ⟨_, F.mate_vs _ e'.2.1, rfl⟩
      · have hf : F.mkd e'.1 = false := by simpa using hm
        split_ifs at hv
        · simp [gch, hf] at hv
        · simp [edgeChain, hf] at hv

/-- The rest of the mixed graph does not depend on whether `e ∈ S`. -/
theorem rest_insert (S : Finset F.EK) (e : F.EK) :
    (∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1)
        (if e' ∈ insert e S then gch F ch e' else edgeChain F (canon F P ch g) e'.1)) =
      ∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1)
        (if e' ∈ S then gch F ch e' else edgeChain F (canon F P ch g) e'.1) := by
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  have hne := (Finset.mem_erase.mp he').1
  simp only [Finset.mem_insert, hne, false_or]

include hcub in
theorem chainParity_mix (S : Finset F.EK) (e : F.EK) :
    chainParity (if e ∈ S then gch F ch e else edgeChain F (canon F P ch g) e.1) =
      chainParity (gch F ch e) := by
  split_ifs with hS
  · rfl
  · by_cases hm : F.mkd e.1 = true
    · rw [gch, ite_eq_left hm]
      rcases edgeChain_canon_cases (ch := ch) (g := g) (P := P) hcub e hm with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h', h]; simp
      · rw [h', h]; simp
    · have hf : F.mkd e.1 = false := by simpa using hm
      simp [gch, edgeChain, hf]

include hcub in
theorem sgn_mixG (S : Finset F.EK) : sgn (mixG F P ch g S) = sgn (HG F P ch) := by
  simp only [mixG, HG, sgn_add, sgn_finset_sum, sgn_chainFrom, chainParity_mix hcub]

/-- Fresh middle names: injective, not names of incidence vertices, not on any given mark. -/
def Fresh (F : Frame V) (P : Pres V N) (ch : F.EK → List (F₂ × F₂ × N)) (g : F.EK → N) :
    Prop :=
  Function.Injective g ∧ (∀ e, ∀ d : Dart V, d.1 ∈ F.vs → g e ≠ P.ν d) ∧
    ∀ e e', g e ∉ chainTail (ch e')

theorem exists_freshG [Infinite N] (F : Frame V) (P : Pres V N)
    (ch : F.EK → List (F₂ × F₂ × N)) : ∃ g, Fresh F P ch g := by
  classical
  obtain ⟨g, hg, hS⟩ := exists_fresh_inj (ι := F.EK)
    (((F.vs ×ˢ (Finset.univ : Finset (Fin 3))).image P.ν) ∪
      (Finset.univ : Finset F.EK).biUnion fun e ↦ (chainTail (ch e)).toFinset)
  refine ⟨g, hg, fun e d hd h ↦ hS e ?_, fun e e' h ↦ hS e ?_⟩
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, ?_, h.symm⟩)
    exact Finset.mem_product.mpr ⟨hd, Finset.mem_univ _⟩
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e', Finset.mem_univ _, List.mem_toFinset.mpr h⟩)

theorem ν_mate_ne (hcub : F.Cubic) (hG : GWF F P ch) (e : F.EK) (hm : F.mkd e.1 = true) :
    P.ν e.1 ≠ P.ν (F.mate e.1) := by
  intro h
  rcases (hG.ν_eq e.1 (F.mate e.1) e.2.1 (F.mate_vs _ e.2.1)).mp h with h | ⟨-, -, h⟩
  · exact hcub _ e.2.1 h.symm
  · rw [hm] at h; exact Bool.noConfusion h

include hcub in
/-- One step: the canonical mark on `e` is replaced by the chain `ch e` (Lemma 2.1). -/
theorem hasECD_mixG_insert (hG : GWF F P ch) (hg : Fresh F P ch g) {S : Finset F.EK}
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
  have hrest := fun v hv ↦ vmem_rest hcub (P := P) (ch := ch) (g := g) S e (v := v) hv
  have hint' : ∀ v ∈ (chainTail (ch e)).dropLast, ¬ VMem v (∑ w : F.VK, tri P w.1 +
      ∑ e' ∈ Finset.univ.erase e, chainFrom (P.ν e'.1)
        (if e' ∈ S then gch F ch e' else edgeChain F (canon F P ch g) e'.1)) := by
    intro v hv hvR
    rcases hrest v hvR with ⟨d, hd, rfl⟩ | ⟨e', hne, hm', hv' | hv'⟩
    · exact hG.new_ne e hm _ hv d hd rfl
    · exact hg.2.2 e' e (by rw [← hv']; exact List.dropLast_subset _ hv)
    · exact hG.new_disj e e' hm hm' hne.symm _ hv hv'
  have hnd' : (P.ν e.1 :: chainTail (ch e)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hG.nodup e hm⟩
    rcases mem_chainTail_cases (x := P.ν e.1) hmem with h1 | h1
    · exact hG.new_ne e hm _ h1 e.1 e.2.1 rfl
    · rw [hG.chain_end e hm] at h1
      exact ν_mate_ne hcub hG e hm h1
  have hodd' : HasOddDigon (ch e) := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hG.ne_nil e hm)
    refine ⟨x, hx, fun heq ↦ ?_⟩
    have h1 := hG.odd e hm x hx
    rw [heq] at h1
    revert h1
    generalize x.2.1 = a
    revert a
    decide
  have hmate := F.mate_vs _ e.2.1
  rcases edgeChain_canon_cases (P := P) (ch := ch) (g := g) hcub e hm with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · rw [hc] at h
    refine h.chain_restore ⟨_, List.mem_cons_self .., zero_ne_one⟩ ?_ ?_ hodd' hnd' hint' ?_ ?_
    · simp only [chainTail_cons, chainTail_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
      exact ⟨⟨(hg.2.1 e e.1 e.2.1).symm, ν_mate_ne hcub hG e hm⟩,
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
      exact ⟨ν_mate_ne hcub hG e hm, not_false⟩
    · intro v hv
      simp at hv
    · rw [hG.chain_end e hm]; rfl
    · rw [hp]; simp

include hcub in
theorem hasECD_mixG (hG : GWF F P ch) (hg : Fresh F P ch g)
    (h0 : HasECD (mixG F P ch g ∅)) (S : Finset F.EK) : HasECD (mixG F P ch g S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact h0
  | @insert a S ha ih => exact hasECD_mixG_insert hcub hG hg ha ih

/-- **Theorem 2.2** for marks of arbitrary lengths `k_e ≥ 1` (Definition 2.1): every signed
marked line graph `(H, σ)` over a connected bridgeless cubic `K` with `σ(H) = 0` has an
even-cycle decomposition. Reduced to `Pres.thm22` (`k_e ∈ {1, 2}`) by Lemma 2.1, one mark at
a time. -/
theorem thm22_general [Infinite N] (F : Frame V) (P : Pres V N)
    (ch : F.EK → List (F₂ × F₂ × N)) (hcub : F.Cubic) (hcon : F.Connected)
    (hbr : F.Bridgeless) (hG : GWF F P ch) (hs : sgn (HG F P ch) = 0) :
    HasECD (HG F P ch) := by
  obtain ⟨g, hg⟩ := exists_freshG F P ch
  have hP := wf_canon hcub hG hg.1 hg.2.1
  have h0 : HasECD (mixG F P ch g ∅) := by
    rw [mixG_empty hcub hP]
    refine thm22 F _ hcub hcon hbr hP ?_
    rw [← mixG_empty hcub hP, sgn_mixG hcub, hs]
  have := hasECD_mixG hcub hG hg h0 Finset.univ
  rwa [mixG_univ] at this

/-! ### The presentations with `k_e ∈ {1, 2}` are instances of Definition 2.1 -/

include hcub in
theorem gwf_of_wf {P : Pres V N} (hP : WF F P) : GWF F P (fun e ↦ edgeChain F P e.1) where
  ν_eq := hP.ν_eq
  ne_nil e hm := by
    simp only [edgeChain, ite_eq_left hm]; split_ifs <;> simp
  odd e hm x hx := by
    simp only [edgeChain, ite_eq_left hm] at hx
    split_ifs at hx with hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · have hk1 : P.kp e.1 = 1 := (fin2_cases _).resolve_left hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact hP.ε_mate _ e.2.1 hm hk1
  chain_end e hm := by
    simp only [edgeChain, ite_eq_left hm]; split_ifs <;> rfl
  nodup e hm := by
    simp only [edgeChain, ite_eq_left hm]
    split_ifs with hk
    · simp [hP.μ_ne_ν _ _ e.2.1 (F.mate_vs _ e.2.1) hm hk]
    · simp
  new_ne e hm w hw d hd := by
    simp only [edgeChain, ite_eq_left hm] at hw
    split_ifs at hw with hk
    · have : w = P.μ e.1 := by simpa using hw
      subst this
      exact hP.μ_ne_ν _ _ e.2.1 hd hm hk
    · simp at hw
  new_disj e e' hm hm' hne w hw hw' := by
    simp only [edgeChain, ite_eq_left hm] at hw
    split_ifs at hw with hk
    · have : w = P.μ e.1 := by simpa using hw
      subst this
      simp only [edgeChain, ite_eq_left hm'] at hw'
      split_ifs at hw' with hk'
      · simp only [chainTail_cons, chainTail_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw'
        rcases hw' with h | h
        · rcases hP.μ_eq _ _ e.2.1 e'.2.1 hm hm' hk hk' h with h1 | h1
          · exact hne (Subtype.ext h1.symm)
          · have := ed_injective hcub (e := e') (s := 0) (e' := e) (s' := 1)
              (by rw [F.ed_zero, F.ed_one, h1])
            exact absurd this.2 (by decide)
        · exact hP.μ_ne_ν _ _ e.2.1 (F.mate_vs _ e'.2.1) hm hk h
      · simp only [chainTail_cons, chainTail_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw'
        exact hP.μ_ne_ν _ _ e.2.1 (F.mate_vs _ e'.2.1) hm hk hw'
    · simp at hw

include hcub in
theorem HG_edgeChain {P : Pres V N} (hP : WF F P) :
    HG F P (fun e ↦ edgeChain F P e.1) = HH F P := by
  rw [HH_split hcub, HG]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have : gch F (fun e ↦ edgeChain F P e.1) e = edgeChain F P e.1 := by
    unfold gch
    split_ifs with hm
    · rfl
    · have hf : F.mkd e.1 = false := by simpa using hm
      simp [edgeChain, hf]
  rw [this]
  exact chainFrom_edgeChain hP e.2.1 (hcub _ e.2.1)

/-- `Pres.thm22` is the special case `k_e ∈ {1, 2}` of `thm22_general`. -/
example [Infinite N] (F : Frame V) (P : Pres V N) (hcub : F.Cubic) (hcon : F.Connected)
    (hbr : F.Bridgeless) (hP : WF F P) (hs : sgn (HH F P) = 0) : HasECD (HH F P) := by
  rw [← HG_edgeChain hcub hP] at hs ⊢
  exact thm22_general F P _ hcub hcon hbr (gwf_of_wf hcub hP) hs

end Pres

end GraphPuzzles.EvenCycles
