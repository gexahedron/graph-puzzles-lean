module

public import GraphPuzzles.CompatibleDecompositions.FaceLocal
public import GraphPuzzles.CompatibleDecompositions.CycleCx

@[expose] public section

/-!
# Listing the components of `Γ`

`Γ` has maximum degree two, so a component is a path or a cycle.  We list it by a maximal
chain grown from a position `s`: the list `h :: R'` ends at `s`, consecutive entries are
adjacent, and every adjacency between its entries is consecutive or joins the head `h` to `s`
(`RChain`).  If `s` has at most one neighbour, or the component is a cycle, a maximal chain
covers the component (`RChain.toFinset_eq`).  This gives

* for a path component, a duplicate-free list `L` of its positions with `Γ`-adjacency equal to
  consecutiveness in `L` (`exists_path_listing`), as used in Proposition 3.3;
* for a cycle component of length at least four, the predicate `IsCyc` of Section 3
  (`isCyc_comp`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {T : TransitionSystem G}

namespace TransitionSystem

variable (T) in
/-- A chain `h :: R'` grown from `s`. -/
structure RChain (s h : E) (R' : List E) : Prop where
  nodup : (h :: R').Nodup
  chain : ∀ u v, adjL (h :: R') u v → T.conflict.Adj u v
  ends : ∃ A, h :: R' = A ++ [s]
  memComp : ∀ x ∈ h :: R', x ∈ T.comp s
  sat : ∀ x ∈ h :: R', x ≠ h → x ≠ s → ∀ v, T.conflict.Adj x v → v ∈ h :: R'
  adj : ∀ x ∈ h :: R', ∀ v ∈ h :: R', T.conflict.Adj x v →
    adjL (h :: R') x v ∨ (x = h ∧ v = s) ∨ (x = s ∧ v = h)

theorem rchain_base (s : E) : T.RChain s s [] where
  nodup := List.nodup_singleton s
  chain u v h := absurd h (adjL_single _ _ _)
  ends := ⟨[], rfl⟩
  memComp x hx := by rw [List.mem_singleton.mp hx]; exact T.mem_comp_self s
  sat x hx hxh := absurd (List.mem_singleton.mp hx) hxh
  adj x hx v hv hxv := by
    rw [List.mem_singleton.mp hx, List.mem_singleton.mp hv] at hxv
    exact absurd hxv (T.conflict.loopless.irrefl _)

theorem RChain.head_eq_of_nil {s h : E} (hR : T.RChain s h []) : h = s := by
  obtain ⟨A, hA⟩ := hR.ends
  rcases A with _ | ⟨a, A⟩
  · simpa using hA
  · have := congrArg List.length hA
    simp at this

/-- The entry before `s` in a chain with at least two entries. -/
theorem RChain.exists_prev {s h : E} {R' : List E} (hR : T.RChain s h R') (hne : R' ≠ []) :
    ∃ t ∈ h :: R', adjL (h :: R') t s := by
  obtain ⟨A, hA⟩ := hR.ends
  rcases List.eq_nil_or_concat A with rfl | ⟨A', t, rfl⟩
  · simp only [List.nil_append, List.cons.injEq] at hA
    exact absurd hA.2 hne
  · rw [List.concat_eq_append] at hA
    refine ⟨t, by rw [hA]; simp, ?_⟩
    rw [hA, List.append_assoc]
    exact adjL_infix A' []

theorem RChain.step {s h : E} {R' : List E} (hR : T.RChain s h R') {y : E}
    (hy : y ∉ h :: R') (hhy : T.conflict.Adj h y) : T.RChain s y (h :: R') where
  nodup := List.nodup_cons.mpr ⟨hy, hR.nodup⟩
  chain u v huv := by
    rcases adjL_cons_cons.mp huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h'
    · exact hhy.symm
    · exact hhy
    · exact hR.chain u v h'
  ends := by
    obtain ⟨A, hA⟩ := hR.ends
    exact ⟨y :: A, by rw [hA]; rfl⟩
  memComp x hx := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact T.mem_comp_of_adj (hR.memComp h List.mem_cons_self) hhy
    · exact hR.memComp x hx
  sat x hx hxy hxs v hxv := by
    have hxR : x ∈ h :: R' := (List.mem_cons.mp hx).resolve_left hxy
    by_cases hxh : x = h
    · subst hxh
      rcases R' with _ | ⟨h', R''⟩
      · exact absurd hR.head_eq_of_nil hxs
      · have hxh' : T.conflict.Adj x h' :=
          hR.chain x h' (adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
        have hh'y : h' ≠ y := fun e ↦ hy (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rcases (T.adj_iff_of_two hh'y hxh' hhy).mp hxv with rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hR.sat x hxR hxh hxs v hxv)
  adj x hx v hv hxv := by
    have hsR : s ∈ h :: R' := by obtain ⟨A, hA⟩ := hR.ends; rw [hA]; simp
    rcases List.mem_cons.mp hx with rfl | hxR <;> rcases List.mem_cons.mp hv with rfl | hvR
    · exact absurd hxv (T.conflict.loopless.irrefl _)
    · -- `x = y` is the new head
      by_cases hvh : v = h
      · subst hvh; exact Or.inl (adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
      · by_cases hvs : v = s
        · exact Or.inr (Or.inl ⟨rfl, hvs⟩)
        · exact absurd (hR.sat v hvR hvh hvs x hxv.symm) hy
    · by_cases hxh : x = h
      · subst hxh; exact Or.inl (adjL_cons_cons.mpr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
      · by_cases hxs : x = s
        · exact Or.inr (Or.inr ⟨hxs, rfl⟩)
        · exact absurd (hR.sat x hxR hxh hxs v hxv) hy
    · have hclose : T.conflict.Adj h s → adjL (h :: R') h s := by
        intro hhs
        rcases R' with _ | ⟨h', R''⟩
        · exact absurd hhs (by rw [hR.head_eq_of_nil]; exact T.conflict.loopless.irrefl _)
        · have hhh' : T.conflict.Adj h h' :=
            hR.chain h h' (adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          have hh'y : h' ≠ y := fun e ↦ hy (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hsy : s ≠ y := fun e ↦ hy (e ▸ hsR)
          have hh's : h' = s := by
            by_contra hne
            exact hsy (T.three_nbrs hhh' hhy hhs hh'y hne).symm
          rw [← hh's]
          exact adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      rcases hR.adj x hxR v hvR hxv with h' | ⟨hx, hv⟩ | ⟨hx, hv⟩
      · exact Or.inl (adjL_cons_of h')
      · rw [hx, hv] at hxv ⊢
        exact Or.inl (adjL_cons_of (hclose hxv))
      · rw [hx, hv] at hxv ⊢
        exact Or.inl (adjL_cons_of (adjL_symm (hclose hxv.symm)))

/-- A maximal chain grown from `s`. -/
theorem exists_maximal_rchain (s : E) :
    ∃ h R', T.RChain s h R' ∧ ∀ v, T.conflict.Adj h v → v ∈ h :: R' := by
  have key : ∀ k : ℕ, ∀ h R', T.RChain s h R' → Fintype.card E - R'.length ≤ k →
      ∃ h R', T.RChain s h R' ∧ ∀ v, T.conflict.Adj h v → v ∈ h :: R' := by
    intro k
    induction k with
    | zero =>
      intro h R' hR hk
      refine ⟨h, R', hR, fun v hv ↦ ?_⟩
      by_contra hvR
      have := (hR.step hvR hv).nodup.length_le_card
      simp only [List.length_cons] at this
      omega
    | succ k ih =>
      intro h R' hR hk
      by_cases hmax : ∀ v, T.conflict.Adj h v → v ∈ h :: R'
      · exact ⟨h, R', hR, hmax⟩
      · push Not at hmax
        obtain ⟨v, hv, hvR⟩ := hmax
        have hlen := (hR.step hvR hv).nodup.length_le_card
        simp only [List.length_cons] at hlen
        exact ih v (h :: R') (hR.step hvR hv) (by simp only [List.length_cons]; omega)
  exact key (Fintype.card E) s [] (rchain_base s) (by simp)

/-- A maximal chain is closed if `s` has at most one neighbour or the component is a cycle. -/
theorem RChain.isClosed {s h : E} {R' : List E} (hR : T.RChain s h R')
    (hmax : ∀ v, T.conflict.Adj h v → v ∈ h :: R')
    (hs : (T.nbrs s).card ≤ 1 ∨ T.IsCycleComp s) : T.IsClosed (h :: R').toFinset := by
  classical
  have hsR : s ∈ h :: R' := by obtain ⟨A, hA⟩ := hR.ends; rw [hA]; simp
  -- all positions other than `s` have their neighbours in the chain
  have hother : ∀ x ∈ h :: R', x ≠ s → ∀ v, T.conflict.Adj x v → v ∈ h :: R' := by
    intro x hx hxs v hxv
    by_cases hxh : x = h
    · subst hxh; exact hmax v hxv
    · exact hR.sat x hx hxh hxs v hxv
  -- `s` has its neighbours in the chain
  have hsclosed : ∀ v, T.conflict.Adj s v → v ∈ h :: R' := by
    intro v hsv
    by_cases hsh : s = h
    · subst hsh; exact hmax v hsv
    have hne : R' ≠ [] := fun e ↦ hsh (by subst e; exact hR.head_eq_of_nil.symm)
    obtain ⟨t, htR, hts⟩ := hR.exists_prev hne
    have hst : T.conflict.Adj s t := (hR.chain t s hts).symm
    rcases hs with hs | hcyc
    · -- at most one neighbour
      by_contra hvR
      have hvt : v ≠ t := fun e ↦ hvR (e ▸ htR)
      have hsub : ({v, t} : Finset E) ⊆ T.nbrs s := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact (T.mem_nbrs).mpr (by assumption)
      have := (card_le_card hsub).trans hs
      rw [card_pair hvt] at this
      omega
    · -- handshake parity on the chain
      by_contra hvR
      set S := (h :: R').toFinset with hS
      have hcomp : ∀ x ∈ S, x ∈ T.comp s := fun x hx ↦ hR.memComp x (List.mem_toFinset.mp hx)
      have hfx : ∀ x ∈ S, x ≠ s → (S.filter (T.conflict.Adj x)).card = 2 := by
        intro x hx hxs
        have : S.filter (T.conflict.Adj x) = T.nbrs x := by
          ext z
          simp only [Finset.mem_filter, T.mem_nbrs]
          constructor
          · exact fun h' ↦ h'.2
          · intro h'
            exact ⟨List.mem_toFinset.mpr (hother x (List.mem_toFinset.mp hx) hxs z h'), h'⟩
        rw [this]; exact hcyc x (hcomp x hx)
      have hfs : (S.filter (T.conflict.Adj s)).card = 1 := by
        have hsub : S.filter (T.conflict.Adj s) ⊆ (T.nbrs s).erase v := by
          intro z hz
          obtain ⟨hzS, hsz⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_erase.mpr ⟨?_, (T.mem_nbrs).mpr hsz⟩
          rintro rfl; exact hvR (List.mem_toFinset.mp hzS)
        have h1 := card_le_card hsub
        rw [card_erase_of_mem ((T.mem_nbrs).mpr hsv), hcyc s (T.mem_comp_self s)] at h1
        have h2 : 1 ≤ (S.filter (T.conflict.Adj s)).card :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htR, hst⟩⟩
        omega
      have hsum := T.even_sum_card_adj S
      have hsS : s ∈ S := List.mem_toFinset.mpr hsR
      rw [← Finset.add_sum_erase S _ hsS, hfs,
        Finset.sum_congr rfl (fun x hx ↦ hfx x (Finset.mem_of_mem_erase hx)
          (Finset.ne_of_mem_erase hx)), Finset.sum_const, smul_eq_mul] at hsum
      exact (Nat.not_even_iff_odd.mpr ⟨_, by ring⟩) hsum
  intro x hx v hxv
  rw [List.mem_toFinset] at hx ⊢
  by_cases hxs : x = s
  · subst hxs; exact hsclosed v hxv
  · exact hother x hx hxs v hxv

theorem RChain.toFinset_eq {s h : E} {R' : List E} (hR : T.RChain s h R')
    (hmax : ∀ v, T.conflict.Adj h v → v ∈ h :: R')
    (hs : (T.nbrs s).card ≤ 1 ∨ T.IsCycleComp s) : (h :: R').toFinset = T.comp s := by
  have hsR : s ∈ h :: R' := by obtain ⟨A, hA⟩ := hR.ends; rw [hA]; simp
  refine Subset.antisymm (fun x hx ↦ hR.memComp x (List.mem_toFinset.mp hx)) ?_
  exact T.comp_subset_of_closed (List.mem_toFinset.mpr hsR) (hR.isClosed hmax hs)

/-- **Path components are listed by a duplicate-free list.** -/
theorem exists_path_listing (e : E) (hpath : ¬ T.IsCycleComp e) :
    ∃ L : List E, L.Nodup ∧ L.toFinset = T.comp e ∧
      ∀ u ∈ T.comp e, ∀ v ∈ T.comp e, (T.conflict.Adj u v ↔ adjL L u v) := by
  unfold IsCycleComp at hpath
  push Not at hpath
  obtain ⟨s, hsC, hs2⟩ := hpath
  have hs1 : (T.nbrs s).card ≤ 1 := by have := T.card_nbrs_le_two s; omega
  rw [← T.comp_eq_of_mem hsC]
  obtain ⟨h, R', hR, hmax⟩ := exists_maximal_rchain (T := T) s
  refine ⟨h :: R', hR.nodup, hR.toFinset_eq hmax (Or.inl hs1), fun u hu v hv ↦ ?_⟩
  rw [← hR.toFinset_eq hmax (Or.inl hs1), List.mem_toFinset] at hu hv
  have hclose : T.conflict.Adj h s → adjL (h :: R') h s := by
    intro hhs
    by_cases hsh : s = h
    · rw [hsh] at hhs; exact absurd hhs (T.conflict.loopless.irrefl _)
    have hne : R' ≠ [] := fun e ↦ hsh (by subst e; exact hR.head_eq_of_nil.symm)
    obtain ⟨t, htR, hts⟩ := hR.exists_prev hne
    have hst : T.conflict.Adj s t := (hR.chain t s hts).symm
    have hth : t = h := by
      by_contra hne'
      have hsub : ({t, h} : Finset E) ⊆ T.nbrs s := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact (T.mem_nbrs).mpr hst
        · rw [hz]; exact (T.mem_nbrs).mpr hhs.symm
      have := (card_le_card hsub).trans hs1
      rw [card_pair hne'] at this
      omega
    have hts' := hts
    rw [hth] at hts'
    exact hts'
  refine ⟨fun huv ↦ ?_, hR.chain u v⟩
  rcases hR.adj u hu v hv huv with h' | ⟨hx, hv'⟩ | ⟨hx, hv'⟩
  · exact h'
  · rw [hx, hv'] at huv ⊢; exact hclose huv
  · rw [hx, hv'] at huv ⊢; exact adjL_symm (hclose huv.symm)

/-- **Cycle components of length at least four satisfy `IsCyc`.** -/
theorem isCyc_comp (e : E) (hcyc : T.IsCycleComp e) (h4 : 4 ≤ (T.comp e).card) :
    IsCyc T.conflict.Adj (T.comp e) := by
  intro s hsC
  have hcs : T.IsCycleComp s := by
    intro f hf; rw [T.comp_eq_of_mem hsC] at hf; exact hcyc f hf
  have hCs : T.comp s = T.comp e := T.comp_eq_of_mem hsC
  obtain ⟨h, R', hR, hmax⟩ := exists_maximal_rchain (T := T) s
  have hfin := hR.toFinset_eq hmax (Or.inr hcs)
  have hlen : (h :: R').length = (T.comp e).card := by
    rw [← hCs, ← hfin, List.toFinset_card_of_nodup hR.nodup]
  obtain ⟨A, hA⟩ := hR.ends
  -- the closing adjacency `h — s`
  have hclose : T.conflict.Adj h s := by
    obtain ⟨a, b, hab, hnb⟩ := Finset.card_eq_two.mp (hcs h (hR.memComp h List.mem_cons_self))
    have ha : T.conflict.Adj h a := (T.mem_nbrs).mp (by rw [hnb]; simp)
    have hb : T.conflict.Adj h b := (T.mem_nbrs).mp (by rw [hnb]; simp)
    have key : ∀ z, T.conflict.Adj h z → z ∈ R'.take 1 ∨ z = s := by
      intro z hz
      rcases hR.adj h List.mem_cons_self z (hmax z hz) hz with h' | ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨N, rfl⟩ := adjL_head hR.nodup h'
        left; simp
      · right; rfl
      · exact absurd hz (T.conflict.loopless.irrefl _)
    rcases key a ha with hat | rfl
    · rcases key b hb with hbt | rfl
      · exfalso
        rcases R' with _ | ⟨r, R''⟩
        · simp at hat
        · simp at hat hbt; exact hab (hat.trans hbt.symm)
      · exact hb
    · exact ha
  -- the listing `s, h, M, b`
  rcases R' with _ | ⟨r, R''⟩
  · simp at hlen; omega
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A = h :: A₁ := by
    rcases A with _ | ⟨a, A₁⟩
    · simp at hA
    · simp only [List.cons_append, List.cons.injEq] at hA
      exact ⟨A₁, by rw [hA.1]⟩
  subst hA₁
  simp only [List.cons_append, List.cons.injEq, true_and] at hA
  -- `A₁` has at least two entries
  have hA₁len : 2 ≤ A₁.length := by
    have := congrArg List.length hA
    simp only [List.length_cons, List.length_append, List.length_nil] at this hlen
    omega
  obtain ⟨M, b, hMb⟩ : ∃ M b, A₁ = M ++ [b] := by
    rcases List.eq_nil_or_concat A₁ with rfl | ⟨M, b, rfl⟩
    · simp at hA₁len
    · exact ⟨M, b, List.concat_eq_append⟩
  subst hMb
  have hM : M ≠ [] := by
    rintro rfl; simp at hA₁len
  have hRe : h :: r :: R'' = h :: (M ++ [b, s]) := by
    rw [hA]; simp
  refine ⟨h, b, M, hM, ?_, ?_, ?_⟩
  · have hnd := hR.nodup
    rw [hRe] at hnd
    have hp : (s :: h :: (M ++ [b])).Perm (h :: (M ++ [b, s])) := by
      have : h :: (M ++ [b, s]) = (h :: (M ++ [b])) ++ [s] := by simp
      rw [this]
      exact (List.perm_append_comm (l₁ := [s])).trans (by simp)
    exact hp.nodup_iff.mpr hnd
  · rw [← hCs, ← hfin, hRe]
    ext x; simp; tauto
  · intro u hu v hv
    rw [← hCs, ← hfin, List.mem_toFinset] at hu hv
    have e : s :: h :: (M ++ [b, s]) = s :: (h :: r :: R'') := by rw [hRe]
    rw [e, adjL_cons_cons]
    constructor
    · intro huv
      rcases hR.adj u hu v hv huv with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr h'
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h')
      · exact hclose.symm
      · exact hclose
      · exact hR.chain u v h'

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
