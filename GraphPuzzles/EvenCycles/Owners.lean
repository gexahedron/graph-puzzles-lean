module

public import GraphPuzzles.EvenCycles.Suppress

@[expose] public section

/-!
# Which darts own a vertex of a signed marked line graph

Every vertex of `H` is named by one dart or by the two darts of one edge of the frame:
`ν d` is the incidence vertex of `d`, `μ d` the middle vertex of a mark of two digons.
`Owns F P d n` says that `n` occurs in the part of `H` contributed by the dart `d`. Two darts
own a common name only if they are equal or mates (`owns_unique`). This locality is what
makes the surgeries of the induction keep cycles cycles.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

/-- The names of `H` contributed by the dart `d`. -/
def Owns (F : Frame V) (P : Pres V N) (d : Dart V) (n : N) : Prop :=
  n = P.ν d ∨ (F.mkd d = true ∧ P.kp d = 0 ∧ n = P.μ d) ∨ (F.mkd d = true ∧ n = P.ν (F.mate d))

variable {F : Frame V} {P : Pres V N}

theorem owns_ν_self (d : Dart V) : Owns F P d (P.ν d) := Or.inl rfl

theorem owns_of_vmem_hm {d : Dart V} {n : N} (h : VMem n (hm F P d)) : Owns F P d n := by
  obtain ⟨hmk, h | ⟨hk, h⟩ | ⟨-, h⟩⟩ := vmem_hm h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hmk, hk, h⟩)
  · exact Or.inr (Or.inr ⟨hmk, h⟩)

theorem owns_of_vmem_tri {x : V} {n : N} (h : VMem n (tri P x)) : ∃ i, Owns F P (x, i) n := by
  obtain ⟨i, hi⟩ := vmem_tri h
  exact ⟨i, Or.inl hi⟩

theorem owns_of_vmem_block {x : V} {n : N} (h : VMem n (block F P x)) :
    ∃ i, Owns F P (x, i) n := by
  simp only [block, vmem_add] at h
  rcases h with ((h | h) | h) | h
  · exact owns_of_vmem_tri h
  all_goals exact ⟨_, owns_of_vmem_hm h⟩

theorem owns_ν (hP : WF F P) {d d' : Dart V} (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs)
    (h : Owns F P d' (P.ν d)) : d' = d ∨ d' = F.mate d := by
  rcases h with h | ⟨hmk, hk, h⟩ | ⟨hmk, h⟩
  · rcases (hP.ν_eq d d' hd hd').mp h with h | ⟨h, -⟩
    · exact Or.inl h.symm
    · exact Or.inr h
  · exact absurd h.symm (hP.μ_ne_ν d' d hd' hd hmk hk)
  · rcases (hP.ν_eq d (F.mate d') hd (F.mate_vs _ hd')).mp h with h | ⟨h, -⟩
    · right; rw [h, F.mate_mate]
    · left; exact F.mate_injective h

theorem owns_μ (hP : WF F P) {d d' : Dart V} (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs)
    (hmk : F.mkd d = true) (hk : P.kp d = 0) (h : Owns F P d' (P.μ d)) :
    d' = d ∨ d' = F.mate d := by
  rcases h with h | ⟨hmk', hk', h⟩ | ⟨hmk', h⟩
  · exact absurd h (hP.μ_ne_ν d d' hd hd' hmk hk)
  · exact hP.μ_eq d d' hd hd' hmk hmk' hk hk' h
  · exact absurd h (hP.μ_ne_ν d (F.mate d') hd (F.mate_vs _ hd') hmk hk)

/-- Two darts owning a common name are equal or mates. -/
theorem owns_unique (hP : WF F P) {d d' : Dart V} {n : N} (hd : d.1 ∈ F.vs)
    (hd' : d'.1 ∈ F.vs) (h : Owns F P d n) (h' : Owns F P d' n) : d' = d ∨ d' = F.mate d := by
  rcases h with rfl | ⟨hmk, hk, rfl⟩ | ⟨hmk, rfl⟩
  · exact owns_ν hP hd hd' h'
  · exact owns_μ hP hd hd' hmk hk h'
  · rcases owns_ν hP (F.mate_vs _ hd) hd' h' with h | h
    · exact Or.inr h
    · left; rw [h, F.mate_mate]

theorem owns_mate_iff {d : Dart V} {n : N} (hP : WF F P) (hd : d.1 ∈ F.vs) (hnd : F.mate d ≠ d) :
    Owns F P (F.mate d) n ↔ Owns F P d n := by
  have key : ∀ d : Dart V, d.1 ∈ F.vs → F.mate d ≠ d → Owns F P (F.mate d) n → Owns F P d n := by
    intro d hd hnd h
    rcases h with rfl | ⟨hmk, hk, rfl⟩ | ⟨hmk, rfl⟩
    · by_cases hm : F.mkd d = true
      · exact Or.inr (Or.inr ⟨hm, rfl⟩)
      · left
        refine ((hP.ν_eq d (F.mate d) hd (F.mate_vs _ hd)).mpr (Or.inr ⟨rfl, hnd, ?_⟩)).symm
        simpa using hm
    · rw [F.mkd_mate] at hmk
      rw [hP.kp_mate d hd hmk] at hk
      exact Or.inr (Or.inl ⟨hmk, hk, hP.μ_mate d hd hmk hk⟩)
    · rw [F.mate_mate]; exact Or.inl rfl
  refine ⟨key d hd hnd, fun h ↦ ?_⟩
  have h' : Owns F P (F.mate (F.mate d)) n := by rw [F.mate_mate]; exact h
  exact key (F.mate d) (F.mate_vs _ hd) (F.mate_ne_self_of_mate hnd) h'

/-- The vertices of the mark on the edge of `d`, from `ν d` to `ν (mate d)`. -/
def nodes (F : Frame V) (P : Pres V N) (d : Dart V) : List N :=
  P.ν d :: chainTail (edgeChain F P d)

theorem owns_of_mem_nodes {d : Dart V} {n : N} (h : n ∈ nodes F P d) : Owns F P d n := by
  simp only [nodes, chainTail_edgeChain, List.mem_cons] at h
  rcases h with rfl | h
  · exact Or.inl rfl
  · by_cases hm : F.mkd d = true
    · by_cases hk : P.kp d = 0
      · simp only [hm, hk, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact Or.inr (Or.inl ⟨hm, hk, rfl⟩)
        · exact Or.inr (Or.inr ⟨hm, rfl⟩)
      · simp only [hm, hk, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        exact Or.inr (Or.inr ⟨hm, rfl⟩)
    · simp [hm] at h

theorem nodes_nodup (hP : WF F P) {d : Dart V} (hd : d.1 ∈ F.vs) (hnd : F.mate d ≠ d) :
    (nodes F P d).Nodup := by
  have hne : F.mkd d = true → P.ν d ≠ P.ν (F.mate d) := by
    intro hm he
    rcases (hP.ν_eq d (F.mate d) hd (F.mate_vs _ hd)).mp he with h | ⟨-, -, h⟩
    · exact hnd h.symm
    · rw [hm] at h; exact absurd h (by decide)
  simp only [nodes, chainTail_edgeChain]
  by_cases hm : F.mkd d = true
  · by_cases hk : P.kp d = 0
    · simp only [hm, hk, ite_true, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true]
      refine ⟨⟨fun h ↦ hP.μ_ne_ν d d hd hd hm hk h.symm, hne hm⟩,
        hP.μ_ne_ν d (F.mate d) hd (F.mate_vs _ hd) hm hk, not_false⟩
    · simp only [hm, hk, ite_true, ite_false, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true]
      exact ⟨hne hm, not_false⟩
  · simp [hm]

theorem nodes_head (d : Dart V) : (nodes F P d).head? = some (P.ν d) := rfl

theorem chainEnd_eq_nodes_getLast (hP : WF F P) {d : Dart V} (hd : d.1 ∈ F.vs)
    (hnd : F.mate d ≠ d) : P.ν (F.mate d) ∈ nodes F P d := by
  rw [← chainEnd_edgeChain hP hd hnd]
  by_cases h : edgeChain F P d = []
  · rw [h]; simp [nodes]
  · exact List.mem_cons_of_mem _ (chainEnd_mem_tail _ h)

/-! ### Congruence of blocks -/

theorem hm_congr {F F' : Frame V} {P P' : Pres V N} {d : Dart V} (h1 : F'.mkd d = F.mkd d)
    (h2 : P'.ν d = P.ν d) (h3 : P'.kp d = P.kp d) (h4 : P'.μ d = P.μ d) (h5 : P'.ε d = P.ε d)
    (h6 : P'.ν (F'.mate d) = P.ν (F.mate d)) : hm F' P' d = hm F P d := by
  simp only [hm, h1, h2, h3, h4, h5, h6]

theorem tri_congr {P P' : Pres V N} {x : V} (h : ∀ i, P'.ν (x, i) = P.ν (x, i))
    (hτ : P'.τ x = P.τ x) : tri P' x = tri P x := by
  simp only [tri, h, hτ]

theorem block_congr {F F' : Frame V} {P P' : Pres V N} {x : V}
    (h : ∀ i, hm F' P' (x, i) = hm F P (x, i)) (ht : tri P' x = tri P x) :
    block F' P' x = block F P x := by
  simp only [block, h, ht]

end Pres

end GraphPuzzles.EvenCycles
