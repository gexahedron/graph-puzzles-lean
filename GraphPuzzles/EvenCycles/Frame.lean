module

public import GraphPuzzles.EvenCycles.Local
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Frames and signed marked line graphs (Definition 2.1)

A *frame* is a graph `S` all of whose vertices have degree `2` or `3`, presented by darts:
every vertex `v` of an ambient type `V` has the three darts `(v, 0), (v, 1), (v, 2)`, the
active vertices form a finite set `vs`, and an involution `mate` pairs the darts of the
edges; a dart fixed by `mate` is *dangling* and stands for the private vertex `p_v` of a
vertex of degree `2`. Marked edges are recorded on their darts.

A *presentation* of a signed marked line graph over a frame names the vertices of `H`
(`ν d` is the incidence vertex of the dart `d`; for an unmarked edge both darts have the
same name `x_e`; for a dangling dart it is the private vertex) and gives the signs.
`τ v i` is the sign of the edge of `T_v` opposite to the dart `(v, i)`. A mark of parity
`kp = 0` consists of two odd digons through the middle vertex `μ d`, a mark of parity
`kp = 1` of one odd digon whose two edges have the signs `ε d` and `ε (mate d)`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

/-- The three darts of a vertex. -/
abbrev Dart (V : Type*) := V × Fin 3

/-- A graph with vertices of degree `2` or `3`, with marked edges. -/
structure Frame (V : Type*) where
  vs : Finset V
  mate : Dart V → Dart V
  mate_mate : ∀ d, mate (mate d) = d
  mate_vs : ∀ d, d.1 ∈ vs → (mate d).1 ∈ vs
  loopless : ∀ d, d.1 ∈ vs → mate d ≠ d → (mate d).1 ≠ d.1
  one_dangling : ∀ v ∈ vs, ∀ i j : Fin 3, mate (v, i) = (v, i) → mate (v, j) = (v, j) → i = j
  mkd : Dart V → Bool
  mkd_mate : ∀ d, mkd (mate d) = mkd d
  mkd_dangling : ∀ d, mkd d = true → mate d ≠ d

namespace Frame

variable {V : Type*} [DecidableEq V] (F : Frame V)

/-- The darts of the active vertices in `X` whose edge leaves `X`. -/
def cut (X : Finset V) : Finset (Dart V) :=
  (X ×ˢ (Finset.univ : Finset (Fin 3))).filter fun d ↦ F.mate d ≠ d ∧ (F.mate d).1 ∉ X

/-- Connectivity: every proper nonempty set of active vertices is left by an edge. -/
def Connected : Prop :=
  F.vs.Nonempty ∧ ∀ X ⊆ F.vs, X.Nonempty → X ≠ F.vs → (F.cut X).Nonempty

/-- No edge forms a cut by itself. -/
def Bridgeless : Prop := ∀ X ⊆ F.vs, (F.cut X).card ≠ 1

/-- `3`-edge-connectivity. -/
def ThreeEC : Prop := ∀ X ⊆ F.vs, X.Nonempty → X ≠ F.vs → 3 ≤ (F.cut X).card

/-- No active dart is dangling. -/
def Cubic : Prop := ∀ d : Dart V, d.1 ∈ F.vs → F.mate d ≠ d

/-- The active vertices of degree three. -/
def deg3 : Finset V := F.vs.filter fun v ↦ ∀ i : Fin 3, F.mate (v, i) ≠ (v, i)

theorem mate_injective : Function.Injective F.mate :=
  Function.LeftInverse.injective F.mate_mate

theorem mate_eq_iff {d d' : Dart V} : F.mate d = d' ↔ d = F.mate d' := by
  constructor
  · rintro rfl; rw [F.mate_mate]
  · rintro rfl; rw [F.mate_mate]

theorem mate_ne_self_of_mate {d : Dart V} (h : F.mate d ≠ d) : F.mate (F.mate d) ≠ F.mate d := by
  rw [F.mate_mate]; exact Ne.symm h

theorem mem_cut {X : Finset V} {d : Dart V} :
    d ∈ F.cut X ↔ d.1 ∈ X ∧ F.mate d ≠ d ∧ (F.mate d).1 ∉ X := by
  simp [cut]

end Frame

/-- The names and signs of a signed marked line graph over a frame. -/
structure Pres (V N : Type*) where
  ν : Dart V → N
  μ : Dart V → N
  τ : V → Fin 3 → F₂
  kp : Dart V → F₂
  ε : Dart V → F₂

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

/-- The presentation describes a signed marked line graph over `F`: names of distinct
vertices of `H` are distinct. -/
structure WF (F : Frame V) (P : Pres V N) : Prop where
  ν_eq : ∀ d d' : Dart V, d.1 ∈ F.vs → d'.1 ∈ F.vs →
    (P.ν d = P.ν d' ↔ d = d' ∨ (d' = F.mate d ∧ F.mate d ≠ d ∧ F.mkd d = false))
  kp_mate : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true → P.kp (F.mate d) = P.kp d
  μ_mate : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true → P.kp d = 0 → P.μ (F.mate d) = P.μ d
  μ_eq : ∀ d d' : Dart V, d.1 ∈ F.vs → d'.1 ∈ F.vs → F.mkd d = true → F.mkd d' = true →
    P.kp d = 0 → P.kp d' = 0 → P.μ d = P.μ d' → d' = d ∨ d' = F.mate d
  μ_ne_ν : ∀ d d' : Dart V, d.1 ∈ F.vs → d'.1 ∈ F.vs → F.mkd d = true → P.kp d = 0 →
    P.μ d ≠ P.ν d'
  ε_mate : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true → P.kp d = 1 →
    P.ε d + P.ε (F.mate d) = 1

/-- The triangle `T_v`. -/
def tri (P : Pres V N) (v : V) : SGraph N :=
  (s(P.ν (v, 1), P.ν (v, 2)), P.τ v 0) ::ₘ (s(P.ν (v, 0), P.ν (v, 2)), P.τ v 1) ::ₘ
    (s(P.ν (v, 0), P.ν (v, 1)), P.τ v 2) ::ₘ 0

/-- The parity `z_v` of the triangle `T_v`. -/
def z (P : Pres V N) (v : V) : F₂ := P.τ v 0 + P.τ v 1 + P.τ v 2

/-- The half of a mark attached at the dart `d`. -/
def hm (F : Frame V) (P : Pres V N) (d : Dart V) : SGraph N :=
  if F.mkd d = true then
    (if P.kp d = 0 then digon (P.ν d) (P.μ d) 0 1 else (s(P.ν d, P.ν (F.mate d)), P.ε d) ::ₘ 0)
  else 0

/-- The part of `H` at an active vertex: its triangle and the halves of marks at its darts. -/
def block (F : Frame V) (P : Pres V N) (v : V) : SGraph N :=
  tri P v + hm F P (v, 0) + hm F P (v, 1) + hm F P (v, 2)

/-- The signed marked line graph. -/
def HH (F : Frame V) (P : Pres V N) : SGraph N := ∑ v ∈ F.vs, block F P v

/-- The mark on the edge of `d`, as a chain from `ν d` to `ν (mate d)`. -/
def edgeChain (F : Frame V) (P : Pres V N) (d : Dart V) : List (F₂ × F₂ × N) :=
  if F.mkd d = true then
    (if P.kp d = 0 then [(0, 1, P.μ d), (0, 1, P.ν (F.mate d))]
      else [(P.ε d, P.ε (F.mate d), P.ν (F.mate d))])
  else []

theorem tri_rot (P : Pres V N) (v : V) (i : Fin 3) :
    tri P v = (s(P.ν (v, i + 1), P.ν (v, i + 2)), P.τ v i) ::ₘ
      (s(P.ν (v, i), P.ν (v, i + 2)), P.τ v (i + 1)) ::ₘ
      (s(P.ν (v, i), P.ν (v, i + 1)), P.τ v (i + 2)) ::ₘ 0 := by
  fin_cases i
  · rfl
  · simp only [tri, Fin.mk_one, Fin.isValue]
    have h1 : (1 : Fin 3) + 1 = 2 := rfl
    have h2 : (1 : Fin 3) + 2 = 0 := rfl
    rw [h1, h2, Sym2.eq_swap (a := P.ν (v, 2)), Sym2.eq_swap (a := P.ν (v, 1)) (b := P.ν (v, 0))]
    mabel
  · simp only [tri, Fin.reduceFinMk, Fin.isValue]
    have h1 : (2 : Fin 3) + 1 = 0 := rfl
    have h2 : (2 : Fin 3) + 2 = 1 := rfl
    rw [h1, h2, Sym2.eq_swap (a := P.ν (v, 2)) (b := P.ν (v, 0)),
      Sym2.eq_swap (a := P.ν (v, 2)) (b := P.ν (v, 1))]
    mabel

theorem z_rot (P : Pres V N) (v : V) (i : Fin 3) :
    z P v = P.τ v i + P.τ v (i + 1) + P.τ v (i + 2) := by
  fin_cases i
  · rfl
  · show _ = P.τ v 1 + P.τ v 2 + P.τ v 0; simp only [z]; abel
  · show _ = P.τ v 2 + P.τ v 0 + P.τ v 1; simp only [z]; abel

theorem sgn_tri (P : Pres V N) (v : V) : sgn (tri P v) = z P v := by
  simp [tri, z, sgn]; abel

theorem block_rot (F : Frame V) (P : Pres V N) (v : V) (i : Fin 3) :
    block F P v = tri P v + hm F P (v, i) + hm F P (v, i + 1) + hm F P (v, i + 2) := by
  fin_cases i
  · rfl
  · show _ = tri P v + hm F P (v, 1) + hm F P (v, 2) + hm F P (v, 0)
    simp only [block]; abel
  · show _ = tri P v + hm F P (v, 2) + hm F P (v, 0) + hm F P (v, 1)
    simp only [block]; abel

theorem fin3_cases (i : Fin 3) (j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

theorem fin3_ne (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by
  fin_cases i <;> decide

theorem hm_of_not_mk {F : Frame V} (P : Pres V N) {d : Dart V} (h : F.mkd d = false) :
    hm F P d = 0 := by simp [hm, h]

/-- The two halves of a mark form the mark, a chain from `ν d` to `ν (mate d)`. -/
theorem chainFrom_edgeChain {F : Frame V} {P : Pres V N} (hP : WF F P) {d : Dart V}
    (hd : d.1 ∈ F.vs) (_hnd : F.mate d ≠ d) :
    chainFrom (P.ν d) (edgeChain F P d) = hm F P d + hm F P (F.mate d) := by
  by_cases hm' : F.mkd d = true
  · have hm'' : F.mkd (F.mate d) = true := by rw [F.mkd_mate]; exact hm'
    by_cases hk : P.kp d = 0
    · have hk' : P.kp (F.mate d) = 0 := by rw [hP.kp_mate d hd hm']; exact hk
      simp only [edgeChain, hm', hk, ite_true, chainFrom_cons, chainFrom_nil, add_zero, hm, hm'',
        hk', hP.μ_mate d hd hm' hk]
      rw [digon_swap (P.μ d)]
    · have hk1 : P.kp d = 1 := F₂_eq_add_one_of_ne _ _ hk |>.trans (by decide)
      have hk' : P.kp (F.mate d) ≠ 0 := by rw [hP.kp_mate d hd hm']; exact hk
      simp only [edgeChain, hm', hk, ite_true, ite_false, chainFrom_cons, chainFrom_nil, add_zero,
        hm, hm'', hk', F.mate_mate, digon]
      rw [Sym2.eq_swap (a := P.ν (F.mate d))]
      mabel
  · have hf : F.mkd d = false := by simpa using hm'
    have hf' : F.mkd (F.mate d) = false := by rw [F.mkd_mate]; exact hf
    simp [edgeChain, hf, hm, hf']

theorem chainEnd_edgeChain {F : Frame V} {P : Pres V N} (hP : WF F P) {d : Dart V}
    (hd : d.1 ∈ F.vs) (hnd : F.mate d ≠ d) :
    chainEnd (P.ν d) (edgeChain F P d) = P.ν (F.mate d) := by
  by_cases hm' : F.mkd d = true
  · by_cases hk : P.kp d = 0 <;> simp [edgeChain, hm', hk]
  · have hf : F.mkd d = false := by simpa using hm'
    simp only [edgeChain, hf, Bool.false_eq_true, ite_false, chainEnd_nil]
    exact (hP.ν_eq d (F.mate d) hd (F.mate_vs d hd)).mpr (Or.inr ⟨rfl, hnd, hf⟩)

theorem chainParity_edgeChain {F : Frame V} {P : Pres V N} (hP : WF F P) {d : Dart V}
    (hd : d.1 ∈ F.vs) : chainParity (edgeChain F P d) = if F.mkd d = true then P.kp d else 0 := by
  by_cases hm' : F.mkd d = true
  · by_cases hk : P.kp d = 0
    · simp [edgeChain, hm', hk, F₂_add_self]
    · have hk1 : P.kp d = 1 := F₂_eq_add_one_of_ne _ _ hk |>.trans (by decide)
      simp [edgeChain, hm', hP.ε_mate d hd hm' hk1, hk1]
  · simp [edgeChain, hm']

theorem hasOddDigon_edgeChain {F : Frame V} {P : Pres V N} (hP : WF F P) {d : Dart V}
    (hd : d.1 ∈ F.vs) (hm' : F.mkd d = true) : HasOddDigon (edgeChain F P d) := by
  by_cases hk : P.kp d = 0
  · exact ⟨(0, 1, P.μ d), by simp [edgeChain, hm', hk], by simp⟩
  · have hk1 : P.kp d = 1 := F₂_eq_add_one_of_ne _ _ hk |>.trans (by decide)
    refine ⟨(P.ε d, P.ε (F.mate d), P.ν (F.mate d)), by simp [edgeChain, hm', hk], ?_⟩
    intro h
    have := hP.ε_mate d hd hm' hk1
    simp only at h
    rw [← h, F₂_add_self] at this
    exact zero_ne_one this

theorem chainTail_edgeChain (F : Frame V) (P : Pres V N) (d : Dart V) :
    chainTail (edgeChain F P d) =
      if F.mkd d = true then (if P.kp d = 0 then [P.μ d, P.ν (F.mate d)] else [P.ν (F.mate d)])
      else [] := by
  by_cases hm' : F.mkd d = true
  · by_cases hk : P.kp d = 0 <;> simp [edgeChain, hm', hk, chainTail]
  · simp [edgeChain, hm']

/-! ### Which vertices of `H` occur in a block -/

theorem vmem_tri {P : Pres V N} {v : V} {n : N} (h : VMem n (tri P v)) :
    ∃ i : Fin 3, n = P.ν (v, i) := by
  simp only [tri, vmem_cons, not_vmem_zero, or_false, Sym2.mem_iff] at h
  rcases h with (h | h) | (h | h) | (h | h)
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨0, h⟩
  · exact ⟨2, h⟩
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

theorem vmem_hm {F : Frame V} {P : Pres V N} {d : Dart V} {n : N} (h : VMem n (hm F P d)) :
    F.mkd d = true ∧ (n = P.ν d ∨ (P.kp d = 0 ∧ n = P.μ d) ∨ (P.kp d ≠ 0 ∧ n = P.ν (F.mate d))) := by
  by_cases hm' : F.mkd d = true
  · refine ⟨hm', ?_⟩
    by_cases hk : P.kp d = 0
    · simp only [hm, hm', hk, ite_true] at h
      rcases vmem_digon h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hk, h⟩)
    · simp only [hm, hm', hk, ite_true, ite_false, vmem_cons, not_vmem_zero, or_false,
        Sym2.mem_iff] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hk, h⟩)
  · simp only [hm, hm', Bool.false_eq_true, ite_false] at h
    exact absurd h not_vmem_zero

theorem vmem_block {F : Frame V} {P : Pres V N} {v : V} {n : N} (h : VMem n (block F P v)) :
    ∃ i : Fin 3, n = P.ν (v, i) ∨ (F.mkd (v, i) = true ∧ P.kp (v, i) = 0 ∧ n = P.μ (v, i)) ∨
      (F.mkd (v, i) = true ∧ n = P.ν (F.mate (v, i))) := by
  simp only [block, vmem_add] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨i, hi⟩ := vmem_tri h; exact ⟨i, Or.inl hi⟩
  all_goals
    obtain ⟨hmk, h | ⟨hk, h⟩ | ⟨-, h⟩⟩ := vmem_hm h
    · exact ⟨_, Or.inl h⟩
    · exact ⟨_, Or.inr (Or.inl ⟨hmk, hk, h⟩)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨hmk, h⟩)⟩

theorem vmem_finset_sum {ι : Type*} {s : Finset ι} {f : ι → SGraph N} {n : N}
    (h : VMem n (∑ i ∈ s, f i)) : ∃ i ∈ s, VMem n (f i) := by
  obtain ⟨e, he, hn⟩ := h
  obtain ⟨i, hi, hei⟩ := Multiset.mem_sum.mp he
  exact ⟨i, hi, e, hei, hn⟩

end Pres

end GraphPuzzles.EvenCycles
