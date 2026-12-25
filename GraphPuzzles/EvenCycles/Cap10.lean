module

public import GraphPuzzles.EvenCycles.Cap9

@[expose] public section

/-!
# §6 (`sec:cap`), part 10: Case 1 (`|V(O)| = 1`, `|A| = 2`)

`G ≅ K_4` and `O = {u}`. Suppress the inactive vertex of `T_u` as well: `T_u` becomes a digon
with the same ends as `D_L`, and Lemma 2.3 applies to the cyclic chain of the two digons,
which has parity `0`. Restoring the path through the inactive vertex gives the required
decomposition.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

/-- In a cubic frame, the names of distinct darts at a vertex are distinct. -/
theorem ν_ne_same (hcub : F.Cubic) (hP : WF F P) {u : V} (hu : u ∈ F.vs) {i j : Fin 3}
    (hij : i ≠ j) : P.ν (u, i) ≠ P.ν (u, j) := by
  intro h
  rcases ν_eq0 hP (d := (u, i)) (d' := (u, j)) hu hu h with h | h
  · exact hij (Prod.mk.inj h).2.symm
  · exact F.loopless (u, i) hu (hcub _ hu) (by rw [← h])

/-- **Case 1.** For `O = {u}` with the active darts `(u, ka)`, `(u, kb)` at `u`, the graph
`D_L + T_u` has an even-cycle decomposition when its parity is `0`. -/
theorem case1 (hcub : F.Cubic) (hP : WF F P) {u : V} (hu : u ∈ F.vs) {ka kb : Fin 3}
    (hab : ka ≠ kb) {s t : F₂} (hpar : s + t + z P u = 0) :
    HasECD (digon (P.ν (u, ka)) (P.ν (u, kb)) s t + tri P u) := by
  set k := -(ka + kb) with hkdef
  have hka : ka ≠ k := fin3_ne_third ka kb hab
  have hkb : k ≠ kb := fin3_ne_third' ka kb hab
  have hxy := ν_ne_same hcub hP hu hab
  have hk1 := ν_ne_same hcub hP hu hka
  have hk2 := ν_ne_same hcub hP hu hkb
  have hch := hasECD_cyclic_chain (A := P.ν (u, ka))
    (L := [(s, t, P.ν (u, kb)), (P.τ u kb + P.τ u ka, P.τ u k, P.ν (u, ka))])
    (by simp) (by simp)
    (by simp [chainTail, Ne.symm hxy])
    (by
      simp only [chainParity_cons, chainParity_nil, add_zero]
      rw [z_three P u hab, ← hkdef] at hpar
      linear_combination (norm := f2norm) hpar)
  simp only [chainFrom_cons, chainFrom_nil, add_zero] at hch
  rw [digon_swap (P.ν (u, kb))] at hch
  have hsub := HasECD.subdivide (p := P.ν (u, k))
    (H := (s(P.ν (u, ka), P.ν (u, kb)), P.τ u k) ::ₘ digon (P.ν (u, ka)) (P.ν (u, kb)) s t)
    (by
      have : digon (P.ν (u, ka)) (P.ν (u, kb)) s t +
          digon (P.ν (u, ka)) (P.ν (u, kb)) (P.τ u kb + P.τ u ka) (P.τ u k) =
          (s(P.ν (u, ka), P.ν (u, kb)), P.τ u kb + P.τ u ka) ::ₘ
            (s(P.ν (u, ka), P.ν (u, kb)), P.τ u k) ::ₘ digon (P.ν (u, ka)) (P.ν (u, kb)) s t := by
        simp only [digon]; mabel
      rw [← this]; exact hch)
    (by
      simp only [digon, vmem_cons, not_vmem_zero, or_false, Sym2.mem_iff, not_or]
      exact ⟨⟨hk1.symm, hk2⟩, ⟨hk1.symm, hk2⟩, ⟨hk1.symm, hk2⟩⟩)
    (Ne.symm hk1) hk2
  rw [tri_three P u hab]
  convert hsub using 1
  simp only [digon]
  mabel

end Pres

end GraphPuzzles.EvenCycles
