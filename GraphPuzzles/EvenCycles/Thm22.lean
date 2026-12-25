module

public import GraphPuzzles.EvenCycles.Cap11
public import GraphPuzzles.EvenCycles.TwoCut5
public import GraphPuzzles.EvenCycles.AllMarked5
public import GraphPuzzles.EvenCycles.SimpleOdd

@[expose] public section

/-!
# Theorem 2.2 (`thm:decorated`)

Every signed marked line graph `(H, σ)` over a connected bridgeless cubic frame with
`σ(H) = 0` has an even-cycle decomposition. The proof is the paper's induction on `|V(K)|`
with a minimum counterexample: Lemma 3.1 (2-edge cuts), Lemma 4.1 (all edges marked),
Lemma 4.2 (unmarked edges: reduction, then `G` simple, `M = ∅`, `z ≡ 1`), and §6.
Lemma 2.4 then extends it to frames with vertices of degree `2`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N] [Infinite N]

/-- A cubic frame has at least two vertices. -/
theorem two_le_card_of_cubic {F : Frame V} (hcub : F.Cubic) (hcon : F.Connected) :
    2 ≤ F.vs.card := by
  obtain ⟨v, hv⟩ := hcon.1
  have hm := F.mate_vs (v, 0) hv
  have hne : (F.mate (v, 0)).1 ≠ v := F.loopless _ hv (hcub _ hv)
  have : ({v, (F.mate (v, 0)).1} : Finset V) ⊆ F.vs := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rwa [Finset.card_pair (Ne.symm hne)] at this

/-- The induction step of Theorem 2.2: a cubic frame with `n` vertices, assuming the theorem
for fewer vertices. -/
theorem thm22_step {n : ℕ} (hIH : Thm22Below V N n) (F : Frame V) (P : Pres V N)
    (hcub : F.Cubic) (hcon : F.Connected) (hbr : F.Bridgeless) (hn : F.vs.card = n)
    (hP : WF F P) (hs : sgn (HH F P) = 0) : HasECD (HH F P) := by
  classical
  -- Lemma 3.1
  by_cases h3 : ¬ F.ThreeEC
  · exact lemma_3_1 hIH F P hcub hcon hbr hn hP hs h3
  push Not at h3
  -- Lemma 4.1
  by_cases hall : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true
  · exact lemma_4_1 F P hcub hcon hbr hP hall hs
  push Not at hall
  obtain ⟨d₀, hd₀, hd₀m⟩ := hall
  replace hd₀m : F.mkd d₀ = false := by simpa using hd₀m
  -- Lemma 4.2: reducible unmarked edges
  by_cases hred : ∃ d : Dart V, d.1 ∈ F.vs ∧ F.mkd d = false ∧
      (z P d.1 = 0 ∨ ∃ i, F.mkd (d.1, i) = true)
  · obtain ⟨d, hdv, hd, hz⟩ := hred
    exact reduce_unmarked hIH F P hcub h3 hn hP hs hdv hd hz
  push Not at hred
  obtain ⟨hM0, hz1⟩ := no_marks F P hcon (fun d hdv hd ↦ by
    obtain ⟨h1, h2⟩ := hred d hdv hd
    exact ⟨h1, fun i ↦ by simpa using h2 i⟩) hd₀ hd₀m
  -- two vertices: the theta graph
  have h2 := two_le_card_of_cubic hcub hcon
  by_cases hv2 : F.vs.card = 2
  · obtain ⟨u, v, huv, hvs⟩ := Finset.card_eq_two.mp hv2
    exact theta_hasECD F P hcub hP huv hvs hM0 hs
  -- `G` is simple, and §6 applies
  have hs' : F.Simple := fun v hv i j hij ↦ no_parallel F hcub h3 (by omega) hv hij
  exact lemma_cap hIH F P hcub h3 hs' hn h2 hP hs hM0 hz1

/-- **Theorem 2.2** for all sizes. -/
theorem thm22_below : ∀ n, Thm22Below V N n := by
  intro n
  induction n with
  | zero => intro F P _ _ _ hlt; omega
  | succ n ih =>
    intro F P hcub hcon hbr hlt hP hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact ih F P hcub hcon hbr h hP hs
    · exact thm22_step ih F P hcub hcon hbr h hP hs

/-- **Theorem 2.2** (`thm:decorated`), with marks of `k_e ∈ {1, 2}` digons: every signed marked
line graph over a connected bridgeless cubic frame with parity `0` has an even-cycle
decomposition. -/
theorem thm22 (F : Frame V) (P : Pres V N) (hcub : F.Cubic) (hcon : F.Connected)
    (hbr : F.Bridgeless) (hP : WF F P) (hs : sgn (HH F P) = 0) : HasECD (HH F P) :=
  thm22_below (F.vs.card + 1) F P hcub hcon hbr (Nat.lt_succ_self _) hP hs

/-- **Theorem 2.2 for subcubic frames** (Theorem 2.2 with Lemma 2.4): frames with vertices of
degree `2` or `3`. -/
theorem thm22_subcubic (F : Frame V) (P : Pres V N) (hcon : F.Connected) (hbr : F.Bridgeless)
    (hP : WF F P) (hs : sgn (HH F P) = 0) : HasECD (HH F P) :=
  lemma_2_4 (thm22_below (F.deg3.card + 1)) _ F P rfl hcon hbr (Nat.lt_succ_self _) hP hs

end Pres

end GraphPuzzles.EvenCycles
