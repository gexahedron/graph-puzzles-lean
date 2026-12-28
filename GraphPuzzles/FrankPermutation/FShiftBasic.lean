module

public import GraphPuzzles.FrankPermutation.FrankStatementsRoot
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Added spokes: the matching `T` and the parities, given by ranks

A matching `T` is obtained from `Q` by removing the rim edges with given (even) ranks and adding
given spokes. Theorem `pair_of_ranks` reduces Lemma 3.4 of *Graph Puzzles IV.9* for such a `T` to
statements on the ranks of the labels: on the first rim the rank of `u` is `off r u`, on the second
rim it is `off (π r) (π u)`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FShift

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation

variable {n : ℕ}

/-! ### Distances -/

theorem off_lt (i j : Fin n) : off i j < n := Nat.mod_lt _ i.pos

theorem off_self (i : Fin n) : off i i = 0 := by
  have h := Cover.off_sh i i.pos
  rwa [Cover.sh_zero] at h

theorem off_inj (r : Fin n) {u v : Fin n} : off r u = off r v ↔ u = v :=
  ⟨fun h ↦ by rw [← Cover.sh_off r u, h, Cover.sh_off], fun h ↦ by rw [h]⟩

/-- Distances add up, modulo `n`. -/
theorem off_add (r u v : Fin n) :
    off r v = off r u + off u v ∨ off r v + n = off r u + off u v := by
  have h1 := off_lt r u
  have h2 := off_lt u v
  have e : v = sh r (off r u + off u v) := by rw [← Cover.sh_sh, Cover.sh_off, Cover.sh_off]
  by_cases h : off r u + off u v < n
  · left
    conv_lhs => rw [e]
    exact Cover.off_sh r h
  · right
    have e' : sh r (off r u + off u v) = sh r (off r u + off u v - n) := by
      apply Fin.ext
      simp only [sh]
      rw [show r.val + (off r u + off u v) = r.val + (off r u + off u v - n) + n by omega,
        Nat.add_mod_right]
    have e2 : off r v = off r u + off u v - n := by
      conv_lhs => rw [e, e']
      exact Cover.off_sh r (by omega)
    omega

theorem pi_up (π : Equiv.Perm (Fin n)) (u : Fin n) : π (up π u) = sh (π u) 1 := by simp [up]

theorem off_step (r i : Fin n) (h2 : 2 ≤ n) :
    off r (sh i 1) = if off r i + 1 = n then 0 else off r i + 1 := by
  have h := off_add r i (sh i 1)
  rw [Cover.off_sh i (by omega : 1 < n)] at h
  have := off_lt r i
  have := off_lt r (sh i 1)
  split_ifs <;> omega

theorem off_pred (r i : Fin n) (h2 : 2 ≤ n) :
    off r ((finRotate n).symm i) = if off r i = 0 then n - 1 else off r i - 1 := by
  have h := off_step r ((finRotate n).symm i) h2
  rw [← Cover.finRotate_eq_sh, Equiv.apply_symm_apply] at h
  have := off_lt r ((finRotate n).symm i)
  split_ifs at h ⊢ <;> omega

/-! ### The matching -/

open Classical in
/-- The edge set obtained from `Q` by removing the rim edges with rank in `RA` on the first and in
`RB` on the second rim, and adding the spokes in `D`. -/
noncomputable def tset (π : Equiv.Perm (Fin n)) (r : Fin n) (RA RB : ℕ → Prop)
    (D : Fin n → Prop) : Finset (PEdge n) :=
  Finset.univ.filter fun e ↦ Sum.elim
    (fun x : Bool × Fin n ↦ rank π r x % 2 = 0 ∧ ¬ (if x.1 then RB (rank π r x) else RA (rank π r x)))
    D e

theorem mem_tset_false {π : Equiv.Perm (Fin n)} {r : Fin n} {RA RB : ℕ → Prop} {D : Fin n → Prop}
    {q : Fin n} : (Sum.inl (false, q) : PEdge n) ∈ tset π r RA RB D ↔
      off r q % 2 = 0 ∧ ¬ RA (off r q) := by
  classical
  rw [tset, Finset.mem_filter]
  simp [rank]

theorem mem_tset_true {π : Equiv.Perm (Fin n)} {r : Fin n} {RA RB : ℕ → Prop} {D : Fin n → Prop}
    {q : Fin n} : (Sum.inl (true, q) : PEdge n) ∈ tset π r RA RB D ↔
      off (π r) q % 2 = 0 ∧ ¬ RB (off (π r) q) := by
  classical
  rw [tset, Finset.mem_filter]
  simp [rank]

theorem mem_tset_inr {π : Equiv.Perm (Fin n)} {r : Fin n} {RA RB : ℕ → Prop} {D : Fin n → Prop}
    {i : Fin n} : (Sum.inr i : PEdge n) ∈ tset π r RA RB D ↔ D i := by
  simp [tset]

theorem ind_of_iff {M : Finset (PEdge n)} {e : PEdge n} {p : Prop} [Decidable p] (h : e ∈ M ↔ p) :
    Cover.ind M e = if p then 1 else 0 := by
  unfold Cover.ind
  split_ifs <;> tauto

/-- The number of edges of `Q` minus the removed ones on a rim at the vertex of rank `k`. -/
def rimDeg (n : ℕ) (R : ℕ → Prop) [DecidablePred R] (k : ℕ) : ℕ :=
  (if k % 2 = 0 ∧ ¬ R k then 1 else 0) +
    if (if k = 0 then n - 1 else k - 1) % 2 = 0 ∧ ¬ R (if k = 0 then n - 1 else k - 1) then 1 else 0

/-- Lemma 3.4 for a matching given by ranks. The parity of the vertex of rank `k` is that of
`cA k` on the first and of `cB k` on the second rim. -/
theorem pair_of_ranks (hP : ParityStatement) (π : Equiv.Perm (Fin n)) (r : Fin n)
    (hn : n % 2 = 1) (h5 : 5 ≤ n) (RA RB : ℕ → Prop) [DecidablePred RA] [DecidablePred RB]
    (D : Fin n → Prop) [DecidablePred D] (cA cB : ℕ → ℕ) (a b : Bool × Fin n)
    (hD : ∀ u, D u → u ≠ r)
    (degA : ∀ u, rimDeg n RA (off r u) + (if D u then 1 else 0) =
      if (false, u) = a ∨ (false, u) = b then 0 else 1)
    (degB : ∀ u, rimDeg n RB (off (π r) (π u)) + (if D u then 1 else 0) =
      if (true, π u) = a ∨ (true, π u) = b then 0 else 1)
    (stepA : ∀ k, k < n → (k % 2 = 1 ∨ ¬ RA k) →
      (cA k + cA (if k + 1 = n then 0 else k + 1)) % 2 = 1)
    (stepB : ∀ k, k < n → (k % 2 = 1 ∨ ¬ RB k) →
      (cB k + cB (if k + 1 = n then 0 else k + 1)) % 2 = 1)
    (root : (cA 0 + cB 0) % 2 = 1)
    (spoke : ∀ u, D u → (cA (off r u) + cB (off (π r) (π u))) % 2 = 1)
    (ha : (if a.1 then cB (rank π r a) else cA (rank π r a)) % 2 = 0)
    (hb : (if b.1 then cB (rank π r b) else cA (rank π r b)) % 2 = 1)
    (hy : ∃ y : Bool × Fin n, (if y.1 then cB (rank π r y) else cA (rank π r y)) % 2 = 1 ∧
      ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e y a)
    (hz : ∃ z : Bool × Fin n, (if z.1 then cB (rank π r z) else cA (rank π r z)) % 2 = 0 ∧
      ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e b z) : HasPair (permGraph π) := by
  refine hP n π r hn h5 (tset π r RA RB D) a b
    (fun x ↦ decide ((if x.1 then cB (rank π r x) else cA (rank π r x)) % 2 = 1)) ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · intro e he
    rcases e with ⟨_ | _, q⟩ | i
    · simp [KSet, QSet, rank, (mem_tset_false.mp he).1]
    · simp [KSet, QSet, rank, (mem_tset_true.mp he).1]
    · simp [KSet, SSet, hD i (mem_tset_inr.mp he)]
  · rintro ⟨c, q⟩
    rw [Cover.degreeIn_perm]
    cases c
    · rw [← degA q, ind_of_iff mem_tset_false, ind_of_iff mem_tset_false, ind_of_iff mem_tset_inr,
        off_pred r q (by omega)]
      rfl
    · obtain ⟨u, rfl⟩ := π.surjective q
      rw [← degB u, ind_of_iff mem_tset_true, ind_of_iff mem_tset_true, ind_of_iff mem_tset_inr,
        off_pred (π r) (π u) (by omega)]
      simp only [spokeAt, Equiv.symm_apply_apply]
      rfl
  · intro e he
    have key : ∀ p q : ℕ, (p + q) % 2 = 1 → decide (p % 2 = 1) ≠ decide (q % 2 = 1) := by
      intro p q h h'
      rw [decide_eq_decide] at h'
      omega
    rcases e with ⟨_ | _, q⟩ | i
    · have h : off r q % 2 = 1 ∨ ¬ RA (off r q) := by
        rcases Finset.mem_union.mp he with h | h
        · exact Or.inl (by simpa [JSet, PSet, rank] using h)
        · exact Or.inr (mem_tset_false.mp h).2
      apply key
      simpa [permGraph, rank, off_step r q (by omega : 2 ≤ n), Cover.finRotate_eq_sh,
        -finRotate_apply] using stepA (off r q) (off_lt _ _) h
    · have h : off (π r) q % 2 = 1 ∨ ¬ RB (off (π r) q) := by
        rcases Finset.mem_union.mp he with h | h
        · exact Or.inl (by simpa [JSet, PSet, rank] using h)
        · exact Or.inr (mem_tset_true.mp h).2
      apply key
      simpa [permGraph, rank, off_step (π r) q (by omega : 2 ≤ n), Cover.finRotate_eq_sh,
        -finRotate_apply] using stepB (off (π r) q) (off_lt _ _) h
    · apply key
      simp only [permGraph, rank, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
        ↓reduceIte]
      have h : i = r ∨ D i := by
        simpa [JSet, PSet, mem_tset_inr] using he
      rcases h with rfl | h
      · simpa only [off_self] using root
      · exact spoke i h
  · simpa using ha
  · simpa using hb
  · obtain ⟨y, h1, h2⟩ := hy
    exact ⟨y, by simpa using h1, h2⟩
  · obtain ⟨z, h1, h2⟩ := hz
    exact ⟨z, by simpa using h1, h2⟩

/-- The spoke at a label other than the root, read from the first rim to the second. -/
theorem spoke_joins (π : Equiv.Perm (Fin n)) {r u : Fin n} (h : u ≠ r) :
    ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e (false, u) (true, π u) :=
  ⟨.inr u, by simp [KSet, SSet, h], Or.inl ⟨rfl, rfl⟩⟩

/-- The spoke at a label other than the root, read from the second rim to the first. -/
theorem spoke_joins' (π : Equiv.Perm (Fin n)) {r u : Fin n} (h : u ≠ r) :
    ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e (true, π u) (false, u) :=
  ⟨.inr u, by simp [KSet, SSet, h], Or.inr ⟨rfl, rfl⟩⟩

end FShift
end FrankPermutation
end GraphPuzzles
