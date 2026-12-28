module

public import GraphPuzzles.FrankPermutation.JPairBlock

@[expose] public section

/-!
# Signed pairs by symbols and by local conditions at the vertices

The symbol of an edge is `0` on `M`, `1` on `L` and `2` on the other edges. The colouring `c`
and the values of `U` determine each other at every vertex: the edge of `L` leaves a black vertex
and enters a white one, and the other edges outside `M` do the opposite.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {n : ℕ}

/-- The sign of a colour. -/
def cs (β : Bool) : ℤ := if β then 1 else -1

/-- The condition at an end of the colour `β` of an edge with the symbol `t` and the value `z`
away from this end. -/
def LocE (t : Fin 3) (z : ℤ) (β : Bool) : Prop := (t = 1 → z = cs β) ∧ (t = 2 → z = -cs β)

instance (t : Fin 3) (z : ℤ) (β : Bool) : Decidable (LocE t z β) := by unfold LocE; infer_instance

instance (X t : Fin 3) (z : ℤ) : Decidable (Sg X t z) := by unfold Sg; infer_instance

/-- The condition at a vertex. -/
def Loc (π : Equiv.Perm (Fin n)) (s : PEdge n → Fin 3) (U : PEdge n → ℤ) (x : Bool × Fin n)
    (β : Bool) : Prop :=
  LocE (s (.inl x)) (U (.inl x)) β ∧ LocE (s (inE x)) (-U (inE x)) β ∧
    LocE (s (spE π x)) (sg x.1 * U (spE π x)) β

/-- The symbols given by two edge sets. -/
def symOf (M L : Finset (PEdge n)) (e : PEdge n) : Fin 3 :=
  if e ∈ M then 0 else if e ∈ L then 1 else 2

theorem symOf_zero {M L : Finset (PEdge n)} {e : PEdge n} : symOf M L e = 0 ↔ e ∈ M := by
  unfold symOf
  split_ifs with h1 h2 <;> simp [h1]

theorem symOf_one {M L : Finset (PEdge n)} (h : Disjoint M L) {e : PEdge n} :
    symOf M L e = 1 ↔ e ∈ L := by
  unfold symOf
  split_ifs with h1 h2
  · simp [Finset.disjoint_left.mp h h1]
  · simp [h2]
  · simp [h2]

theorem symOf_two {M L : Finset (PEdge n)} {e : PEdge n} : symOf M L e = 2 ↔ e ∉ M ∧ e ∉ L := by
  unfold symOf
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- A signed pair satisfies the local conditions. -/
theorem loc_of_pair {π : Equiv.Perm (Fin n)} {M L : Finset (PEdge n)} {c : Bool × Fin n → Bool}
    {F U : PEdge n → ℤ} (h : IsSignedPair (permGraph π) M L c F U) (x : Bool × Fin n) :
    Loc π (symOf M L) U x (c x) := by
  obtain ⟨-, -, hb, hML, -, -, -, -, -, hU1, hU2⟩ := h
  have h0 : ∀ e, LocE (symOf M L e) (U e) (c ((permGraph π).endAt e 0)) := fun e ↦
    ⟨fun h ↦ hU1 e ((symOf_one hML).mp h), fun h ↦ by
      rw [hU2 e (symOf_two.mp h).1 (symOf_two.mp h).2, cs]
      split_ifs <;> rfl⟩
  have h1 : ∀ e, LocE (symOf M L e) (-U e) (c ((permGraph π).endAt e 1)) := by
    intro e
    have key : e ∉ M → c ((permGraph π).endAt e 1) = !c ((permGraph π).endAt e 0) := fun h ↦ by
      have := hb e h
      revert this
      cases c ((permGraph π).endAt e 0) <;> cases c ((permGraph π).endAt e 1) <;> simp
    have neg : ∀ β, cs (!β) = -cs β := by decide
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [key (Finset.disjoint_right.mp hML ((symOf_one hML).mp h)), neg, (h0 e).1 h]
    · rw [key (symOf_two.mp h).1, neg, (h0 e).2 h]
  refine ⟨h0 (.inl x), ?_, ?_⟩
  · have := h1 (inE x)
    rwa [show (permGraph π).endAt (inE x) 1 = x from
      Prod.ext rfl ((finRotate _).apply_symm_apply x.2)] at this
  · obtain ⟨b, i⟩ := x
    cases b
    · have := h0 (spE π (false, i))
      rw [show sg (false, i).1 = 1 from rfl, one_mul]
      exact this
    · have := h1 (spE π (true, i))
      rw [show (permGraph π).endAt (spE π (true, i)) 1 = (true, i) from
        Prod.ext rfl (π.apply_symm_apply i)] at this
      rw [show sg (true, i).1 = -1 from rfl, neg_one_mul]
      exact this

/-- The local conditions at the two ends of an edge. -/
theorem loc_ends {π : Equiv.Perm (Fin n)} {s : PEdge n → Fin 3} {c : Bool × Fin n → Bool}
    {U : PEdge n → ℤ} (h : ∀ x, Loc π s U x (c x)) (e : PEdge n) :
    LocE (s e) (U e) (c ((permGraph π).endAt e 0)) ∧
      LocE (s e) (-U e) (c ((permGraph π).endAt e 1)) := by
  rcases e with ⟨b, i⟩ | i
  · refine ⟨(h (b, i)).1, ?_⟩
    have := (h (b, finRotate _ i)).2.1
    rwa [show inE (b, finRotate _ i) = .inl (b, i) by simp only [inE, Equiv.symm_apply_apply]]
      at this
  · constructor
    · have := (h (false, i)).2.2
      rwa [show sg (false, i).1 = 1 from rfl, one_mul] at this
    · have := (h (true, π i)).2.2
      rwa [show sg (true, π i).1 = -1 from rfl, neg_one_mul,
        show spE π (true, π i) = .inr i from congrArg Sum.inr (π.symm_apply_apply i)] at this

theorem colour_table : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∀ p ∈ ({0, 1, -1} : Finset ℤ), ∀ q ∈ ({0, 1, -1} : Finset ℤ), ∀ r ∈ ({0, 1, -1} : Finset ℤ),
    ∀ g ∈ ({1, -1} : Finset ℤ), Sg 0 a p → Sg 0 b q → Sg 0 c r → p - q + g * r = 0 →
    ∃ β, LocE a p β ∧ LocE b (-q) β ∧ LocE c (g * r) β := by
  decide +kernel

theorem Sg.mem {X t : Fin 3} {z : ℤ} (h : Sg X t z) : z ∈ ({0, 1, -1} : Finset ℤ) := by
  by_cases h1 : t = X
  · simp [h.1 h1]
  · rcases h.2 h1 with h2 | h2 <;> simp [h2]

/-- A vertex with all three symbols and divergence zero has a colour. -/
theorem exists_colour (π : Equiv.Perm (Fin n)) (s : PEdge n → Fin 3) (U : PEdge n → ℤ)
    (x : Bool × Fin n) (h1 : s (.inl x) ≠ s (inE x)) (h2 : s (.inl x) ≠ s (spE π x))
    (h3 : s (inE x) ≠ s (spE π x)) (hU : ∀ e, Sg 0 (s e) (U e))
    (hdiv : divergence (permGraph π) U x = 0) : ∃ β, Loc π s U x β := by
  rw [div_perm] at hdiv
  exact colour_table _ _ _ h1 h2 h3 _ (hU _).mem _ (hU _).mem _ (hU _).mem _
    (by unfold sg; split_ifs <;> simp) (hU _) (hU _) (hU _) hdiv

end JPair
end FrankPermutation
end GraphPuzzles
