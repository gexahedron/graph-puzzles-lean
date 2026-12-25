module

public import GraphPuzzles.Planarity.Link
public import GraphPuzzles.Planarity.HubCycle
public import GraphPuzzles.Planarity.Alternation

@[expose] public section

/-!
# Rotations at the merged vertex

Tools for the last step of Thomassen's proof (Diestel, Lemma 4.4.3): the darts at the merged
vertex of `G / e`, listed in rotation order; exchanging two parallel edges (a *flip*); and
vertex splitting when the darts from one end of `e` form one run of the rotation.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

/-! ### Generalities -/

theorem eqvGen_step_both {α : Type*} {r : α → α → Prop} {a b : α} (h : EqvGen r a b) :
    a = b ∨ ((∃ c, r a c ∨ r c a) ∧ (∃ c, r b c ∨ r c b)) := by
  induction h with
  | rel x y hxy => exact Or.inr ⟨⟨y, Or.inl hxy⟩, ⟨x, Or.inr hxy⟩⟩
  | refl => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with h | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h1⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, h2⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨h3, h4⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h4⟩

/-- A periodic sequence takes all its values in every window of one period. -/
theorem exists_window {β : Type*} (f : ℕ → β) {m : ℕ} (hm : 0 < m) (hper : ∀ k, f (k + m) = f k)
    (lo k : ℕ) : ∃ k', lo ≤ k' ∧ k' < lo + m ∧ f k' = f k := by
  have hmul : ∀ q j, f (j + m * q) = f j := by
    intro q j
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  set j := k + m * lo
  have hj : lo ≤ j := by have := Nat.le_mul_of_pos_left lo hm; omega
  refine ⟨lo + (j - lo) % m, by omega, by have := Nat.mod_lt (j - lo) hm; omega, ?_⟩
  have key : f k = f j := (hmul lo k).symm
  have : j = lo + (j - lo) % m + m * ((j - lo) / m) := by
    have := Nat.mod_add_div (j - lo) m; omega
  rw [key]
  conv_rhs => rw [this]
  rw [hmul]

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- In a 2-connected graph with at least three vertices, every vertex `u ≠ w` has a half-edge
whose other end is not `w`. -/
theorem exists_dart_avoid {G : LoopMultigraph V E} {w : V} (h2 : ConnectedAvoid G fun z ↦ z = w)
    (hcard : 2 < Fintype.card V) {u : V} (hu : u ≠ w) :
    ∃ d : HalfEdge E, G.vertex d = u ∧ G.vertex (endFlip E d) ≠ w := by
  classical
  obtain ⟨t, htu, htw⟩ : ∃ t, t ≠ u ∧ t ≠ w := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset V) ⊆ {u, w} := fun t _ ↦ by
      by_cases h : t = u
      · simp [h]
      · simp [hno t h]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  rcases eqvGen_step_both (h2 u t hu htw) with h | ⟨⟨c, hc | hc⟩, -⟩
  · exact absurd h.symm htu
  · obtain ⟨f, ⟨-, h1⟩, h0, -⟩ := hc
    exact ⟨(f, 0), h0, h1⟩
  · obtain ⟨f, ⟨h0, -⟩, -, h1⟩ := hc
    exact ⟨(f, 1), h1, h0⟩

end Graph

/-! ### Exchanging two parallel edges -/

section Swap

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Exchange two parallel edges, given by their half-edges `d₁`, `d₂` at one common end. -/
def dartSwap (d₁ d₂ : HalfEdge E) : Perm (HalfEdge E) :=
  swap d₁ d₂ * swap (endFlip E d₁) (endFlip E d₂)

variable {V : Type*} [Fintype V] {G : LoopMultigraph V E} {d₁ d₂ : HalfEdge E}

theorem dartSwap_apply (hne : ∀ i j : HalfEdge E, (i = d₁ ∨ i = d₂) → (j = d₁ ∨ j = d₂) →
    i ≠ endFlip E j) (h : HalfEdge E) :
    dartSwap d₁ d₂ h = if h = d₁ then d₂ else if h = d₂ then d₁ else
      if h = endFlip E d₁ then endFlip E d₂ else if h = endFlip E d₂ then endFlip E d₁ else h := by
  have n11 := hne d₁ d₁ (Or.inl rfl) (Or.inl rfl)
  have n12 := hne d₁ d₂ (Or.inl rfl) (Or.inr rfl)
  have n21 := hne d₂ d₁ (Or.inr rfl) (Or.inl rfl)
  have n22 := hne d₂ d₂ (Or.inr rfl) (Or.inr rfl)
  unfold dartSwap
  rw [Perm.mul_apply]
  by_cases h1 : h = d₁
  · subst h1
    rw [swap_apply_of_ne_of_ne n11 n12, swap_apply_left, ite_eq_left rfl]
  by_cases h2 : h = d₂
  · subst h2
    rw [swap_apply_of_ne_of_ne n21 n22, swap_apply_right, ite_eq_right h1, ite_eq_left rfl]
  rw [ite_eq_right h1, ite_eq_right h2]
  by_cases h3 : h = endFlip E d₁
  · subst h3
    rw [swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm n12) (Ne.symm n22), ite_eq_left rfl]
  by_cases h4 : h = endFlip E d₂
  · subst h4
    rw [swap_apply_right, swap_apply_of_ne_of_ne (Ne.symm n11) (Ne.symm n21), ite_eq_right h3,
      ite_eq_left rfl]
  rw [ite_eq_right h3, ite_eq_right h4, swap_apply_of_ne_of_ne h3 h4, swap_apply_of_ne_of_ne h1 h2]

/-- Hypotheses on `d₁ ≠ d₂`: same vertex, parallel, not loops. -/
structure ParallelDarts (G : LoopMultigraph V E) (d₁ d₂ : HalfEdge E) : Prop where
  ne : d₁ ≠ d₂
  vertex_eq : G.vertex d₁ = G.vertex d₂
  flip_eq : G.vertex (endFlip E d₁) = G.vertex (endFlip E d₂)
  not_loop : G.vertex (endFlip E d₁) ≠ G.vertex d₁

theorem ParallelDarts.hne (hp : ParallelDarts G d₁ d₂) :
    ∀ i j : HalfEdge E, (i = d₁ ∨ i = d₂) → (j = d₁ ∨ j = d₂) → i ≠ endFlip E j := by
  intro i j hi hj hij
  have : G.vertex i = G.vertex (endFlip E j) := by rw [hij]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact hp.not_loop this.symm
  · exact hp.not_loop (by rw [hp.flip_eq]; exact this.symm)
  · exact hp.not_loop (by rw [hp.vertex_eq]; exact this.symm)
  · exact hp.not_loop (by rw [hp.vertex_eq, hp.flip_eq]; exact this.symm)

theorem ParallelDarts.vertex (hp : ParallelDarts G d₁ d₂) (h : HalfEdge E) :
    G.vertex (dartSwap d₁ d₂ h) = G.vertex h := by
  rw [dartSwap_apply hp.hne]
  split_ifs with h1 h2 h3 h4
  · rw [h1, hp.vertex_eq]
  · rw [h2, hp.vertex_eq]
  · rw [h3, hp.flip_eq]
  · rw [h4, hp.flip_eq]
  · rfl

theorem ParallelDarts.flip (hp : ParallelDarts G d₁ d₂) (h : HalfEdge E) :
    dartSwap d₁ d₂ (endFlip E h) = endFlip E (dartSwap d₁ d₂ h) := by
  have hne := hp.hne
  have e1 : swap d₁ d₂ (endFlip E d₁) = endFlip E d₁ :=
    swap_apply_of_ne_of_ne (Ne.symm (hne _ _ (Or.inl rfl) (Or.inl rfl)))
      (Ne.symm (hne _ _ (Or.inr rfl) (Or.inl rfl)))
  have e2 : swap d₁ d₂ (endFlip E d₂) = endFlip E d₂ :=
    swap_apply_of_ne_of_ne (Ne.symm (hne _ _ (Or.inl rfl) (Or.inr rfl)))
      (Ne.symm (hne _ _ (Or.inr rfl) (Or.inr rfl)))
  have hcomm : swap d₁ d₂ * swap (endFlip E d₁) (endFlip E d₂) =
      swap (endFlip E d₁) (endFlip E d₂) * swap d₁ d₂ := by
    rw [mul_swap_eq_swap_mul, e1, e2]
  have k1 : swap (endFlip E d₁) (endFlip E d₂) * endFlip E = endFlip E * swap d₁ d₂ :=
    (mul_swap_eq_swap_mul (endFlip E) d₁ d₂).symm
  have k2 : swap d₁ d₂ * endFlip E = endFlip E * swap (endFlip E d₁) (endFlip E d₂) := by
    have := (mul_swap_eq_swap_mul (endFlip E) (endFlip E d₁) (endFlip E d₂)).symm
    simpa only [endFlip_endFlip] using this
  have key : dartSwap d₁ d₂ * endFlip E = endFlip E * dartSwap d₁ d₂ := by
    unfold dartSwap
    rw [mul_assoc, k1, ← mul_assoc, k2, mul_assoc, ← hcomm]
  have := congrArg (fun π : Perm (HalfEdge E) ↦ π h) key
  simpa only [Perm.mul_apply] using this

theorem dartSwap_left (hp : ParallelDarts G d₁ d₂) : dartSwap d₁ d₂ d₁ = d₂ := by
  rw [dartSwap_apply hp.hne, ite_eq_left rfl]

theorem dartSwap_right (hp : ParallelDarts G d₁ d₂) : dartSwap d₁ d₂ d₂ = d₁ := by
  rw [dartSwap_apply hp.hne, ite_eq_right (Ne.symm hp.ne), ite_eq_left rfl]

theorem dartSwap_of_ne (hp : ParallelDarts G d₁ d₂) {h : HalfEdge E}
    (hv : G.vertex h = G.vertex d₁) (h1 : h ≠ d₁) (h2 : h ≠ d₂) : dartSwap d₁ d₂ h = h := by
  rw [dartSwap_apply hp.hne, ite_eq_right h1, ite_eq_right h2]
  have h3 : h ≠ endFlip E d₁ := fun h' ↦ hp.not_loop (by rw [← h', hv])
  have h4 : h ≠ endFlip E d₂ := fun h' ↦ hp.not_loop (by rw [hp.flip_eq, ← h', hv])
  rw [ite_eq_right h3, ite_eq_right h4]

end Swap

end GraphPuzzles.Planarity
