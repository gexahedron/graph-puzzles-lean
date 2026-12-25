module

public import GraphPuzzles.PrimitiveSnark.Defs

@[expose] public section

/-!
# The `4`-pole `F = P − {p, q}` (Lemma 3.1 of the paper)

With `p = u₀ = 0` and `q = u₁ = 1` in `petersen`, the `4`-pole `F = M_{V(P) \ {p, q}}` has the
vertices `2, …, 9` and the edges `1, …, 14`; its dangling edges at `q` are `1 = u₁u₂` and
`6 = u₁v₁`, those at `p` are `4 = u₄u₀` and `5 = u₀v₀`.

* `poleF_colouring`: an explicit colouring of `F`;
* `poleF_colour_eq`: **Lemma 3.1** (Nedela–Škoviera): every colouring of `F` gives the dangling
  edges at `q` the same colour, if `P` is not colourable (the proof of the paper: otherwise the
  Parity Lemma lets us colour the edge `pq` with the third colour);
* the finite facts about `P − p` used later (it is `2`-edge-connected, degrees, simplicity)
  are in `CompletionPetersenFacts`.

All finite facts are checked by `decide`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

set_option maxRecDepth 100000

/-- The `4`-pole `F`. -/
abbrev poleF : FinGraph := petersen.pole (petersen.Vs \ {0, 1})

theorem petersen_Vs : petersen.Vs = range 10 := rfl

theorem petersen_Es : petersen.Es = range 15 := rfl

theorem poleF_Vs : poleF.Vs = {2, 3, 4, 5, 6, 7, 8, 9} := by decide

theorem poleF_Es : poleF.Es = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide

theorem poleF_ends : poleF.ends = petersen.ends := rfl

theorem petersen_isCubic : petersen.IsCubic := by
  show ∀ v ∈ petersen.Vs, petersen.deg v = 3
  decide

theorem petersen_bd_F : petersen.bd (petersen.Vs \ {0, 1}) = {1, 4, 5, 6} := by decide

/-- The colour classes used in the explicit colourings. -/
def colA : Color := (1, 0)
def colB : Color := (0, 1)
def colC : Color := (1, 1)

/-- An explicit colouring of `F` (indices `1, …, 14`; the other values are irrelevant). -/
def colF (m : ℕ) : Color :=
  match m with
  | 2 | 9 | 10 | 11 => colB
  | 4 | 5 | 7 | 8 | 14 => colC
  | _ => colA

theorem colF_ne_zero (m : ℕ) : colF m ≠ 0 := by
  unfold colF
  split <;> decide

theorem poleF_halfEdges (v : ℕ) (hv : v ∈ poleF.Vs) :
    ∀ h₁ ∈ poleF.halfEdgesIn poleF.Es v, ∀ h₂ ∈ poleF.halfEdgesIn poleF.Es v,
      colF h₁.1 = colF h₂.1 → h₁ = h₂ := by
  rw [poleF_Vs] at hv
  revert v
  decide

/-- `F` has a colouring. -/
theorem poleF_colouring : poleF.IsColouring colF :=
  ⟨fun e _ ↦ colF_ne_zero e, poleF_halfEdges⟩

theorem poleF_colourable : poleF.Colourable := ⟨colF, poleF_colouring⟩

/-- The half-edges of `P` at a vertex, explicitly. -/
theorem petersen_halfEdges_zero :
    petersen.halfEdgesIn petersen.Es 0 = {(0, 0), (4, 1), (5, 0)} := by decide

theorem petersen_halfEdges_one :
    petersen.halfEdgesIn petersen.Es 1 = {(0, 1), (1, 0), (6, 0)} := by decide

theorem petersen_halfEdges_F (v : ℕ) (hv : v ∈ poleF.Vs) :
    petersen.halfEdgesIn petersen.Es v = poleF.halfEdgesIn poleF.Es v ∧
      ∀ h ∈ petersen.halfEdgesIn petersen.Es v, h.1 ≠ 0 := by
  rw [poleF_Vs] at hv
  revert v
  decide

/-- Three half-edges with pairwise different colours. -/
theorem inj_of_three {S : Finset (ℕ × Fin 2)} {x y w : ℕ × Fin 2} (hS : S = {x, y, w})
    {f : ℕ × Fin 2 → Color} (hxy : f x ≠ f y) (hxw : f x ≠ f w) (hyw : f y ≠ f w) :
    ∀ h₁ ∈ S, ∀ h₂ ∈ S, f h₁ = f h₂ → h₁ = h₂ := by
  subst hS
  intro h₁ hh₁ h₂ hh₂ heq
  simp only [mem_insert, mem_singleton] at hh₁ hh₂
  rcases hh₁ with rfl | rfl | rfl <;> rcases hh₂ with rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd heq hxy | exact absurd heq hxw | exact absurd heq hyw
    | exact absurd heq.symm hxy | exact absurd heq.symm hxw | exact absurd heq.symm hyw

theorem card_filter_four (c : ℕ → Color) (κ : Color) :
    ((({1, 4, 5, 6} : Finset ℕ).filter fun e ↦ c e = κ).card) =
      (if c 1 = κ then 1 else 0) + (if c 4 = κ then 1 else 0) + (if c 5 = κ then 1 else 0) +
        (if c 6 = κ then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem colour_key : ∀ a b x y : Color, a ≠ 0 → b ≠ 0 → x ≠ 0 → y ≠ 0 → a ≠ b →
    ((if a = a then 1 else 0) + (if x = a then 1 else 0) + (if y = a then 1 else 0) +
      (if b = a then 1 else 0)) % 2 = 0 →
    ((if a = b then 1 else 0) + (if x = b then 1 else 0) + (if y = b then 1 else 0) +
      (if b = b then 1 else 0)) % 2 = 0 →
    (a + b ≠ x ∧ a + b ≠ y ∧ x ≠ y ∧ a + b ≠ 0 ∧ a + b ≠ a ∧ a + b ≠ b) := by
  decide

/-- **Lemma 3.1** (second part).  If `P` is not colourable, every colouring of `F` assigns the
same colour to the two dangling edges `1` and `6` at `q`. -/
theorem poleF_colour_eq (hP : ¬ petersen.Colourable) {c : ℕ → Color} (hc : poleF.IsColouring c) :
    c 1 = c 6 := by
  by_contra h16
  have hX : petersen.Vs \ {0, 1} ⊆ petersen.Vs := sdiff_subset
  have hE : ∀ e ∈ ({1, 4, 5, 6} : Finset ℕ), e ∈ poleF.Es := by
    rw [poleF_Es]; decide
  have h1 := hc.1 1 (hE 1 (by decide))
  have h4 := hc.1 4 (hE 4 (by decide))
  have h5 := hc.1 5 (hE 5 (by decide))
  have h6 := hc.1 6 (hE 6 (by decide))
  -- the Parity Lemma on the four dangling edges
  have par : ∀ κ : Color, κ ≠ 0 →
      ((({1, 4, 5, 6} : Finset ℕ).filter fun e ↦ c e = κ).card) % 2 = 0 := by
    intro κ hκ
    have := hc.card_bd_color petersen_isCubic hX hκ
    rw [petersen_bd_F] at this
    rw [this]; decide
  have hp1 := par (c 1) h1
  have hp6 := par (c 6) h6
  rw [card_filter_four] at hp1 hp6
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := colour_key (c 1) (c 6) (c 4) (c 5) h1 h6 h4 h5 h16 hp1 hp6
  apply hP
  refine ⟨Function.update c 0 (c 1 + c 6), ?_, ?_⟩
  · intro e he
    by_cases h0 : e = 0
    · subst h0; simpa using k4
    · rw [Function.update_of_ne h0]
      refine hc.1 e ?_
      rw [poleF_Es]
      rw [petersen_Es, mem_range] at he
      simp only [mem_insert, mem_singleton]
      omega
  · intro v hv h₁ hh₁ h₂ hh₂ heq
    by_cases hv0 : v = 0
    · subst hv0
      refine inj_of_three petersen_halfEdges_zero (f := fun h ↦ Function.update c 0 (c 1 + c 6) h.1)
        ?_ ?_ ?_ h₁ hh₁ h₂ hh₂ heq
      · simpa using k1
      · simpa using k2
      · simpa using k3
    by_cases hv1 : v = 1
    · subst hv1
      refine inj_of_three petersen_halfEdges_one (f := fun h ↦ Function.update c 0 (c 1 + c 6) h.1)
        ?_ ?_ ?_ h₁ hh₁ h₂ hh₂ heq
      · simpa using k5
      · simpa using k6
      · simpa using h16
    · have hvF : v ∈ poleF.Vs := by
        rw [poleF_Vs]; rw [petersen_Vs, mem_range] at hv
        simp only [mem_insert, mem_singleton]; omega
      obtain ⟨hset, hne⟩ := petersen_halfEdges_F v hvF
      rw [Function.update_of_ne (hne h₁ hh₁), Function.update_of_ne (hne h₂ hh₂)] at heq
      rw [hset] at hh₁ hh₂
      exact hc.2 v hvF h₁ hh₁ h₂ hh₂ heq

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
