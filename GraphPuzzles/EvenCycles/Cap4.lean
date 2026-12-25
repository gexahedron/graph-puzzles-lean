module

public import GraphPuzzles.EvenCycles.Cap3
public import GraphPuzzles.EvenCycles.BridgePath4

@[expose] public section

/-!
# §6 (`sec:cap`), part 4: the frames `S` of Cases 2 and 3

In Cases 2 and 3 the graph `S` is obtained from `O = G - V(C)` by changing the edges at the
vertices of `C` only: the inactive attachment edges become dangling (their ends in `O` keep
the private vertices `x_{e_i}`), and the active ones are joined by the new edge `f` (Case 2)
or to the new vertex `w` (Case 3). `capFrame` is this construction for an arbitrary
involution `π` on the darts at `C` and the attachment darts (`IsD`); everything else keeps
the edges of `G`. The cuts of `capFrame` are the cuts of `O` plus the `π`-darts leaving
(`card_cut_capFrame`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- A dart at the cycle `C = G[Z]` or an attachment dart. -/
def IsD (F : Frame V) (Z : Finset V) (d : Dart V) : Prop := d.1 ∈ Z ∨ (F.mate d).1 ∈ Z

instance (Z : Finset V) (d : Dart V) : Decidable (F.IsD Z d) := by
  unfold IsD; infer_instance

theorem isD_mate {Z : Finset V} {d : Dart V} : F.IsD Z (F.mate d) ↔ F.IsD Z d := by
  unfold IsD; rw [F.mate_mate]; exact or_comm

/-- The data of a cap frame. -/
structure CapData (F : Frame V) (Z vs' : Finset V) where
  π : Dart V → Dart V
  mkf : Dart V → Bool
  π_π : ∀ d, π (π d) = d
  π_D : ∀ d, F.IsD Z d → F.IsD Z (π d)
  π_vs : ∀ d, d.1 ∈ vs' → F.IsD Z d → (π d).1 ∈ vs'
  O_sub : ∀ v ∈ F.vs, v ∉ Z → v ∈ vs'
  vs_sub : vs' ⊆ F.vs
  π_loop : ∀ d, d.1 ∈ vs' → F.IsD Z d → π d ≠ d → (π d).1 ≠ d.1
  π_dang : ∀ v ∈ vs', ∀ i j : Fin 3, F.IsD Z (v, i) → π (v, i) = (v, i) →
    F.IsD Z (v, j) → π (v, j) = (v, j) → i = j
  mk_spec : ∀ d, mkf d = true → F.IsD Z d ∧ mkf (π d) = true ∧ π d ≠ d

variable {Z vs' : Finset V}

/-- The mate of a cap frame. -/
def capMate (F : Frame V) (Z : Finset V) (π : Dart V → Dart V) (d : Dart V) : Dart V :=
  if F.IsD Z d then π d else F.mate d

/-- **The cap frame** `S`. -/
def capFrame (F : Frame V) (hcub : F.Cubic) (Z vs' : Finset V) (D : CapData F Z vs') :
    Frame V where
  vs := vs'
  mate := capMate F Z D.π
  mate_mate d := by
    unfold capMate
    by_cases h : F.IsD Z d
    · rw [ite_eq_left h, ite_eq_left (D.π_D d h), D.π_π]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (isD_mate.mp h')), F.mate_mate]
  mate_vs d hd := by
    unfold capMate
    by_cases h : F.IsD Z d
    · rw [ite_eq_left h]; exact D.π_vs d hd h
    · rw [ite_eq_right h]
      refine D.O_sub _ (F.mate_vs d (D.vs_sub hd)) fun hm ↦ h (Or.inr hm)
  loopless d hd hnd := by
    unfold capMate at hnd ⊢
    by_cases h : F.IsD Z d
    · rw [ite_eq_left h] at hnd ⊢; exact D.π_loop d hd h hnd
    · rw [ite_eq_right h] at hnd ⊢; exact F.loopless d (D.vs_sub hd) hnd
  one_dangling v hv i j hi hj := by
    unfold capMate at hi hj
    by_cases h1 : F.IsD Z (v, i)
    · by_cases h2 : F.IsD Z (v, j)
      · rw [ite_eq_left h1] at hi; rw [ite_eq_left h2] at hj
        exact D.π_dang v hv i j h1 hi h2 hj
      · rw [ite_eq_right h2] at hj
        exact absurd hj (hcub' (D.vs_sub hv))
    · rw [ite_eq_right h1] at hi
      exact absurd hi (hcub' (D.vs_sub hv))
  mkd := D.mkf
  mkd_mate d := by
    unfold capMate
    by_cases h : F.IsD Z d
    · rw [ite_eq_left h]
      rcases hd : D.mkf d with _ | _
      · rcases hπ : D.mkf (D.π d) with _ | _
        · rfl
        · have := (D.mk_spec _ hπ).2.1
          rw [D.π_π, hd] at this
          exact absurd this (by decide)
      · exact (D.mk_spec d hd).2.1
    · rw [ite_eq_right h]
      have h1 : D.mkf d = false := by
        rcases hd : D.mkf d with _ | _
        · rfl
        · exact absurd (D.mk_spec d hd).1 h
      have h2 : D.mkf (F.mate d) = false := by
        rcases hd : D.mkf (F.mate d) with _ | _
        · rfl
        · exact absurd (isD_mate.mp (D.mk_spec _ hd).1) h
      rw [h1, h2]
  mkd_dangling d hd := by
    unfold capMate
    rw [ite_eq_left (D.mk_spec d hd).1]
    exact (D.mk_spec d hd).2.2
where
  hcub' {v : V} (hv : v ∈ F.vs) {i : Fin 3} : F.mate (v, i) ≠ (v, i) := hcub (v, i) hv

variable (hcub : F.Cubic) (D : CapData F Z vs')

@[simp] theorem capFrame_vs : (capFrame F hcub Z vs' D).vs = vs' := rfl

theorem capFrame_mate (d : Dart V) :
    (capFrame F hcub Z vs' D).mate d = if F.IsD Z d then D.π d else F.mate d := rfl

@[simp] theorem capFrame_mkd (d : Dart V) : (capFrame F hcub Z vs' D).mkd d = D.mkf d := rfl

theorem capFrame_mate_of_D {d : Dart V} (h : F.IsD Z d) :
    (capFrame F hcub Z vs' D).mate d = D.π d := by
  rw [capFrame_mate, ite_eq_left h]

theorem capFrame_mate_of_not_D {d : Dart V} (h : ¬ F.IsD Z d) :
    (capFrame F hcub Z vs' D).mate d = F.mate d := by
  rw [capFrame_mate, ite_eq_right h]

/-- The darts of `X` along `π` that leave `X`. -/
def piOut (X : Finset V) : Finset (Dart V) :=
  (X ×ˢ (Finset.univ : Finset (Fin 3))).filter fun d ↦
    F.IsD Z d ∧ D.π d ≠ d ∧ (D.π d).1 ∉ X

theorem mem_piOut {X : Finset V} {d : Dart V} :
    d ∈ piOut D X ↔ d.1 ∈ X ∧ F.IsD Z d ∧ D.π d ≠ d ∧ (D.π d).1 ∉ X := by
  simp [piOut]

/-- **The cuts of a cap frame**: the darts of `O` leaving `X` and the `π`-darts leaving `X`. -/
theorem card_cut_capFrame {X : Finset V} (hX : X ⊆ vs') :
    ((capFrame F hcub Z vs' D).cut X).card =
      (F.drt (X \ Z) ((F.vs \ Z) \ X)).card + (piOut D X).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext d
    rw [mem_cut, Finset.mem_union, mem_drt, mem_piOut, capFrame_mate]
    simp only [Finset.mem_sdiff]
    by_cases h : F.IsD Z d
    · rw [ite_eq_left h]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact Or.inr ⟨h1, h, h2, h3⟩
      · rintro (⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ | ⟨h1, -, h2, h3⟩)
        · exact (h.elim (fun h' ↦ h1 h') (fun h' ↦ h2 h')).elim
        · exact ⟨h1, h2, h3⟩
    · rw [ite_eq_right h]
      have hd1 : d.1 ∉ Z := fun h' ↦ h (Or.inl h')
      have hd2 : (F.mate d).1 ∉ Z := fun h' ↦ h (Or.inr h')
      constructor
      · rintro ⟨h1, -, h3⟩
        exact Or.inl ⟨⟨h1, hd1⟩, ⟨F.mate_vs d (D.vs_sub (hX h1)), hd2⟩, h3⟩
      · rintro (⟨⟨h1, -⟩, -, h3⟩ | ⟨-, h', -⟩)
        · exact ⟨h1, hcub d (D.vs_sub (hX h1)), h3⟩
        · exact absurd h' h
  · rw [Finset.disjoint_left]
    intro d h1 h2
    rw [mem_drt] at h1
    rw [mem_piOut] at h2
    rcases h2.2.1 with h | h
    · exact (Finset.mem_sdiff.mp h1.1).2 h
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1.2).1).2 h

theorem drt_sub_cut {X : Finset V} (hX : X ⊆ vs') :
    (F.drt (X \ Z) ((F.vs \ Z) \ X)).card ≤ ((capFrame F hcub Z vs' D).cut X).card := by
  rw [card_cut_capFrame hcub D hX]; omega

theorem piOut_sub_cut {X : Finset V} (hX : X ⊆ vs') :
    (piOut D X).card ≤ ((capFrame F hcub Z vs' D).cut X).card := by
  rw [card_cut_capFrame hcub D hX]; omega

/-- The active vertices of degree three of a cap frame are at most its vertices. -/
theorem deg3_capFrame_le : (capFrame F hcub Z vs' D).deg3.card ≤ vs'.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

end Frame

end GraphPuzzles.EvenCycles
