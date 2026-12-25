module

public import GraphPuzzles.GroupColourings.Config
public import GraphPuzzles.Graph.Model

@[expose] public section

/-!
# Proper `A`-colourings and colourings by configurations (GP V.3, Section 1)

Graphs are `GraphPuzzles.LoopMultigraph`s; loops and parallel edges are allowed, and the
colours at a vertex are the colours of its half-edges, so a loop contributes its colour twice.

* `IsProperColouring G c`: all colours are non-zero, the colours of the half-edges at every
  vertex sum to zero, and distinct half-edges at a vertex have distinct colours.
* `IsConfigColouring G B c`: at every vertex the half-edges receive distinct points, and the
  set of these points is a block of `B`.

For cubic graphs the proper `ℤ₃ × ℤ₃`-colourings are exactly the colourings by the
Möbius–Kantor configuration `C(ℤ₃ × ℤ₃)` (`isProperColouring_iff_isConfigColouring_C33`), and a
graph has one if and only if it has an `AG(2,3)`-colouring leaving a point unused
(`exists_properColouring_iff_AG23`).
-/

namespace GraphPuzzles.GroupColourings

open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A proper `A`-colouring of a graph. -/
def IsProperColouring {A : Type*} [AddCommGroup A] (G : LoopMultigraph V E) (c : E → A) :
    Prop :=
  (∀ e, c e ≠ 0) ∧ (∀ v, ∑ h : G.halfEdgesAt v, c h.1.1 = 0) ∧
    ∀ v (h₁ h₂ : G.halfEdgesAt v), c h₁.1.1 = c h₂.1.1 → h₁ = h₂

/-- A colouring by the configuration with block family `B`. -/
def IsConfigColouring {P : Type*} [DecidableEq P] (G : LoopMultigraph V E)
    (B : Finset (Finset P)) (c : E → P) : Prop :=
  ∀ v, Function.Injective (fun h : G.halfEdgesAt v ↦ c h.1.1) ∧
    Finset.univ.image (fun h : G.halfEdgesAt v ↦ c h.1.1) ∈ B

/-- **Proper `ℤ₃ × ℤ₃`-colourings are Möbius–Kantor colourings** (Section 1). -/
theorem isProperColouring_iff_isConfigColouring_C33 (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) (c : E → Pt) :
    IsProperColouring G c ↔ IsConfigColouring G C33 c := by
  classical
  constructor
  · rintro ⟨h0, hs, hi⟩ v
    have hinj : Function.Injective (fun h : G.halfEdgesAt v ↦ c h.1.1) :=
      fun h₁ h₂ h ↦ hi v h₁ h₂ h
    refine ⟨hinj, (mem_C33_iff _).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; exact hcubic v
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun h ↦ h0 _
    · rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]; exact hs v
  · intro hc
    refine ⟨?_, ?_, ?_⟩
    · intro e
      have hm := (hc (G.endAt e 0)).2
      have he : c e ∈ Finset.univ.image
          (fun h : G.halfEdgesAt (G.endAt e 0) ↦ c h.1.1) :=
        Finset.mem_image.mpr ⟨⟨(e, 0), rfl⟩, Finset.mem_univ _, rfl⟩
      intro h0
      rw [h0] at he
      exact ((mem_C33_iff _).mp hm).2.1 he
    · intro v
      obtain ⟨hinj, hm⟩ := hc v
      have := ((mem_C33_iff _).mp hm).2.2
      rwa [Finset.sum_image (fun x _ y _ h ↦ hinj h)] at this
    · intro v h₁ h₂ h
      exact (hc v).1 h

/-- The lines of the affine plane `AG(2,3)`. -/
def AG23 : Finset (Finset Pt) :=
  Finset.univ.filter fun t : Finset Pt ↦ t.card = 3 ∧ ∑ a ∈ t, a = 0

theorem mem_AG23 (t : Finset Pt) : t ∈ AG23 ↔ t.card = 3 ∧ ∑ a ∈ t, a = 0 := by
  simp [AG23]

private theorem three_smul_pt (p : Pt) : (3 : ℕ) • p = 0 := by
  have : ∀ p : Pt, p + p + p = 0 := by decide
  rw [succ_nsmul, succ_nsmul, one_nsmul]; exact this p

/-- A cubic graph has a proper `ℤ₃ × ℤ₃`-colouring if and only if it has an
`AG(2,3)`-colouring that leaves one of the nine points unused (Section 1). -/
theorem exists_properColouring_iff_AG23 (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) :
    (∃ c : E → Pt, IsProperColouring G c) ↔
      ∃ c : E → Pt, IsConfigColouring G AG23 c ∧ ∃ p : Pt, ∀ e, c e ≠ p := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun v ↦ ⟨hc.2.2 v, ?_⟩, 0, hc.1⟩
    have hm := ((isProperColouring_iff_isConfigColouring_C33 G hcubic c).mp hc v).2
    obtain ⟨h3, -, hs⟩ := (mem_C33_iff _).mp hm
    exact (mem_AG23 _).mpr ⟨h3, hs⟩
  · rintro ⟨c, hc, p, hp⟩
    refine ⟨fun e ↦ c e - p, (isProperColouring_iff_isConfigColouring_C33 G hcubic _).mpr ?_⟩
    intro v
    obtain ⟨hinj, hm⟩ := hc v
    obtain ⟨h3, hs⟩ := (mem_AG23 _).mp hm
    have hinj' : Function.Injective (fun h : G.halfEdgesAt v ↦ c h.1.1 - p) :=
      fun h₁ h₂ h ↦ hinj (sub_left_inj.mp h)
    refine ⟨hinj', (mem_C33_iff _).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Finset.card_image_of_injective _ hinj', Finset.card_univ]; exact hcubic v
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun h h0 ↦ hp _ (sub_eq_zero.mp h0)
    · rw [Finset.sum_image (fun x _ y _ h ↦ hinj' h), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ]
      rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)] at hs
      have hd : Fintype.card (G.halfEdgesAt v) = 3 := hcubic v
      rw [hs, hd, three_smul_pt, sub_zero]

end GraphPuzzles.GroupColourings
