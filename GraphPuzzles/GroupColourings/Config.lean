module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Function

@[expose] public section

/-!
# Configurations and the Möbius–Kantor configuration `C(ℤ₃ × ℤ₃)`

GP V.3, Section 1. A configuration is given by its family of blocks; its points are the points
covered by the blocks. Homomorphisms are total maps on the ambient point type; only their values
on the covered points matter, so existence statements agree with the paper's maps defined on the
points of the configuration.

The eight blocks of `C(ℤ₃ × ℤ₃)` are the lines of `AG(2,3)` avoiding the origin. They are
indexed by `Fin 8` so that `{2j, 2j+1}` is the `j`-th parallel pair.
-/

namespace GraphPuzzles.GroupColourings

open scoped BigOperators

section General

variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

set_option linter.unusedSectionVars false

/-- The points covered by a family of blocks. -/
def pointsOf (S : Finset (Finset P)) : Finset P := S.biUnion id

theorem mem_pointsOf {S : Finset (Finset P)} {x : P} : x ∈ pointsOf S ↔ ∃ b ∈ S, x ∈ b := by
  simp [pointsOf]

/-- `φ` carries every block of `S` onto a block of `C(A)`: the three images are pairwise
distinct, non-zero and sum to zero. -/
def IsHomToC (A : Type*) [AddCommGroup A] (S : Finset (Finset P)) (φ : P → A) : Prop :=
  ∀ b ∈ S, (∀ y ∈ b, ∀ z ∈ b, φ y = φ z → y = z) ∧ (∀ y ∈ b, φ y ≠ 0) ∧ ∑ y ∈ b, φ y = 0

instance (A : Type*) [AddCommGroup A] [DecidableEq A] (S : Finset (Finset P)) (φ : P → A) :
    Decidable (IsHomToC A S φ) := by
  unfold IsHomToC; infer_instance

/-- A homomorphism of configurations: every block of `S` is carried onto a block of `T`. -/
def IsHom (S : Finset (Finset P)) (T : Finset (Finset Q)) (φ : P → Q) : Prop :=
  ∀ b ∈ S, b.image φ ∈ T

/-- The configuration `I` with three points and one block. Its colourings are the
3-edge-colourings. -/
def configI : Finset (Finset (Fin 3)) := {Finset.univ}

/-- A non-empty configuration is of class 1 if it admits a homomorphism to `I`. -/
def IsClassOne (S : Finset (Finset P)) : Prop :=
  S.Nonempty ∧ ∃ φ : P → Fin 3, IsHom S configI φ

/-- A non-empty configuration is of class 2 if it admits no homomorphism to `I`. -/
def IsClassTwo (S : Finset (Finset P)) : Prop :=
  S.Nonempty ∧ ¬ ∃ φ : P → Fin 3, IsHom S configI φ

/-- An isomorphism of configurations: a bijection between the covered points that carries the
blocks of `S` onto the blocks of `T`. -/
def IsIso (S : Finset (Finset P)) (T : Finset (Finset Q)) : Prop :=
  ∃ φ : P → Q, Set.BijOn φ (pointsOf S : Set P) (pointsOf T : Set Q) ∧
    S.image (Finset.image φ) = T

theorem pointsOf_image (S : Finset (Finset P)) (φ : P → Q) :
    pointsOf (S.image (Finset.image φ)) = (pointsOf S).image φ := by
  ext y
  simp only [mem_pointsOf, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hy⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, ⟨b, hb, hx⟩, rfl⟩
  · rintro ⟨x, ⟨b, hb, hx⟩, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, Finset.mem_image_of_mem φ hx⟩

/-- An injective map on the covered points that carries `S` onto `T` is an isomorphism. -/
theorem isIso_of_injOn (S : Finset (Finset P)) (T : Finset (Finset Q)) (φ : P → Q)
    (hinj : ∀ x ∈ pointsOf S, ∀ y ∈ pointsOf S, φ x = φ y → x = y)
    (himg : S.image (Finset.image φ) = T) : IsIso S T := by
  refine ⟨φ, ?_, himg⟩
  have hpts : pointsOf T = (pointsOf S).image φ := by rw [← himg, pointsOf_image]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hpts]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hx)
  · intro x hx y hy hxy
    exact hinj x hx y hy hxy
  · intro y hy
    rw [hpts] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx, rfl⟩

/-- Isomorphism is transitive. -/
theorem IsIso.trans {R : Type*} [DecidableEq R] {S : Finset (Finset P)} {T : Finset (Finset Q)}
    {U : Finset (Finset R)} (h₁ : IsIso S T) (h₂ : IsIso T U) : IsIso S U := by
  obtain ⟨φ, hφ, hST⟩ := h₁
  obtain ⟨ψ, hψ, hTU⟩ := h₂
  refine ⟨ψ ∘ φ, hψ.comp hφ, ?_⟩
  rw [← hTU, ← hST, Finset.image_image]
  apply Finset.image_congr
  intro b _
  simp [Finset.image_image]

/-- A homomorphism restricts to subconfigurations. -/
theorem IsHomToC.mono {A : Type*} [AddCommGroup A] {S S' : Finset (Finset P)} {φ : P → A}
    (h : IsHomToC A S φ) (hS : S' ⊆ S) : IsHomToC A S' φ :=
  fun b hb ↦ h b (hS hb)

theorem IsHom.mono {S S' : Finset (Finset P)} {T : Finset (Finset Q)} {φ : P → Q}
    (h : IsHom S T φ) (hS : S' ⊆ S) : IsHom S' T φ :=
  fun b hb ↦ h b (hS hb)

/-- Pull a homomorphism back along a map carrying `S` into `T`. -/
theorem IsHomToC.comp {A : Type*} [AddCommGroup A] {S : Finset (Finset P)}
    {T : Finset (Finset Q)} {g : P → Q} (hg : Function.Injective g)
    (hST : ∀ b ∈ S, b.image g ∈ T) {φ : Q → A} (hφ : IsHomToC A T φ) :
    IsHomToC A S (φ ∘ g) := by
  intro b hb
  obtain ⟨h1, h2, h3⟩ := hφ _ (hST b hb)
  refine ⟨fun y hy z hz hyz ↦ hg (h1 _ (Finset.mem_image_of_mem g hy) _
      (Finset.mem_image_of_mem g hz) hyz), fun y hy ↦ h2 _ (Finset.mem_image_of_mem g hy), ?_⟩
  rw [Finset.sum_image (fun y _ z _ hyz ↦ hg hyz)] at h3
  simpa using h3

theorem IsHom.comp {R : Type*} [DecidableEq R] {S : Finset (Finset P)} {T : Finset (Finset Q)}
    {U : Finset (Finset R)} {g : P → Q} (hST : IsHom S T g) {φ : Q → R} (hφ : IsHom T U φ) :
    IsHom S U (φ ∘ g) := by
  intro b hb
  have := hφ _ (hST b hb)
  rwa [Finset.image_image] at this

end General

/-! ## The Möbius–Kantor configuration -/

/-- Points of the affine plane `AG(2,3)`, the group `ℤ₃ × ℤ₃`. -/
abbrev Pt := ZMod 3 × ZMod 3

/-- The eight blocks of `C(ℤ₃ × ℤ₃)`, the lines of `AG(2,3)` that avoid the origin. The pairs
`{0,1}`, `{2,3}`, `{4,5}`, `{6,7}` are the parallel pairs, parallel to the lines `y = 0`,
`x = 0`, `x = y` and `x = -y` through the origin. -/
def blk : Fin 8 → Finset Pt
  | 0 => {(0, 1), (1, 1), (2, 1)}
  | 1 => {(0, 2), (1, 2), (2, 2)}
  | 2 => {(1, 0), (1, 1), (1, 2)}
  | 3 => {(2, 0), (2, 1), (2, 2)}
  | 4 => {(1, 0), (2, 1), (0, 2)}
  | 5 => {(2, 0), (0, 1), (1, 2)}
  | 6 => {(1, 0), (0, 1), (2, 2)}
  | 7 => {(2, 0), (0, 2), (1, 1)}

/-- The blocks of `C(ℤ₃ × ℤ₃)`. -/
def C33 : Finset (Finset Pt) := Finset.univ.image blk

theorem blk_injective : Function.Injective blk := by decide +kernel

theorem mem_C33 {b : Finset Pt} : b ∈ C33 ↔ ∃ i, blk i = b := by simp [C33]

theorem blk_mem_C33 (i : Fin 8) : blk i ∈ C33 := mem_C33.mpr ⟨i, rfl⟩

theorem C33_card : C33.card = 8 := by
  rw [C33, Finset.card_image_of_injective _ blk_injective]
  rfl

private theorem triple_mem_C33 :
    ∀ x y z : Pt, (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y + z = 0) →
      ∃ i, blk i = {x, y, z} := by
  decide +kernel

private theorem blk_props : ∀ i : Fin 8,
    (blk i).card = 3 ∧ (0 : Pt) ∉ blk i ∧ ∑ a ∈ blk i, a = 0 := by
  decide +kernel

/-- The blocks of `C(ℤ₃ × ℤ₃)` are exactly the three-element sets of non-zero elements with
sum zero. -/
theorem mem_C33_iff (t : Finset Pt) :
    t ∈ C33 ↔ t.card = 3 ∧ (0 : Pt) ∉ t ∧ ∑ a ∈ t, a = 0 := by
  constructor
  · intro ht
    obtain ⟨i, rfl⟩ := mem_C33.mp ht
    exact blk_props i
  · rintro ⟨hc, h0, hs⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
    have hx : x ≠ 0 := fun h ↦ h0 (by simp [h])
    have hy : y ≠ 0 := fun h ↦ h0 (by simp [h])
    have hz : z ≠ 0 := fun h ↦ h0 (by simp [h])
    have hsum : x + y + z = 0 := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
        Finset.sum_singleton] at hs
      rw [← hs, add_assoc]
    obtain ⟨i, hi⟩ := triple_mem_C33 x y z ⟨hxy, hxz, hyz, hx, hy, hz, hsum⟩
    exact mem_C33.mpr ⟨i, hi⟩

theorem card_of_mem_C33 {b : Finset Pt} (hb : b ∈ C33) : b.card = 3 :=
  ((mem_C33_iff b).mp hb).1

/-! ## Parallel pairs, triangles, common points -/

/-- `O` contains a parallel pair: two disjoint blocks. -/
def HasParallelPair (O : Finset (Finset Pt)) : Prop := ∃ b ∈ O, ∃ b' ∈ O, Disjoint b b'

/-- Three blocks form a triangle: pairwise distinct, pairwise non-parallel, no common point. -/
def IsTriangle (b₁ b₂ b₃ : Finset Pt) : Prop :=
  b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧ ¬ Disjoint b₁ b₂ ∧ ¬ Disjoint b₁ b₃ ∧ ¬ Disjoint b₂ b₃ ∧
    b₁ ∩ b₂ ∩ b₃ = ∅

/-- `O` contains a triangle. -/
def HasTriangle (O : Finset (Finset Pt)) : Prop :=
  ∃ b₁ ∈ O, ∃ b₂ ∈ O, ∃ b₃ ∈ O, IsTriangle b₁ b₂ b₃

/-- All blocks of `O` pass through a common point of `ℤ₃² \ {0}`. -/
def HasCommonPoint (O : Finset (Finset Pt)) : Prop := ∃ x : Pt, x ≠ 0 ∧ ∀ b ∈ O, x ∈ b

/-- `𝓜ₓ`: the five blocks of `C(ℤ₃ × ℤ₃)` that miss `x`. -/
def Mx (x : Pt) : Finset (Finset Pt) := C33.filter fun b ↦ x ∉ b

theorem Mx_subset (x : Pt) : Mx x ⊆ C33 := Finset.filter_subset _ _

instance : DecidablePred HasParallelPair := fun O ↦ by unfold HasParallelPair; infer_instance
instance (b₁ b₂ b₃ : Finset Pt) : Decidable (IsTriangle b₁ b₂ b₃) := by
  unfold IsTriangle; infer_instance
instance : DecidablePred HasTriangle := fun O ↦ by unfold HasTriangle; infer_instance
instance : DecidablePred HasCommonPoint := fun O ↦ by unfold HasCommonPoint; infer_instance

/-! ## Index sets of blocks -/

/-- Index-level versions of the three predicates, used by kernel checks. -/
def parI (I : Finset (Fin 8)) : Prop := ∃ i ∈ I, ∃ j ∈ I, Disjoint (blk i) (blk j)

def triI (I : Finset (Fin 8)) : Prop :=
  ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, IsTriangle (blk i) (blk j) (blk k)

def comI (I : Finset (Fin 8)) : Prop := ∃ x : Pt, x ≠ 0 ∧ ∀ i ∈ I, x ∈ blk i

instance (I : Finset (Fin 8)) : Decidable (parI I) := by unfold parI; infer_instance
instance (I : Finset (Fin 8)) : Decidable (triI I) := by unfold triI; infer_instance
instance (I : Finset (Fin 8)) : Decidable (comI I) := by unfold comI; infer_instance

theorem hasParallelPair_image (I : Finset (Fin 8)) : HasParallelPair (I.image blk) ↔ parI I := by
  simp [HasParallelPair, parI]

theorem hasTriangle_image (I : Finset (Fin 8)) : HasTriangle (I.image blk) ↔ triI I := by
  simp [HasTriangle, triI]

theorem hasCommonPoint_image (I : Finset (Fin 8)) :
    HasCommonPoint (I.image blk) ↔ comI I := by
  simp [HasCommonPoint, comI]

/-- The index set of a family of blocks. -/
def idxOf (S : Finset (Finset Pt)) : Finset (Fin 8) := Finset.univ.filter fun i ↦ blk i ∈ S

theorem image_idxOf {S : Finset (Finset Pt)} (hS : S ⊆ C33) : (idxOf S).image blk = S := by
  ext b
  simp only [idxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hb
    obtain ⟨i, rfl⟩ := mem_C33.mp (hS hb)
    exact ⟨i, hb, rfl⟩

theorem sdiff_eq_image_compl {S : Finset (Finset Pt)} (_hS : S ⊆ C33) :
    C33 \ S = (idxOf S)ᶜ.image blk := by
  ext b
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_compl, idxOf, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hb, hbS⟩
    obtain ⟨i, rfl⟩ := mem_C33.mp hb
    exact ⟨i, hbS, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨blk_mem_C33 i, hi⟩

theorem card_idxOf {S : Finset (Finset Pt)} (hS : S ⊆ C33) : (idxOf S).card = S.card := by
  conv_rhs => rw [← image_idxOf hS]
  rw [Finset.card_image_of_injective _ blk_injective]

end GraphPuzzles.GroupColourings
