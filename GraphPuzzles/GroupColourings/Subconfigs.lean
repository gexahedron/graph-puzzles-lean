module

public import GraphPuzzles.GroupColourings.Mitre
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Theorem subconfigs (GP V.3, Theorem 1.2)

Homomorphisms from the subconfigurations of the Möbius–Kantor configuration `C(ℤ₃ × ℤ₃)` to
`I`, `C(ℤ₄ × ℤ₂)`, `C(ℤ₁₀)` and `C(ℤ₁₁)`.

The proof follows the paper. Parallel pairs give the coset homomorphisms to `I`; a common
point gives `𝓜ₓ ⊆ 𝓢` and Lemma mitre; a triangle is moved by an element of `GL(2,3)` to the
standard triangle, after which `𝓢` is one of three explicit configurations. The paper's
finite claims (the trichotomy, the existence of the normalising linear map, Table 1 and the
counts) are kernel-checked by `decide +kernel` on index sets of blocks.
-/

namespace GraphPuzzles.GroupColourings

open scoped BigOperators

/-! ## Parallel pairs: class 1 -/

/-- `ZMod 3` is `Fin 3`. -/
def toFin3 (t : ZMod 3) : Fin 3 := t

/-- The coset homomorphism attached to the `j`-th parallel class: the index of the coset of the
line through the origin parallel to the pair `{2j, 2j+1}`. -/
def cosetMap : Fin 4 → Pt → Fin 3
  | 0 => fun p ↦ toFin3 p.2
  | 1 => fun p ↦ toFin3 p.1
  | 2 => fun p ↦ toFin3 (p.1 - p.2)
  | 3 => fun p ↦ toFin3 (p.1 + p.2)

private theorem coset_check : ∀ j : Fin 4, ∀ i : Fin 8, i.val / 2 ≠ j.val →
    (blk i).image (cosetMap j) = Finset.univ := by
  decide +kernel

private theorem disjoint_check : ∀ i i' k : Fin 8, Disjoint (blk i) (blk i') →
    k.val / 2 = i.val / 2 → k = i ∨ k = i' := by
  decide +kernel

/-- If `𝓞` contains a parallel pair, then `𝓢` is of class 1. -/
theorem isClassOne_of_hasParallelPair {S : Finset (Finset Pt)} (hS : S ⊆ C33)
    (hne : S.Nonempty) (h : HasParallelPair (C33 \ S)) : IsClassOne S := by
  obtain ⟨b, hb, b', hb', hd⟩ := h
  obtain ⟨i, rfl⟩ := mem_C33.mp (Finset.mem_sdiff.mp hb).1
  obtain ⟨i', rfl⟩ := mem_C33.mp (Finset.mem_sdiff.mp hb').1
  have hi : i.val / 2 < 4 := by have := i.isLt; omega
  refine ⟨hne, cosetMap ⟨i.val / 2, hi⟩, ?_⟩
  intro c hc
  obtain ⟨k, rfl⟩ := mem_C33.mp (hS hc)
  have hk : k.val / 2 ≠ i.val / 2 := by
    intro hk
    rcases disjoint_check i i' k hd hk with rfl | rfl
    · exact (Finset.mem_sdiff.mp hb).2 hc
    · exact (Finset.mem_sdiff.mp hb').2 hc
  simp only [configI, Finset.mem_singleton]
  exact coset_check _ k hk

/-! ## A common point: Lemma mitre -/

/-- `I` is isomorphic to `C(ℤ₂ × ℤ₂)`. -/
def z2pt : Fin 3 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 1)]

private theorem z2pt_check :
    Function.Injective z2pt ∧ (∀ t, z2pt t ≠ 0) ∧ ∑ t, z2pt t = 0 := by
  decide +kernel

theorem injOn_of_image_eq_univ {b : Finset Pt} (hb : b.card = 3) {ψ : Pt → Fin 3}
    (h : b.image ψ = Finset.univ) : ∀ y ∈ b, ∀ z ∈ b, ψ y = ψ z → y = z := by
  have hc : (b.image ψ).card = b.card := by rw [h, hb]; rfl
  intro y hy z hz hyz
  exact Finset.card_image_iff.mp hc hy hz hyz

/-- A homomorphism to `I` composed with `I ≅ C(ℤ₂ × ℤ₂)`. -/
theorem isHomToC_z2_of_isHom {S : Finset (Finset Pt)} (hS : S ⊆ C33) {ψ : Pt → Fin 3}
    (h : IsHom S configI ψ) : IsHomToC (ZMod 2 × ZMod 2) S (z2pt ∘ ψ) := by
  intro b hb
  have himg : b.image ψ = Finset.univ := by simpa [configI] using h b hb
  have hinj := injOn_of_image_eq_univ (card_of_mem_C33 (hS hb)) himg
  refine ⟨fun y hy z hz hyz ↦ hinj y hy z hz (z2pt_check.1 hyz),
    fun y _ ↦ z2pt_check.2.1 _, ?_⟩
  have := z2pt_check.2.2
  rw [← himg, Finset.sum_image (fun y hy z hz hyz ↦ hinj y hy z hz hyz)] at this
  simpa using this

/-- An element of a group of exponent `n` with `3 ∤ n` does not have order `3`. -/
theorem addOrderOf_ne_three_of_nsmul {A : Type*} [AddCommGroup A] {n : ℕ} (hn : ¬ 3 ∣ n)
    (h : ∀ a : A, n • a = 0) (a : A) : addOrderOf a ≠ 3 := by
  intro h3
  exact hn (h3 ▸ addOrderOf_dvd_of_nsmul_eq_zero (h a))

private theorem exp_z22 : ∀ a : ZMod 2 × ZMod 2, 2 • a = 0 := by decide +kernel
private theorem exp_z42 : ∀ a : ZMod 4 × ZMod 2, 4 • a = 0 := by decide +kernel
private theorem exp_z10 : ∀ a : ZMod 10, 10 • a = 0 := by decide +kernel
private theorem exp_z11 : ∀ a : ZMod 11, 11 • a = 0 := by decide +kernel

theorem z22_no_order_three : ∀ a : ZMod 2 × ZMod 2, addOrderOf a ≠ 3 :=
  addOrderOf_ne_three_of_nsmul (by norm_num) exp_z22
/-- `ℤ₄ × ℤ₂` has no element of order 3. -/
theorem z42_no_order_three : ∀ a : ZMod 4 × ZMod 2, addOrderOf a ≠ 3 :=
  addOrderOf_ne_three_of_nsmul (by norm_num) exp_z42
/-- `ℤ₁₀` has no element of order 3. -/
theorem z10_no_order_three : ∀ a : ZMod 10, addOrderOf a ≠ 3 :=
  addOrderOf_ne_three_of_nsmul (by norm_num) exp_z10
/-- `ℤ₁₁` has no element of order 3. -/
theorem z11_no_order_three : ∀ a : ZMod 11, addOrderOf a ≠ 3 :=
  addOrderOf_ne_three_of_nsmul (by norm_num) exp_z11

/-- If all blocks of `𝓞` pass through `x`, then `𝓜ₓ ⊆ 𝓢`. -/
theorem Mx_subset_of_common {S : Finset (Finset Pt)} {x : Pt}
    (hx : ∀ b ∈ C33 \ S, x ∈ b) : Mx x ⊆ S := by
  intro b hb
  rw [Mx, Finset.mem_filter] at hb
  by_contra hbS
  exact hb.2 (hx b (Finset.mem_sdiff.mpr ⟨hb.1, hbS⟩))

/-- Part (iii): no homomorphism to `C(A)` when `A` has no element of order 3. -/
theorem not_isHomToC_of_common {S : Finset (Finset Pt)} {x : Pt} (hx0 : x ≠ 0)
    (hx : ∀ b ∈ C33 \ S, x ∈ b) {A : Type*} [AddCommGroup A]
    (hA : ∀ a : A, addOrderOf a ≠ 3) (φ : Pt → A) : ¬ IsHomToC A S φ :=
  fun h ↦ not_isHomToC_Mx hA hx0 φ (h.mono (Mx_subset_of_common hx))

/-- A common point of the omitted blocks forces class 2. -/
theorem not_isHom_I_of_common {S : Finset (Finset Pt)} (hS : S ⊆ C33) {x : Pt} (hx0 : x ≠ 0)
    (hx : ∀ b ∈ C33 \ S, x ∈ b) : ¬ ∃ ψ : Pt → Fin 3, IsHom S configI ψ := by
  rintro ⟨ψ, hψ⟩
  exact not_isHomToC_of_common hx0 hx z22_no_order_three _ (isHomToC_z2_of_isHom hS hψ)

/-! ## A triangle: normalisation by `GL(2,3)` -/

/-- The 48 elements of `GL(2,3)`, as rows. -/
def glMat : Fin 48 → (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) := ![((0, 1), (1, 0)), ((0, 1), (1, 1)), ((0, 1), (1, 2)), ((0, 1), (2, 0)), ((0, 1), (2, 1)), ((0, 1), (2, 2)), ((0, 2), (1, 0)), ((0, 2), (1, 1)), ((0, 2), (1, 2)), ((0, 2), (2, 0)), ((0, 2), (2, 1)), ((0, 2), (2, 2)), ((1, 0), (0, 1)), ((1, 0), (0, 2)), ((1, 0), (1, 1)), ((1, 0), (1, 2)), ((1, 0), (2, 1)), ((1, 0), (2, 2)), ((1, 1), (0, 1)), ((1, 1), (0, 2)), ((1, 1), (1, 0)), ((1, 1), (1, 2)), ((1, 1), (2, 0)), ((1, 1), (2, 1)), ((1, 2), (0, 1)), ((1, 2), (0, 2)), ((1, 2), (1, 0)), ((1, 2), (1, 1)), ((1, 2), (2, 0)), ((1, 2), (2, 2)), ((2, 0), (0, 1)), ((2, 0), (0, 2)), ((2, 0), (1, 1)), ((2, 0), (1, 2)), ((2, 0), (2, 1)), ((2, 0), (2, 2)), ((2, 1), (0, 1)), ((2, 1), (0, 2)), ((2, 1), (1, 0)), ((2, 1), (1, 1)), ((2, 1), (2, 0)), ((2, 1), (2, 2)), ((2, 2), (0, 1)), ((2, 2), (0, 2)), ((2, 2), (1, 0)), ((2, 2), (1, 2)), ((2, 2), (2, 0)), ((2, 2), (2, 1))]
def glPerm : Fin 48 → Fin 8 → Fin 8 := ![![2, 3, 0, 1, 5, 4, 6, 7], ![2, 3, 5, 4, 6, 7, 0, 1], ![2, 3, 6, 7, 0, 1, 5, 4], ![2, 3, 1, 0, 7, 6, 4, 5], ![2, 3, 4, 5, 1, 0, 7, 6], ![2, 3, 7, 6, 4, 5, 1, 0], ![3, 2, 0, 1, 6, 7, 5, 4], ![3, 2, 6, 7, 5, 4, 0, 1], ![3, 2, 5, 4, 0, 1, 6, 7], ![3, 2, 1, 0, 4, 5, 7, 6], ![3, 2, 7, 6, 1, 0, 4, 5], ![3, 2, 4, 5, 7, 6, 1, 0], ![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 2, 3, 6, 7, 4, 5], ![5, 4, 2, 3, 7, 6, 0, 1], ![4, 5, 2, 3, 0, 1, 7, 6], ![6, 7, 2, 3, 1, 0, 5, 4], ![7, 6, 2, 3, 5, 4, 1, 0], ![0, 1, 4, 5, 6, 7, 2, 3], ![1, 0, 6, 7, 4, 5, 2, 3], ![4, 5, 0, 1, 7, 6, 2, 3], ![5, 4, 7, 6, 0, 1, 2, 3], ![6, 7, 1, 0, 5, 4, 2, 3], ![7, 6, 5, 4, 1, 0, 2, 3], ![0, 1, 6, 7, 2, 3, 4, 5], ![1, 0, 4, 5, 2, 3, 6, 7], ![5, 4, 0, 1, 2, 3, 7, 6], ![4, 5, 7, 6, 2, 3, 0, 1], ![7, 6, 1, 0, 2, 3, 5, 4], ![6, 7, 5, 4, 2, 3, 1, 0], ![0, 1, 3, 2, 7, 6, 5, 4], ![1, 0, 3, 2, 5, 4, 7, 6], ![6, 7, 3, 2, 4, 5, 0, 1], ![7, 6, 3, 2, 0, 1, 4, 5], ![5, 4, 3, 2, 1, 0, 6, 7], ![4, 5, 3, 2, 6, 7, 1, 0], ![0, 1, 5, 4, 3, 2, 7, 6], ![1, 0, 7, 6, 3, 2, 5, 4], ![6, 7, 0, 1, 3, 2, 4, 5], ![7, 6, 4, 5, 3, 2, 0, 1], ![4, 5, 1, 0, 3, 2, 6, 7], ![5, 4, 6, 7, 3, 2, 1, 0], ![0, 1, 7, 6, 5, 4, 3, 2], ![1, 0, 5, 4, 7, 6, 3, 2], ![7, 6, 0, 1, 4, 5, 3, 2], ![6, 7, 4, 5, 0, 1, 3, 2], ![5, 4, 1, 0, 6, 7, 3, 2], ![4, 5, 6, 7, 1, 0, 3, 2]]

/-- The linear map with the given rows. -/
def gmap (m : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) (p : Pt) : Pt :=
  (m.1.1 * p.1 + m.1.2 * p.2, m.2.1 * p.1 + m.2.2 * p.2)

theorem glPerm_spec : ∀ k : Fin 48, ∀ i : Fin 8,
    (blk i).image (gmap (glMat k)) = blk (glPerm k i) := by
  decide +kernel

theorem gmap_injective : ∀ k : Fin 48, Function.Injective (gmap (glMat k)) := by
  decide +kernel

theorem image_gmap (k : Fin 48) (I : Finset (Fin 8)) :
    (I.image blk).image (Finset.image (gmap (glMat k))) = (I.image (glPerm k)).image blk := by
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact glPerm_spec k i

/-- Index sets of the three normal forms: `{B₁,…,B₅}`, `{B₁,B₃,B₄,B₅}`, `{B₁,B₂,B₄,B₅}`. -/
def S5I : Finset (Fin 8) := {0, 1, 2, 5, 7}
def S4aI : Finset (Fin 8) := {1, 2, 5, 7}
def S4bI : Finset (Fin 8) := {0, 2, 5, 7}

/-- The configuration `A₅`: the five lines `B₁, …, B₅` of the proof of Theorem 1.2. -/
def A5 : Finset (Finset Pt) :=
  {{(1, 0), (1, 1), (1, 2)}, {(0, 1), (1, 1), (2, 1)}, {(0, 2), (1, 2), (2, 2)},
    {(2, 0), (0, 1), (1, 2)}, {(2, 0), (0, 2), (1, 1)}}

theorem A5_eq : A5 = S5I.image blk := by decide +kernel

/-- Points of the Fano plane `PG(2,2)`: the non-zero vectors of `ℤ₂³`. -/
abbrev Fano := Fin 3 → ZMod 2

/-- `F₄`: the three lines of the Fano plane through `a = e₀` and the line through `e₁, e₂`. -/
def F4 : Finset (Finset Fano) :=
  {{![1, 0, 0], ![0, 1, 0], ![1, 1, 0]}, {![1, 0, 0], ![0, 0, 1], ![1, 0, 1]},
    {![1, 0, 0], ![0, 1, 1], ![1, 1, 1]}, {![0, 1, 0], ![0, 0, 1], ![0, 1, 1]}}

/-- `F₄` consists of four lines of the Fano plane that cover all seven points. -/
theorem F4_description : F4.card = 4 ∧
    (∀ b ∈ F4, b.card = 3 ∧ (0 : Fano) ∉ b ∧ ∑ y ∈ b, y = 0) ∧
    pointsOf F4 = Finset.univ.erase 0 := by
  decide +kernel

/-- Explicit isomorphisms `{B₁,B₃,B₄,B₅} → F₄` and `{B₁,B₂,B₄,B₅} → F₄`. -/
def f4IsoA (p : Pt) : Fano :=
  (![![![0, 0, 0], ![1, 0, 1], ![0, 1, 0]], ![![1, 1, 1], ![0, 1, 1], ![1, 0, 0]],
    ![![0, 0, 1], ![0, 0, 0], ![1, 1, 0]]] : Fin 3 → Fin 3 → Fano) p.1 p.2

def f4IsoB (p : Pt) : Fano :=
  (![![![0, 0, 0], ![0, 0, 1], ![1, 1, 0]], ![![1, 1, 1], ![1, 0, 0], ![0, 1, 1]],
    ![![0, 1, 0], ![1, 0, 1], ![0, 0, 0]]] : Fin 3 → Fin 3 → Fano) p.1 p.2

private theorem f4IsoA_check :
    (∀ a ∈ pointsOf (S4aI.image blk), ∀ b ∈ pointsOf (S4aI.image blk), f4IsoA a = f4IsoA b → a = b)
      ∧ (S4aI.image blk).image (Finset.image f4IsoA) = F4 := by
  decide +kernel

private theorem f4IsoB_check :
    (∀ a ∈ pointsOf (S4bI.image blk), ∀ b ∈ pointsOf (S4bI.image blk), f4IsoB a = f4IsoB b → a = b)
      ∧ (S4bI.image blk).image (Finset.image f4IsoB) = F4 := by
  decide +kernel

theorem S4a_isIso_F4 : IsIso (S4aI.image blk) F4 :=
  isIso_of_injOn _ _ _ f4IsoA_check.1 f4IsoA_check.2

theorem S4b_isIso_F4 : IsIso (S4bI.image blk) F4 :=
  isIso_of_injOn _ _ _ f4IsoB_check.1 f4IsoB_check.2

/-- `A₅` is a copy of `F₄` together with a fifth line that contains exactly one further point
(Král' et al., Section 2). -/
theorem A5_description : S4aI.image blk ⊆ A5 ∧ (A5 \ S4aI.image blk).card = 1 ∧
    (∀ b ∈ A5 \ S4aI.image blk, (b \ pointsOf (S4aI.image blk)).card = 1) ∧
    (pointsOf A5).card = 8 := by
  decide +kernel

/-- `F₄` is of class 2: three blocks through a point and a fourth block meeting them in three
further points cannot be 3-coloured (Král' et al., Section 2). -/
theorem not_isHom_I_of_pattern {P : Type*} [DecidableEq P] {S : Finset (Finset P)}
    {p y₁ y₂ y₃ : P} {b₁ b₂ b₃ : Finset P} (h₁ : b₁ ∈ S) (h₂ : b₂ ∈ S) (h₃ : b₃ ∈ S)
    (h₄ : ({y₁, y₂, y₃} : Finset P) ∈ S) (hc : b₁.card = 3 ∧ b₂.card = 3 ∧ b₃.card = 3)
    (hp : p ∈ b₁ ∧ p ∈ b₂ ∧ p ∈ b₃) (hy : y₁ ∈ b₁ ∧ y₂ ∈ b₂ ∧ y₃ ∈ b₃)
    (hne : y₁ ≠ p ∧ y₂ ≠ p ∧ y₃ ≠ p) (hd : y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    ¬ ∃ ψ : P → Fin 3, IsHom S configI ψ := by
  rintro ⟨ψ, hψ⟩
  have inj : ∀ b ∈ S, b.card = 3 → ∀ y ∈ b, ∀ z ∈ b, ψ y = ψ z → y = z := by
    intro b hb hcard y hy z hz hyz
    have himg : b.image ψ = Finset.univ := by simpa [configI] using hψ b hb
    have hc' : (b.image ψ).card = b.card := by rw [himg, hcard]; rfl
    exact Finset.card_image_iff.mp hc' hy hz hyz
  have h4c : ({y₁, y₂, y₃} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]),
      Finset.card_insert_of_notMem (by simp [hd.2.2]), Finset.card_singleton]
  have e₁ : ψ y₁ ≠ ψ p := fun h ↦ hne.1 (inj b₁ h₁ hc.1 _ hy.1 _ hp.1 h)
  have e₂ : ψ y₂ ≠ ψ p := fun h ↦ hne.2.1 (inj b₂ h₂ hc.2.1 _ hy.2.1 _ hp.2.1 h)
  have e₃ : ψ y₃ ≠ ψ p := fun h ↦ hne.2.2 (inj b₃ h₃ hc.2.2 _ hy.2.2 _ hp.2.2 h)
  have e₁₂ : ψ y₁ ≠ ψ y₂ := fun h ↦ hd.1 (inj _ h₄ h4c _ (by simp) _ (by simp) h)
  have e₁₃ : ψ y₁ ≠ ψ y₃ := fun h ↦ hd.2.1 (inj _ h₄ h4c _ (by simp) _ (by simp) h)
  have e₂₃ : ψ y₂ ≠ ψ y₃ := fun h ↦ hd.2.2 (inj _ h₄ h4c _ (by simp) _ (by simp) h)
  have key : ∀ u v₁ v₂ v₃ : Fin 3, v₁ ≠ u → v₂ ≠ u → v₃ ≠ u → v₁ ≠ v₂ → v₁ ≠ v₃ →
      v₂ ≠ v₃ → False := by decide
  exact key _ _ _ _ e₁ e₂ e₃ e₁₂ e₁₃ e₂₃

/-- `F₄` is of class 2. -/
theorem F4_isClassTwo : IsClassTwo F4 := by
  refine ⟨⟨{![1, 0, 0], ![0, 1, 0], ![1, 1, 0]}, by decide⟩, ?_⟩
  exact not_isHom_I_of_pattern (p := ![1, 0, 0]) (y₁ := ![0, 1, 0]) (y₂ := ![0, 0, 1])
    (y₃ := ![0, 1, 1]) (b₁ := {![1, 0, 0], ![0, 1, 0], ![1, 1, 0]})
    (b₂ := {![1, 0, 0], ![0, 0, 1], ![1, 0, 1]}) (b₃ := {![1, 0, 0], ![0, 1, 1], ![1, 1, 1]})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem S4a_not_isHom_I : ¬ ∃ ψ : Pt → Fin 3, IsHom (S4aI.image blk) configI ψ :=
  not_isHom_I_of_pattern (p := (1, 2)) (y₁ := (1, 1)) (y₂ := (0, 2)) (y₃ := (2, 0))
    (b₁ := blk 2) (b₂ := blk 1) (b₃ := blk 5) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem S4b_not_isHom_I : ¬ ∃ ψ : Pt → Fin 3, IsHom (S4bI.image blk) configI ψ :=
  not_isHom_I_of_pattern (p := (1, 1)) (y₁ := (1, 2)) (y₂ := (0, 1)) (y₃ := (2, 0))
    (b₁ := blk 2) (b₂ := blk 0) (b₃ := blk 7) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Table 1 -/

/-- Table 1, first row: `A₅ → C(ℤ₄ × ℤ₂)`. Rows of the matrix are indexed by the first
coordinate of the point. -/
def homZ42 (p : Pt) : ZMod 4 × ZMod 2 :=
  (![![(0, 0), (1, 0), (3, 0)], ![(2, 0), (0, 1), (2, 1)], ![(1, 1), (3, 1), (3, 1)]] :
    Fin 3 → Fin 3 → ZMod 4 × ZMod 2) p.1 p.2

/-- Table 1, second row: `A₅ → C(ℤ₁₀)`. -/
def homZ10 (p : Pt) : ZMod 10 :=
  (![![0, 2, 6], ![4, 1, 5], ![3, 7, 9]] : Fin 3 → Fin 3 → ZMod 10) p.1 p.2

/-- Table 1, third row: `A₅ → C(ℤ₁₁)`. -/
def homZ11 (p : Pt) : ZMod 11 :=
  (![![0, 3, 4], ![8, 1, 2], ![6, 7, 5]] : Fin 3 → Fin 3 → ZMod 11) p.1 p.2

theorem homZ42_isHom : IsHomToC (ZMod 4 × ZMod 2) A5 homZ42 := by decide +kernel
theorem homZ10_isHom : IsHomToC (ZMod 10) A5 homZ10 := by decide +kernel
theorem homZ11_isHom : IsHomToC (ZMod 11) A5 homZ11 := by decide +kernel

/-- The second and third homomorphisms of Table 1 are injective on the eight points; the first
identifies `(-1, 1)` and `(-1, -1)`. -/
theorem homZ10_injOn : ∀ a ∈ pointsOf A5, ∀ b ∈ pointsOf A5, homZ10 a = homZ10 b → a = b := by
  decide +kernel

theorem homZ11_injOn : ∀ a ∈ pointsOf A5, ∀ b ∈ pointsOf A5, homZ11 a = homZ11 b → a = b := by
  decide +kernel

theorem homZ42_identifies : homZ42 (2, 1) = homZ42 (2, 2) := by decide

/-! ## The finite checks -/

/-- Trichotomy: without a parallel pair, exactly one of "common point" and "triangle". -/
theorem trichotomy_check : ∀ I : Finset (Fin 8), ¬ parI I → Xor (comI I) (triI I) := by
  decide +kernel

/-- Normalisation: every `𝓢` whose omitted set has neither a parallel pair nor a common point is
carried by an element of `GL(2,3)` onto one of the three normal forms. -/
theorem normalise_check : ∀ I : Finset (Fin 8), ¬ parI Iᶜ → ¬ comI Iᶜ →
    ∃ k : Fin 48, I.image (glPerm k) = S5I ∨ I.image (glPerm k) = S4aI ∨
      I.image (glPerm k) = S4bI := by
  decide +kernel

/-! ## The theorem -/

/-- A relabelling by an injective map transports homomorphisms to `I` forward. -/
theorem exists_isHom_image_of_injective {S : Finset (Finset Pt)} {g : Pt → Pt}
    (hg : Function.Injective g) {ψ : Pt → Fin 3} (h : IsHom S configI ψ) :
    ∃ ψ' : Pt → Fin 3, IsHom (S.image (Finset.image g)) configI ψ' := by
  let e : Pt ≃ Pt := Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
  refine ⟨ψ ∘ e.symm, ?_⟩
  intro t ht
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.image_image]
  have hcomp : (ψ ∘ e.symm) ∘ g = ψ := by
    funext y
    simp only [Function.comp_apply]
    congr 1
    exact Equiv.ofBijective_symm_apply_apply g _ y
  rw [hcomp]
  exact h b hb

/-- The normal form of a subconfiguration whose omitted blocks have neither a parallel pair nor
a common point. -/
theorem exists_normalForm {S : Finset (Finset Pt)} (hS : S ⊆ C33)
    (hpar : ¬ HasParallelPair (C33 \ S)) (hcom : ¬ HasCommonPoint (C33 \ S)) :
    ∃ k : Fin 48, S.image (Finset.image (gmap (glMat k))) = S5I.image blk ∨
      S.image (Finset.image (gmap (glMat k))) = S4aI.image blk ∨
      S.image (Finset.image (gmap (glMat k))) = S4bI.image blk := by
  rw [sdiff_eq_image_compl hS, hasParallelPair_image] at hpar
  rw [sdiff_eq_image_compl hS, hasCommonPoint_image] at hcom
  obtain ⟨k, hk⟩ := normalise_check (idxOf S) hpar hcom
  refine ⟨k, ?_⟩
  rw [← image_idxOf hS, image_gmap]
  rcases hk with h | h | h <;> simp [h]

private theorem S4a_subset_S5 : S4aI ⊆ S5I := by decide

theorem not_isHom_I_of_normalForm {S : Finset (Finset Pt)} (hS : S ⊆ C33)
    (hpar : ¬ HasParallelPair (C33 \ S)) (hcom : ¬ HasCommonPoint (C33 \ S)) :
    ¬ ∃ ψ : Pt → Fin 3, IsHom S configI ψ := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨k, hk⟩ := exists_normalForm hS hpar hcom
  obtain ⟨ψ', hψ'⟩ := exists_isHom_image_of_injective (gmap_injective k) hψ
  rcases hk with h | h | h <;> rw [h] at hψ'
  · exact S4a_not_isHom_I ⟨ψ', hψ'.mono (Finset.image_subset_image S4a_subset_S5)⟩
  · exact S4a_not_isHom_I ⟨ψ', hψ'⟩
  · exact S4b_not_isHom_I ⟨ψ', hψ'⟩

/-- **Theorem 1.2 (i).** `𝓢` is of class 1 if and only if `𝓞` contains a parallel pair. -/
theorem subconfigs_i {S : Finset (Finset Pt)} (hS : S ⊆ C33) (hne : S.Nonempty) :
    IsClassOne S ↔ HasParallelPair (C33 \ S) := by
  constructor
  · rintro ⟨_, hψ⟩
    by_contra hpar
    by_cases hcom : HasCommonPoint (C33 \ S)
    · obtain ⟨x, hx0, hx⟩ := hcom
      exact not_isHom_I_of_common hS hx0 hx hψ
    · exact not_isHom_I_of_normalForm hS hpar hcom hψ
  · exact isClassOne_of_hasParallelPair hS hne

theorem isClassTwo_iff_not_isClassOne {S : Finset (Finset Pt)} (hne : S.Nonempty) :
    IsClassTwo S ↔ ¬ IsClassOne S := by
  simp [IsClassTwo, IsClassOne, hne]

theorem not_hasParallelPair_of_isClassTwo {S : Finset (Finset Pt)} (hS : S ⊆ C33)
    (h2 : IsClassTwo S) : ¬ HasParallelPair (C33 \ S) :=
  fun hp ↦ h2.2 (isClassOne_of_hasParallelPair hS h2.1 hp).2

/-- **Theorem 1.2 (ii).** If `𝓢` is of class 2, then exactly one of the following holds: all
blocks of `𝓞` pass through a common point, or `𝓞` contains a triangle. -/
theorem subconfigs_ii {S : Finset (Finset Pt)} (hS : S ⊆ C33) (h2 : IsClassTwo S) :
    Xor (HasCommonPoint (C33 \ S)) (HasTriangle (C33 \ S)) := by
  have hpar := not_hasParallelPair_of_isClassTwo hS h2
  rw [sdiff_eq_image_compl hS] at hpar ⊢
  rw [hasParallelPair_image] at hpar
  rw [hasCommonPoint_image, hasTriangle_image]
  exact trichotomy_check _ hpar

/-- **Theorem 1.2 (iii), first assertion.** -/
theorem subconfigs_iii_subset {S : Finset (Finset Pt)} {x : Pt}
    (hx : ∀ b ∈ C33 \ S, x ∈ b) : Mx x ⊆ S :=
  Mx_subset_of_common hx

/-- **Theorem 1.2 (iii).** If all blocks of `𝓞` pass through `x ≠ 0`, then `𝓢` admits no
homomorphism to `C(A)` whenever `A` has no element of order 3. -/
theorem subconfigs_iii {S : Finset (Finset Pt)} {x : Pt} (hx0 : x ≠ 0)
    (hx : ∀ b ∈ C33 \ S, x ∈ b) {A : Type*} [AddCommGroup A]
    (hA : ∀ a : A, addOrderOf a ≠ 3) : ¬ ∃ φ : Pt → A, IsHomToC A S φ :=
  fun ⟨φ, hφ⟩ ↦ not_isHomToC_of_common hx0 hx hA φ hφ

/-- **Theorem 1.2 (iii), "in particular".** -/
theorem subconfigs_iii_groups {S : Finset (Finset Pt)} {x : Pt} (hx0 : x ≠ 0)
    (hx : ∀ b ∈ C33 \ S, x ∈ b) :
    (¬ ∃ φ : Pt → ZMod 4 × ZMod 2, IsHomToC (ZMod 4 × ZMod 2) S φ) ∧
    (¬ ∃ φ : Pt → ZMod 10, IsHomToC (ZMod 10) S φ) ∧
    (¬ ∃ φ : Pt → ZMod 11, IsHomToC (ZMod 11) S φ) :=
  ⟨subconfigs_iii hx0 hx z42_no_order_three, subconfigs_iii hx0 hx z10_no_order_three,
    subconfigs_iii hx0 hx z11_no_order_three⟩

private theorem normal_cards :
    (S5I.image blk).card = 5 ∧ (S4aI.image blk).card = 4 ∧ (S4bI.image blk).card = 4 := by
  decide +kernel

private theorem normal_subset_A5 :
    S5I.image blk ⊆ A5 ∧ S4aI.image blk ⊆ A5 ∧ S4bI.image blk ⊆ A5 := by
  decide +kernel

/-- **Theorem 1.2 (iv).** If `𝓢` is of class 2 and `𝓞` contains a triangle, then `𝓢` is
isomorphic to `A₅` or to `F₄`, according as it has five or four blocks, and it admits
homomorphisms to each of `C(ℤ₄ × ℤ₂)`, `C(ℤ₁₀)` and `C(ℤ₁₁)`. -/
theorem subconfigs_iv {S : Finset (Finset Pt)} (hS : S ⊆ C33) (h2 : IsClassTwo S)
    (htri : HasTriangle (C33 \ S)) :
    ((S.card = 5 ∧ IsIso S A5) ∨ (S.card = 4 ∧ IsIso S F4)) ∧
    (∃ φ : Pt → ZMod 4 × ZMod 2, IsHomToC (ZMod 4 × ZMod 2) S φ) ∧
    (∃ φ : Pt → ZMod 10, IsHomToC (ZMod 10) S φ) ∧
    (∃ φ : Pt → ZMod 11, IsHomToC (ZMod 11) S φ) := by
  have hpar := not_hasParallelPair_of_isClassTwo hS h2
  have hcom : ¬ HasCommonPoint (C33 \ S) := by
    have := subconfigs_ii hS h2
    rcases this with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact absurd htri hn
    · exact hn
  obtain ⟨k, hk⟩ := exists_normalForm hS hpar hcom
  set g := gmap (glMat k)
  have hinj : Function.Injective g := gmap_injective k
  have hcard : S.card = (S.image (Finset.image g)).card :=
    (Finset.card_image_of_injective _ (Finset.image_injective hinj)).symm
  have hiso : IsIso S (S.image (Finset.image g)) :=
    isIso_of_injOn _ _ g (fun a _ b _ h ↦ hinj h) rfl
  have hA5 : ∀ b ∈ S, b.image g ∈ A5 := by
    intro b hb
    have hmem : b.image g ∈ S.image (Finset.image g) := Finset.mem_image_of_mem _ hb
    rcases hk with h | h | h <;> rw [h] at hmem
    · exact normal_subset_A5.1 hmem
    · exact normal_subset_A5.2.1 hmem
    · exact normal_subset_A5.2.2 hmem
  refine ⟨?_, ⟨homZ42 ∘ g, IsHomToC.comp hinj hA5 homZ42_isHom⟩,
    ⟨homZ10 ∘ g, IsHomToC.comp hinj hA5 homZ10_isHom⟩,
    ⟨homZ11 ∘ g, IsHomToC.comp hinj hA5 homZ11_isHom⟩⟩
  rcases hk with h | h | h <;> rw [h] at hcard hiso
  · exact Or.inl ⟨hcard.trans normal_cards.1, A5_eq ▸ hiso⟩
  · exact Or.inr ⟨hcard.trans normal_cards.2.1, hiso.trans S4a_isIso_F4⟩
  · exact Or.inr ⟨hcard.trans normal_cards.2.2, hiso.trans S4b_isIso_F4⟩

/-- Without a parallel pair in `𝓞`, a non-empty `𝓢` is of class 2. -/
theorem isClassTwo_of_not_hasParallelPair {S : Finset (Finset Pt)} (hS : S ⊆ C33)
    (hne : S.Nonempty) (hpar : ¬ HasParallelPair (C33 \ S)) : IsClassTwo S := by
  refine ⟨hne, ?_⟩
  by_cases hcom : HasCommonPoint (C33 \ S)
  · obtain ⟨x, hx0, hx⟩ := hcom
    exact not_isHom_I_of_common hS hx0 hx
  · exact not_isHom_I_of_normalForm hS hpar hcom

/-! ## The counts -/

theorem powerset_C33 :
    C33.powerset = (Finset.univ : Finset (Finset (Fin 8))).image (Finset.image blk) := by
  ext O
  simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hO
    exact ⟨idxOf O, image_idxOf hO⟩
  · rintro ⟨I, rfl⟩
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact blk_mem_C33 i

theorem properSubsets_C33 :
    C33.powerset.erase C33 =
      ((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).image (Finset.image blk) := by
  rw [powerset_C33, Finset.image_erase (Finset.image_injective blk_injective)]
  rfl

/-- Transport a count over proper subsets of `C33` to index sets. -/
theorem card_filter_properSubsets (P : Finset (Finset Pt) → Prop) [DecidablePred P]
    (Q : Finset (Fin 8) → Prop) [DecidablePred Q] (hPQ : ∀ I, P (I.image blk) ↔ Q I) :
    ((C33.powerset.erase C33).filter P).card =
      (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter Q).card := by
  rw [properSubsets_C33, Finset.filter_image,
    Finset.card_image_of_injective _ (Finset.image_injective blk_injective)]
  congr 1
  exact Finset.filter_congr fun I _ ↦ hPQ I

theorem card_image_blk (I : Finset (Fin 8)) : (I.image blk).card = I.card :=
  Finset.card_image_of_injective _ blk_injective

private theorem count_check :
    ((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).card = 255 ∧
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter parI).card = 174 ∧
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter
      fun I ↦ ¬ parI I ∧ comI I).card = 41 ∧
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter
      fun I ↦ ¬ parI I ∧ ¬ comI I).card = 40 := by
  decide +kernel

private theorem count_by_card_check :
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter
      fun I ↦ ¬ parI I ∧ comI I ∧ I.card = 0).card = 1 ∧
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter
      fun I ↦ ¬ parI I ∧ comI I ∧ I.card = 1).card = 8 ∧
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter
      fun I ↦ ¬ parI I ∧ comI I ∧ I.card = 2).card = 24 ∧
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter
      fun I ↦ ¬ parI I ∧ comI I ∧ I.card = 3).card = 8 ∧
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter
      fun I ↦ ¬ parI I ∧ ¬ comI I ∧ I.card = 3 ∧ triI I).card = 24 ∧
    (((Finset.univ : Finset (Finset (Fin 8))).erase Finset.univ).filter
      fun I ↦ ¬ parI I ∧ ¬ comI I ∧ I.card = 4 ∧ triI I).card = 16 := by
  decide +kernel

/-- **Theorem 1.2, the counts.** Of the 255 possible sets `𝓞`, 174 contain a parallel pair;
among the other 81, the blocks pass through a common point in 41 (the empty set, 8 single
blocks, 24 pairs and 8 triples); the remaining 40 are 24 triangles and 16 sets of four blocks,
each containing a triangle. -/
theorem subconfigs_counts :
    (C33.powerset.erase C33).card = 255 ∧
    ((C33.powerset.erase C33).filter HasParallelPair).card = 174 ∧
    ((C33.powerset.erase C33).filter fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O).card = 41 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 0).card = 1 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 1).card = 8 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 2).card = 24 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 3).card = 8 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O).card = 40 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O ∧ O.card = 3 ∧ HasTriangle O).card = 24 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O ∧ O.card = 4 ∧ HasTriangle O).card = 16 := by
  have hP := fun I ↦ hasParallelPair_image I
  have hC := fun I ↦ hasCommonPoint_image I
  have hT := fun I ↦ hasTriangle_image I
  have hc := card_image_blk
  obtain ⟨c1, c2, c3, c4⟩ := count_check
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := count_by_card_check
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [properSubsets_C33, Finset.card_image_of_injective _ (Finset.image_injective blk_injective)]
    exact c1
  · rw [card_filter_properSubsets _ parI hP]; exact c2
  · rw [card_filter_properSubsets _ (fun I ↦ ¬ parI I ∧ comI I) (fun I ↦ by rw [hP, hC])]
    exact c3
  · rw [card_filter_properSubsets _ (fun I ↦ ¬ parI I ∧ comI I ∧ I.card = 0)
      (fun I ↦ by rw [hP, hC, hc])]; exact d1
  · rw [card_filter_properSubsets _ (fun I ↦ ¬ parI I ∧ comI I ∧ I.card = 1)
      (fun I ↦ by rw [hP, hC, hc])]; exact d2
  · rw [card_filter_properSubsets _ (fun I ↦ ¬ parI I ∧ comI I ∧ I.card = 2)
      (fun I ↦ by rw [hP, hC, hc])]; exact d3
  · rw [card_filter_properSubsets _ (fun I ↦ ¬ parI I ∧ comI I ∧ I.card = 3)
      (fun I ↦ by rw [hP, hC, hc])]; exact d4
  · rw [card_filter_properSubsets _ (fun I ↦ ¬ parI I ∧ ¬ comI I) (fun I ↦ by rw [hP, hC])]
    exact c4
  · rw [card_filter_properSubsets _ (fun I ↦ ¬ parI I ∧ ¬ comI I ∧ I.card = 3 ∧ triI I)
      (fun I ↦ by rw [hP, hC, hc, hT])]; exact d5
  · rw [card_filter_properSubsets _ (fun I ↦ ¬ parI I ∧ ¬ comI I ∧ I.card = 4 ∧ triI I)
      (fun I ↦ by rw [hP, hC, hc, hT])]; exact d6

end GraphPuzzles.GroupColourings
