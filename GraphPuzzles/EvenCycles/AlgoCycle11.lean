module

public import GraphPuzzles.EvenCycles.AlgoCycle10

@[expose] public section

/-!
# Lemma 7.1, part 11: renaming the vertices

The core algorithm runs on frames with vertex set `{0, …, n-1}`. A frame `F` on any vertex
type, with a numbering `φ` injective on `F.vs`, has an isomorphic copy `F'` on `ℕ`
(`exists_push`): `F'.vs = φ '' F.vs` and `F'.mate (φ v, i) = (φ u, j)` when
`F.mate (v, i) = (u, j)` (`Iso F F' φ`). Cubic, simple and `3`-edge-connected frames have
cubic, simple and `3`-edge-connected copies, and the conclusion of Lemma 5.1 pulls back
(`Iso.concl51`).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Frame

variable {V : Type*} [DecidableEq V]

/-- `F'` is the copy of `F` along `φ`. -/
structure Iso (F : Frame V) (F' : Frame ℕ) (φ : V → ℕ) : Prop where
  inj : Set.InjOn φ F.vs
  vs : F'.vs = F.vs.image φ
  mate : ∀ v ∈ F.vs, ∀ i, F'.mate (φ v, i) = (φ (F.mate (v, i)).1, (F.mate (v, i)).2)

/-- **Every frame has a copy on `ℕ`** along a numbering injective on its vertices. -/
theorem exists_push (F : Frame V) (φ : V → ℕ) (hφ : Set.InjOn φ F.vs) :
    ∃ F' : Frame ℕ, F.Iso F' φ := by
  classical
  have key : ∀ v ∈ F.vs, ∀ h : ∃ u ∈ F.vs, φ u = φ v, h.choose = v := fun v hv h =>
    hφ h.choose_spec.1 hv h.choose_spec.2
  let m : Dart ℕ → Dart ℕ := fun d =>
    if h : ∃ u ∈ F.vs, φ u = d.1 then (φ (F.mate (h.choose, d.2)).1, (F.mate (h.choose, d.2)).2)
    else d
  have hm : ∀ v ∈ F.vs, ∀ i, m (φ v, i) = (φ (F.mate (v, i)).1, (F.mate (v, i)).2) := by
    intro v hv i
    have h : ∃ u ∈ F.vs, φ u = φ v := ⟨v, hv, rfl⟩
    simp only [m, dite_eq_left h, key v hv h]
  have hm' : ∀ k i, (¬ ∃ u ∈ F.vs, φ u = k) → m (k, i) = (k, i) := by
    intro k i h; simp only [m, dite_eq_right h]
  have hmem : ∀ k, k ∈ F.vs.image φ ↔ ∃ u ∈ F.vs, φ u = k := fun k => by simp
  refine ⟨{
    vs := F.vs.image φ
    mate := m
    mate_mate := ?_
    mate_vs := ?_
    loopless := ?_
    one_dangling := ?_
    mkd := fun _ => false
    mkd_mate := fun _ => rfl
    mkd_dangling := fun _ h => absurd h (by simp) }, hφ, rfl, hm⟩
  · rintro ⟨k, i⟩
    by_cases h : ∃ u ∈ F.vs, φ u = k
    · obtain ⟨v, hv, rfl⟩ := h
      rw [hm v hv, hm _ (F.mate_vs _ hv)]
      simp [F.mate_mate]
    · rw [hm' k i h, hm' k i h]
  · rintro ⟨k, i⟩ hk
    obtain ⟨v, hv, rfl⟩ := (hmem k).mp hk
    rw [hm v hv]
    exact (hmem _).mpr ⟨_, F.mate_vs _ hv, rfl⟩
  · rintro ⟨k, i⟩ hk hne
    obtain ⟨v, hv, rfl⟩ := (hmem k).mp hk
    rw [hm v hv] at hne ⊢
    have hne' : F.mate (v, i) ≠ (v, i) := fun h => hne (by rw [h])
    have := F.loopless (v, i) hv hne'
    exact fun h => this (hφ (F.mate_vs _ hv) hv h)
  · intro k hk i j hi hj
    obtain ⟨v, hv, rfl⟩ := (hmem k).mp hk
    rw [hm v hv] at hi hj
    have dang : ∀ t, (φ (F.mate (v, t)).1, (F.mate (v, t)).2) = (φ v, t) → F.mate (v, t) = (v, t) :=
      fun t h => Prod.ext (hφ (F.mate_vs _ hv) hv (Prod.mk.inj h).1) (Prod.mk.inj h).2
    exact F.one_dangling v hv i j (dang i hi) (dang j hj)

namespace Iso

variable {F : Frame V} {F' : Frame ℕ} {φ : V → ℕ} (h : F.Iso F' φ)
include h

theorem mem_image {A : Finset V} (hA : A ⊆ F.vs) {v : V} (hv : v ∈ F.vs) :
    φ v ∈ A.image φ ↔ v ∈ A := by
  constructor
  · intro hm
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
    rwa [← h.inj (hA hu) hv he]
  · exact Finset.mem_image_of_mem φ

theorem image_sdiff {A B : Finset V} (hA : A ⊆ F.vs) (hB : B ⊆ F.vs) :
    (A \ B).image φ = A.image φ \ B.image φ := by
  ext k
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨v, ⟨hvA, hvB⟩, rfl⟩
    exact ⟨⟨v, hvA, rfl⟩, fun ⟨u, huB, he⟩ => hvB (h.inj (hB huB) (hA hvA) he ▸ huB)⟩
  · rintro ⟨⟨v, hvA, rfl⟩, hn⟩
    exact ⟨v, ⟨hvA, fun hvB => hn ⟨v, hvB, rfl⟩⟩, rfl⟩

theorem image_inj {A B : Finset V} (hA : A ⊆ F.vs) (hB : B ⊆ F.vs) (he : A.image φ = B.image φ) :
    A = B := by
  ext v
  constructor
  · intro hv
    have : φ v ∈ B.image φ := he ▸ Finset.mem_image_of_mem φ hv
    exact (h.mem_image hB (hA hv)).mp this
  · intro hv
    have : φ v ∈ A.image φ := he.symm ▸ Finset.mem_image_of_mem φ hv
    exact (h.mem_image hA (hB hv)).mp this

theorem disjoint_image {A B : Finset V} (hA : A ⊆ F.vs) (hB : B ⊆ F.vs) (hd : Disjoint A B) :
    Disjoint (A.image φ) (B.image φ) := by
  rw [Finset.disjoint_left]
  rintro k hk hk'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.disjoint_left.mp hd hv ((h.mem_image hB (hA hv)).mp hk')

theorem dg_image {A : Finset V} (hA : A ⊆ F.vs) {v : V} (hv : v ∈ F.vs) :
    F'.dg (A.image φ) (φ v) = F.dg A v := by
  unfold dg
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h.mate v hv]
  exact h.mem_image hA (F.mate_vs _ hv)

theorem card_drt_image {A B : Finset V} (hA : A ⊆ F.vs) (hB : B ⊆ F.vs) :
    (F'.drt (A.image φ) (B.image φ)).card = (F.drt A B).card := by
  rw [card_drt, card_drt, Finset.sum_image fun x hx y hy he => h.inj (hA hx) (hA hy) he]
  exact Finset.sum_congr rfl fun v hv => h.dg_image hB (hA hv)

/-- Subsets of the copy of `A` are copies of subsets of `A`. -/
theorem sub_image {A : Finset V} {X' : Finset ℕ} (hX' : X' ⊆ A.image φ) :
    (A.filter fun v => φ v ∈ X').image φ = X' := by
  ext k
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨-, hv⟩, rfl⟩; exact hv
  · intro hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hX' hk)
    exact ⟨v, ⟨hv, hk⟩, rfl⟩

theorem rconn_of_image {A : Finset V} (hA : A ⊆ F.vs) (hc : F'.RConn (A.image φ)) :
    F.RConn A := by
  intro X hX hne hXA
  have hXv := hX.trans hA
  have h1 : X.image φ ⊆ A.image φ := Finset.image_subset_image hX
  have h2 : X.image φ ≠ A.image φ := fun he => hXA (h.image_inj hXv hA he)
  have := hc _ h1 (hne.image φ) h2
  rw [← h.image_sdiff hA hXv] at this
  have hc' := Finset.card_pos.mpr this
  rw [h.card_drt_image hXv (Finset.sdiff_subset.trans hA)] at hc'
  exact Finset.card_pos.mp hc'

theorem isSide_image {O X : Finset V} (hO : O ⊆ F.vs) (hX : F.IsSide O X) :
    F'.IsSide (O.image φ) (X.image φ) := by
  have hXv := hX.1.trans hO
  refine ⟨Finset.image_subset_image hX.1, hX.2.1.image φ, ?_⟩
  rw [← h.image_sdiff hO hXv, h.card_drt_image hXv (Finset.sdiff_subset.trans hO)]
  exact hX.2.2

theorem icyc_of_image {Z : Finset V} (hZ : Z ⊆ F.vs) (hc : F'.ICyc (Z.image φ)) : F.ICyc Z := by
  refine ⟨?_, h.rconn_of_image hZ hc.2.1, fun v hv => ?_⟩
  · obtain ⟨k, hk⟩ := hc.1
    obtain ⟨v, hv, -⟩ := Finset.mem_image.mp hk
    exact ⟨v, hv⟩
  · rw [← h.dg_image hZ (hZ hv)]
    exact hc.2.2 _ (Finset.mem_image_of_mem φ hv)

theorem cubic (hcub : F.Cubic) : F'.Cubic := by
  rintro ⟨k, i⟩ hk he
  rw [h.vs] at hk
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
  rw [h.mate v hv] at he
  apply hcub (v, i) hv
  exact Prod.ext (h.inj (F.mate_vs _ hv) hv (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem simple (hs : F.Simple) : F'.Simple := by
  intro k hk i j hij he
  rw [h.vs] at hk
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
  rw [h.mate v hv, h.mate v hv] at he
  exact hs v hv i j hij (h.inj (F.mate_vs _ hv) (F.mate_vs _ hv) he)

theorem threeEC (hcub : F.Cubic) (h3 : F.ThreeEC) : F'.ThreeEC := by
  have hcub' := h.cubic hcub
  intro X' hX' hne hXv
  rw [cut_eq_drt hcub' hX']
  rw [h.vs] at hX' hXv ⊢
  set X := F.vs.filter fun v => φ v ∈ X'
  have hX : X.image φ = X' := h.sub_image hX'
  have hXs : X ⊆ F.vs := Finset.filter_subset _ _
  rw [← hX, ← h.image_sdiff subset_rfl hXs, h.card_drt_image hXs Finset.sdiff_subset,
    ← cut_eq_drt hcub hXs]
  refine h3 X hXs ?_ ?_
  · obtain ⟨k, hk⟩ := hne
    rw [← hX] at hk
    obtain ⟨v, hv, -⟩ := Finset.mem_image.mp hk
    exact ⟨v, hv⟩
  · intro he; apply hXv; rw [← hX, he]

/-- **The conclusion of Lemma 5.1 pulls back** along the copy. -/
theorem concl51 {Z : Finset V} (hZ : Z ⊆ F.vs) (hc : F'.Concl51 (Z.image φ)) : F.Concl51 Z := by
  obtain ⟨-, hic, hne, hrc, hno⟩ := hc
  have hOv : F.vs \ Z ⊆ F.vs := Finset.sdiff_subset
  have hO : (F.vs \ Z).image φ = F'.vs \ Z.image φ := by
    rw [h.image_sdiff subset_rfl hZ, h.vs]
  refine ⟨hZ, h.icyc_of_image hZ hic, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hne
    rw [← hO] at hk
    obtain ⟨v, hv, -⟩ := Finset.mem_image.mp hk
    exact ⟨v, hv⟩
  · rw [← hO] at hrc; exact h.rconn_of_image hOv hrc
  · intro X₁ X₂ X₃ h1 h2 h3 d12 d13 d23
    have s1 := h1.1.trans hOv
    have s2 := h2.1.trans hOv
    have s3 := h3.1.trans hOv
    have k1 := h.isSide_image hOv h1
    have k2 := h.isSide_image hOv h2
    have k3 := h.isSide_image hOv h3
    rw [hO] at k1 k2 k3
    exact hno _ _ _ k1 k2 k3 (h.disjoint_image s1 s2 d12) (h.disjoint_image s1 s3 d13)
      (h.disjoint_image s2 s3 d23)

end Iso

end Frame

end GraphPuzzles.EvenCycles
