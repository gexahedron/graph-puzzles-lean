module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S8Statements

@[expose] public section

/-!
# Strips that arise by folding, and alternation along a partition

* `Fold S S' φ`: the strip `S'` arises from `S` by replacing the pieces `φ⁻¹(r)` by single labels.
* `Fold.pull`: the set of the labels of `S` that lie over a set of labels of `S'`.
* `alt_rowA`: a function on the labels that is constant on the parts of a partition and changes
  between consecutive parts is given by the parity of the position.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Quo

open Strip

variable {ι : Type} [DecidableEq ι]

theorem mem_s8Union {𝒲 : Finset (Finset ι)} {i : ι} : i ∈ s8Union 𝒲 ↔ ∃ L ∈ 𝒲, i ∈ L := by
  simp [s8Union]

/-! ## Convex sets are blocks -/

omit [DecidableEq ι] in
theorem interval_of_convex {f : ι → ℕ} {J M : Finset ι} (hne : J.Nonempty) (hJ : J ⊆ M)
    (h : ∀ a ∈ J, ∀ b ∈ J, ∀ x ∈ M, f a ≤ f x → f x ≤ f b → x ∈ J) :
    ∃ p, ∃ b ∈ J, ∀ i, i ∈ J ↔ i ∈ M ∧ p ≤ f i ∧ f i < f b + 1 := by
  obtain ⟨a, ha, hmin⟩ := J.exists_min_image f hne
  obtain ⟨b, hb, hmax⟩ := J.exists_max_image f hne
  refine ⟨f a, b, hb, fun i ↦ ⟨fun hi ↦ ⟨hJ hi, hmin i hi, Nat.lt_succ_of_le (hmax i hi)⟩, ?_⟩⟩
  rintro ⟨hi, h1, h2⟩
  exact h a ha b hb i hi h1 (Nat.le_of_lt_succ h2)

theorem isBlock_of_convex {S : Strip ι} {J : Finset ι} (hne : J.Nonempty) (hJ : J ⊆ S.labels)
    (hA : ∀ a ∈ J, ∀ b ∈ J, ∀ x ∈ S.labels, S.rkA a ≤ S.rkA x → S.rkA x ≤ S.rkA b → x ∈ J)
    (hB : ∀ a ∈ J, ∀ b ∈ J, ∀ x ∈ S.labels, S.rkB a ≤ S.rkB x → S.rkB x ≤ S.rkB b → x ∈ J) :
    S.IsBlock J := by
  obtain ⟨p, b, hb, h1⟩ := interval_of_convex hne hJ hA
  obtain ⟨q, d, hd, h2⟩ := interval_of_convex hne hJ hB
  refine ⟨p, q, isBlockAt_of_intervals (T := S) hne
    (Strip.rkA_lt (S.mem_labels.mp (hJ hb))) (Strip.rkB_lt (S.mem_labels.mp (hJ hd))) ?_ ?_⟩
  · intro i; rw [h1 i, S.mem_labels]
  · intro i; rw [h2 i, S.mem_labels]

/-! ## Folding -/

/-- `S'` arises from `S` by replacing every piece `φ⁻¹(r)` by its label `r`. -/
structure Fold (S S' : Strip ι) (φ : ι → ι) : Prop where
  maps : ∀ i ∈ S.α, φ i ∈ S'.α
  sub : ∀ r ∈ S'.α, r ∈ S.α
  fix : ∀ r ∈ S'.α, φ r = r
  ltA : ∀ i ∈ S.α, ∀ j ∈ S.α, S'.rkA (φ i) < S'.rkA (φ j) → S.rkA i < S.rkA j
  ltB : ∀ i ∈ S.α, ∀ j ∈ S.α, S'.rkB (φ i) < S'.rkB (φ j) → S.rkB i < S.rkB j

/-- The labels of `S` over the set `W`. -/
def pull (S : Strip ι) (φ : ι → ι) (W : Finset ι) : Finset ι := S.labels.filter fun i ↦ φ i ∈ W

theorem mem_pull {S : Strip ι} {φ : ι → ι} {W : Finset ι} {i : ι} :
    i ∈ pull S φ W ↔ i ∈ S.α ∧ φ i ∈ W := by
  simp [pull]

namespace Fold

variable {S S' : Strip ι} {φ : ι → ι}

theorem swap (h : Fold S S' φ) : Fold S.swap S'.swap φ where
  maps i hi := S'.mem_swap_α.mpr (h.maps i (S.mem_swap_α.mp hi))
  sub r hr := S.mem_swap_α.mpr (h.sub r (S'.mem_swap_α.mp hr))
  fix r hr := h.fix r (S'.mem_swap_α.mp hr)
  ltA i hi j hj := h.ltB i (S.mem_swap_α.mp hi) j (S.mem_swap_α.mp hj)
  ltB i hi j hj := h.ltA i (S.mem_swap_α.mp hi) j (S.mem_swap_α.mp hj)

theorem mem_pull_self (h : Fold S S' φ) {W : Finset ι} {r : ι} (hr : r ∈ S'.α) :
    r ∈ pull S φ W ↔ r ∈ W := by
  rw [mem_pull, h.fix r hr]
  exact ⟨fun k ↦ k.2, fun k ↦ ⟨h.sub r hr, k⟩⟩

theorem pull_inj (h : Fold S S' φ) {W W' : Finset ι} (hW : W ⊆ S'.labels) (hW' : W' ⊆ S'.labels)
    (he : pull S φ W = pull S φ W') : W = W' := by
  ext r
  constructor
  · intro hr
    have h1 := S'.mem_labels.mp (hW hr)
    rwa [← h.mem_pull_self h1, ← he, h.mem_pull_self h1]
  · intro hr
    have h1 := S'.mem_labels.mp (hW' hr)
    rwa [← h.mem_pull_self h1, he, h.mem_pull_self h1]

theorem monoA (h : Fold S S' φ) {i j : ι} (hi : i ∈ S.α) (hj : j ∈ S.α)
    (hij : S.rkA i ≤ S.rkA j) : S'.rkA (φ i) ≤ S'.rkA (φ j) := by
  by_contra hc
  have := h.ltA j hj i hi (not_le.mp hc)
  omega

theorem monoB (h : Fold S S' φ) {i j : ι} (hi : i ∈ S.α) (hj : j ∈ S.α)
    (hij : S.rkB i ≤ S.rkB j) : S'.rkB (φ i) ≤ S'.rkB (φ j) := by
  by_contra hc
  have := h.ltB j hj i hi (not_le.mp hc)
  omega

theorem precA (h : Fold S S' φ) {W W' : Finset ι} (hW : W ⊆ S'.labels) (hW' : W' ⊆ S'.labels) :
    (∀ a ∈ pull S φ W, ∀ b ∈ pull S φ W', S.rkA a < S.rkA b) ↔
      ∀ a ∈ W, ∀ b ∈ W', S'.rkA a < S'.rkA b := by
  constructor
  · intro k a ha b hb
    have ha' := S'.mem_labels.mp (hW ha)
    have hb' := S'.mem_labels.mp (hW' hb)
    have h1 := k a ((h.mem_pull_self ha').mpr ha) b ((h.mem_pull_self hb').mpr hb)
    have h2 := h.monoA (h.sub a ha') (h.sub b hb') h1.le
    rw [h.fix a ha', h.fix b hb'] at h2
    refine lt_of_le_of_ne h2 fun he ↦ ?_
    rw [(S'.rkA_inj ha' hb').mp he] at h1
    exact lt_irrefl _ h1
  · intro k a ha b hb
    rw [mem_pull] at ha hb
    exact h.ltA a ha.1 b hb.1 (k _ ha.2 _ hb.2)

theorem isBlock_pull (h : Fold S S' φ) {W : Finset ι} (hW : S'.IsBlock W) :
    S.IsBlock (pull S φ W) := by
  obtain ⟨p, q, hb⟩ := hW
  refine isBlock_of_convex ?_ (Finset.filter_subset _ _) ?_ ?_
  · obtain ⟨r, hr⟩ := hb.nonempty
    exact ⟨r, (h.mem_pull_self (hb.mem_α hr)).mpr hr⟩
  · intro a ha b hb' x hx h1 h2
    rw [mem_pull] at ha hb' ⊢
    have hx' := S.mem_labels.mp hx
    refine ⟨hx', hb.mem_iff_A.mpr ⟨h.maps x hx', ?_, ?_⟩⟩
    · exact (hb.le_rkA ha.2).trans (h.monoA ha.1 hx' h1)
    · exact (h.monoA hx' hb'.1 h2).trans_lt (hb.rkA_lt hb'.2)
  · intro a ha b hb' x hx h1 h2
    rw [mem_pull] at ha hb' ⊢
    have hx' := S.mem_labels.mp hx
    refine ⟨hx', hb.mem_iff_B.mpr ⟨h.maps x hx', ?_, ?_⟩⟩
    · exact (hb.le_rkB ha.2).trans (h.monoB ha.1 hx' h1)
    · exact (h.monoB hx' hb'.1 h2).trans_lt (hb.rkB_lt hb'.2)

/-- The preimages of the parts of a partition form a partition. -/
theorem isPartition (h : Fold S S' φ) {𝒬 : Finset (Finset ι)} (hQ : S'.IsPartition 𝒬) :
    S.IsPartition (𝒬.image (pull S φ)) where
  block L hL := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hL
    exact h.isBlock_pull (hQ.block P hP)
  disj L hL L' hL' hne := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hL'
    have hd := hQ.disj P hP P' hP' (fun he ↦ hne (by rw [he]))
    rw [Finset.disjoint_left] at hd ⊢
    intro a ha ha'
    exact hd (mem_pull.mp ha).2 (mem_pull.mp ha').2
  cover := by
    ext i
    rw [mem_s8Union, S.mem_labels]
    constructor
    · rintro ⟨L, hL, hi⟩
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hL
      exact (mem_pull.mp hi).1
    · intro hi
      have h1 : φ i ∈ s8Union 𝒬 := by rw [hQ.cover, S'.mem_labels]; exact h.maps i hi
      obtain ⟨P, hP, hiP⟩ := mem_s8Union.mp h1
      exact ⟨_, Finset.mem_image_of_mem _ hP, mem_pull.mpr ⟨hi, hiP⟩⟩

theorem injOn_pull (h : Fold S S' φ) {𝒬 : Finset (Finset ι)} (hQ : S'.IsPartition 𝒬) :
    Set.InjOn (pull S φ) (𝒬 : Set (Finset ι)) := fun P hP P' hP' he ↦
  h.pull_inj (hQ.block P hP).subset (hQ.block P' hP').subset he

/-- The position of a part is the place of the corresponding entry. -/
theorem posA_pull (h : Fold S S' φ) {𝒬 : Finset (Finset ι)} (hQ : S'.IsPartition 𝒬)
    {P : Finset ι} (hP : P ∈ 𝒬) : S.posA (𝒬.image (pull S φ)) (pull S φ P) = S'.posA 𝒬 P := by
  unfold Strip.posA
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    refine Finset.filter_congr fun P' hP' ↦ ?_
    exact h.precA (hQ.block P' hP').subset (hQ.block P hP).subset
  · exact (h.injOn_pull hQ).mono (by
      intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)

end Fold

/-! ## Partitions and the exchange of the rows -/

theorem isPartition_swap {S : Strip ι} {𝒬 : Finset (Finset ι)} (h : S.IsPartition 𝒬) :
    S.swap.IsPartition 𝒬 where
  block L hL := S.isBlock_swap_iff.mpr (h.block L hL)
  disj := h.disj
  cover := h.cover.trans S.labels_swap.symm

theorem Fold.posB_pull {S S' : Strip ι} {φ : ι → ι} (h : Fold S S' φ) {𝒬 : Finset (Finset ι)}
    (hQ : S'.IsPartition 𝒬) {P : Finset ι} (hP : P ∈ 𝒬) :
    S.posB (𝒬.image (pull S φ)) (pull S φ P) = S'.posB 𝒬 P := by
  have h1 := h.swap.posA_pull (isPartition_swap hQ) hP
  have h2 : pull S.swap φ = pull S φ := by
    funext W; ext i; rw [mem_pull, mem_pull, S.mem_swap_α]
  rw [h2] at h1
  exact h1

/-! ## Alternation -/

/-- If two labels at consecutive ranks lie in different parts, the positions of these parts are
consecutive. -/
theorem posA_step (hPos : S8PosStatement) {S : Strip ι} {𝒬 : Finset (Finset ι)}
    (hQ : S.IsPartition 𝒬) {P P' : Finset ι} (hP : P ∈ 𝒬) (hP' : P' ∈ 𝒬) (hne : P ≠ P')
    {i i' : ι} (hi : i ∈ P) (hi' : i' ∈ P') (hr : S.rkA i' = S.rkA i + 1) :
    S.posA 𝒬 P' = S.posA 𝒬 P + 1 := by
  obtain ⟨⟨himg, -⟩, hlt, -, -⟩ := hPos ι S 𝒬 hQ
  have h1 : S.posA 𝒬 P < S.posA 𝒬 P' := by
    rcases lt_trichotomy (S.posA 𝒬 P) (S.posA 𝒬 P') with h | h | h
    · exact h
    · exact absurd ((hlt P hP P' hP').2.2.1 h) hne
    · have := (hlt P' hP' P hP).1.mp h i' hi' i hi
      omega
  by_contra hc
  have h2 : S.posA 𝒬 P' ∈ Finset.range 𝒬.card := by
    rw [← himg]; exact Finset.mem_image_of_mem _ hP'
  have h3 : S.posA 𝒬 P + 1 ∈ 𝒬.image (S.posA 𝒬) := by
    rw [himg, Finset.mem_range]
    have := Finset.mem_range.mp h2
    omega
  obtain ⟨R, hR, hRp⟩ := Finset.mem_image.mp h3
  obtain ⟨x, hx⟩ := (hQ.block R hR).nonempty
  have h4 := (hlt P hP R hR).1.mp (by omega) i hi x hx
  have h5 := (hlt R hR P' hP').1.mp (by omega) x hx i' hi'
  omega

/-- A function that is constant on the parts and changes between consecutive parts. -/
theorem alt_rowA (hPos : S8PosStatement) {S : Strip ι} {𝒬 : Finset (Finset ι)}
    (hQ : S.IsPartition 𝒬) (s : ι → Bool) (c c' : Bool) (hlen : 1 ≤ S.len)
    (hconst : ∀ P ∈ 𝒬, ∀ i ∈ P, ∀ i' ∈ P, s i = s i')
    (hstep : ∀ j i i', S.α[j]? = some i → S.α[j + 1]? = some i' →
      (∃ P ∈ 𝒬, i ∈ P ∧ i' ∈ P) ∨ s i ≠ s i')
    (hhead : ∀ i, S.α.head? = some i → s i = c) (hlast : ∀ i, S.α.getLast? = some i → s i = c') :
    (∀ P ∈ 𝒬, ∀ i ∈ P, (s i = true ↔ Odd (c.toNat + S.posA 𝒬 P))) ∧ (Odd 𝒬.card ↔ c = c') := by
  obtain ⟨⟨himg, -⟩, hlt, -, -⟩ := hPos ι S 𝒬 hQ
  have hmem : ∀ P ∈ 𝒬, ∀ i ∈ P, i ∈ S.α := fun P hP i hi ↦
    S.mem_labels.mp ((hQ.block P hP).subset hi)
  have hcov : ∀ i ∈ S.α, ∃ P ∈ 𝒬, i ∈ P := fun i hi ↦
    mem_s8Union.mp (by rw [hQ.cover, S.mem_labels]; exact hi)
  have key : ∀ k, ∀ P ∈ 𝒬, ∀ i ∈ P, S.rkA i = k →
      (s i = true ↔ Odd (c.toNat + S.posA 𝒬 P)) := by
    intro k
    induction k with
    | zero =>
      intro P hP i hi hk
      have h0 : S.posA 𝒬 P = 0 := by
        unfold Strip.posA
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro R hR h
        obtain ⟨x, hx⟩ := (hQ.block R hR).nonempty
        have := h x hx i hi
        omega
      rw [h0, hhead i (S.head?_α_iff.mpr ⟨hmem P hP i hi, hk⟩)]
      cases c <;> simp
    | succ k ih =>
      intro P' hP' i' hi' hk
      have hi'α := hmem P' hP' i' hi'
      have hkl := S.rkA_lt hi'α
      obtain ⟨i, hiα, hik⟩ := S.exists_rkA_eq (j := k) (by omega)
      obtain ⟨P, hP, hi⟩ := hcov i hiα
      have h1 := ih P hP i hi hik
      by_cases hPP : P = P'
      · subst hPP
        rw [hconst P hP i' hi' i hi]
        exact h1
      · have h2 := posA_step hPos hQ hP hP' hPP hi hi' (by omega)
        have h3 : s i ≠ s i' := by
          rcases hstep k i i' (S.getElem?_α_iff.mpr ⟨hiα, hik⟩)
            (S.getElem?_α_iff.mpr ⟨hi'α, hk⟩) with ⟨R, hR, ha, hb⟩ | h
          · exfalso
            by_cases hRP : R = P
            · subst hRP
              exact Finset.disjoint_left.mp (hQ.disj R hR P' hP' hPP) hb hi'
            · exact Finset.disjoint_left.mp (hQ.disj R hR P hP hRP) ha hi
          · exact h
        have h4 : s i' = true ↔ ¬ s i = true := by
          revert h3; cases s i <;> cases s i' <;> simp
        rw [h4, h1, h2, ← add_assoc, Nat.odd_add_one]
  refine ⟨fun P hP i hi ↦ key _ P hP i hi rfl, ?_⟩
  obtain ⟨i, hiα, hik⟩ := S.exists_rkA_eq (j := S.len - 1) (by omega)
  obtain ⟨P, hP, hi⟩ := hcov i hiα
  have h1 := key _ P hP i hi hik
  rw [hlast i (S.getLast?_α_iff.mpr ⟨hiα, hik⟩)] at h1
  have hpc : 0 < 𝒬.card := Finset.card_pos.mpr ⟨P, hP⟩
  have h2 : S.posA 𝒬 P = 𝒬.card - 1 := by
    have hle : S.posA 𝒬 P < 𝒬.card := by
      rw [← Finset.mem_range, ← himg]; exact Finset.mem_image_of_mem _ hP
    by_contra hc
    have h3 : 𝒬.card - 1 ∈ 𝒬.image (S.posA 𝒬) := by
      rw [himg, Finset.mem_range]; omega
    obtain ⟨R, hR, hRp⟩ := Finset.mem_image.mp h3
    obtain ⟨x, hx⟩ := (hQ.block R hR).nonempty
    have h4 := (hlt P hP R hR).1.mp (by omega) i hi x hx
    have := S.rkA_lt (hmem R hR x hx)
    omega
  have h3 : 𝒬.card = S.posA 𝒬 P + 1 := by omega
  rw [h3, Nat.odd_add_one]
  rw [Nat.odd_add] at h1
  rw [← Nat.not_odd_iff_even] at h1
  revert h1
  cases c <;> cases c' <;> simp

end S8Quo
end SignedPermutationSnarks
end GraphPuzzles
