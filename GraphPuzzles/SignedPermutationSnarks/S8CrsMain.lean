module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 8: positions in a coarser partition, and constant blocks

* `s8CoarsePosStatement`: a part `L` of a coarser partition that consists of `ℓ` entries
  accounts for `ℓ` positions.
* `s8ConstCStatement`: a constant block of odd size has property (C1) or (C2).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Crs

variable {ι : Type} [DecidableEq ι]

/-! ## Constant blocks -/

/-- The bits `multBits lam` have multiplier `lam`. -/
theorem hasMult_multBits (S : Strip ι) (lam : ℤˣ) : S.HasMult (S.multBits lam) lam := by
  intro i _
  simp only [Strip.multBits, decide_eq_true_eq]

/-- A constant block of even size has `t(J) = 0`. -/
theorem not_tOdd_of_const (hB : BlockSumStatement) (S : Strip ι) (lam : ℤˣ) (J : Finset ι)
    (hJ : S.IsBlock J) (hc : S.ConstOn J) (he : Even J.card) :
    ¬ Strip.tOdd (S.multBits lam) J := by
  obtain ⟨p, q, hpq⟩ := hJ
  obtain ⟨τ, hτ⟩ := hc
  rw [hB ι S _ lam J p q (hasMult_multBits S lam) hpq, Nat.not_odd_iff_even]
  refine (he.mul_right _).add ?_
  by_cases h : τ = lam
  · have : (J.filter fun i ↦ S.ρ i ≠ lam) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i hi ↦ by simp [hτ i hi, h]
    simp [this]
  · have : (J.filter fun i ↦ S.ρ i ≠ lam) = J :=
      Finset.filter_eq_self.mpr fun i hi ↦ by rw [hτ i hi]; exact h
    rwa [this]

/-- The remark after Lemma 5.2. -/
theorem s8ConstCStatement (hB : BlockSumStatement) : S8ConstCStatement := by
  intro ι _ S lam J hJ hc
  refine ⟨fun ho ↦ Or.inr ⟨ho, fun J' hs hJ' he ↦ ?_⟩, not_tOdd_of_const hB S lam J hJ hc⟩
  obtain ⟨τ, hτ⟩ := hc
  exact not_tOdd_of_const hB S lam J' hJ' ⟨τ, fun i hi ↦ hτ i (hs hi)⟩ he

/-! ## Coarser partitions -/

theorem nonempty_of_mem {S : Strip ι} {𝓔 : Finset (Finset ι)} (h : S.IsPartition 𝓔)
    {e : Finset ι} (he : e ∈ 𝓔) : e.Nonempty := by
  obtain ⟨_, _, hb⟩ := h.block e he
  exact hb.1

/-- Two parts with a common label are equal. -/
theorem eq_of_common {S : Strip ι} {𝓔 : Finset (Finset ι)} (h : S.IsPartition 𝓔)
    {e e' : Finset ι} (he : e ∈ 𝓔) (he' : e' ∈ 𝓔) {a : ι} (ha : a ∈ e) (ha' : a ∈ e') :
    e = e' := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.disj e he e' he' hne) ha ha'

/-- A part that belongs to both partitions consists of one entry. -/
theorem mult_eq_one {S : Strip ι} {𝓔 : Finset (Finset ι)} (h : S.IsPartition 𝓔)
    {L : Finset ι} (hL : L ∈ 𝓔) : s8Mult 𝓔 L = 1 := by
  refine Finset.card_eq_one.mpr ⟨L, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hs⟩
    obtain ⟨a, ha⟩ := nonempty_of_mem h he
    exact eq_of_common h he hL ha (hs ha)
  · rintro rfl
    exact ⟨hL, subset_rfl⟩

theorem two_le_mult {𝓔 : Finset (Finset ι)} {L : Finset ι} (hL : S8Compound 𝓔 L) :
    2 ≤ s8Mult 𝓔 L := by
  obtain ⟨𝒲, hs, h2, rfl⟩ := hL
  exact h2.trans (Finset.card_le_card fun e he ↦
    Finset.mem_filter.mpr ⟨hs he, Finset.subset_biUnion_of_mem id he⟩)

/-- Every entry lies in a part of the coarser partition. -/
theorem exists_part {S : Strip ι} {𝓔 𝓛 : Finset (Finset ι)} (h : S.IsPartition 𝓔)
    (h' : S.IsPartition 𝓛) (hc : ∀ L ∈ 𝓛, L ∈ 𝓔 ∨ S8Compound 𝓔 L) {e : Finset ι}
    (he : e ∈ 𝓔) : ∃ L ∈ 𝓛, e ⊆ L := by
  obtain ⟨a, ha⟩ := nonempty_of_mem h he
  have hm : a ∈ s8Union 𝓛 := by
    rw [h'.cover, ← h.cover]
    exact Finset.mem_biUnion.mpr ⟨e, he, ha⟩
  obtain ⟨L, hL, haL⟩ := Finset.mem_biUnion.mp hm
  refine ⟨L, hL, ?_⟩
  rcases hc L hL with h1 | ⟨𝒲, hs, _, rfl⟩
  · rw [eq_of_common h he h1 ha haL]
  · obtain ⟨e', he', ha'⟩ := Finset.mem_biUnion.mp haL
    rw [eq_of_common h he (hs he') ha ha']
    exact Finset.subset_biUnion_of_mem id he'

/-- The count behind the position formula, for either row: `f` is the position in the fine
partition and `g` the position in the coarse one. -/
theorem card_before (𝓔 𝓛 : Finset (Finset ι)) (f g : Finset ι → ℕ)
    (hcov : ∀ e ∈ 𝓔, ∃ L ∈ 𝓛, e ⊆ L)
    (huniq : ∀ e ∈ 𝓔, ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, e ⊆ L → e ⊆ L' → L = L')
    (hlt : ∀ e ∈ 𝓔, ∀ e' ∈ 𝓔, ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, e ⊆ L → e' ⊆ L' → g L < g L' → f e < f e')
    (hinj : ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, g L = g L' → L = L')
    {L e : Finset ι} (hL : L ∈ 𝓛) (he : e ∈ 𝓔) (heL : e ⊆ L) :
    (𝓔.filter fun e' ↦ f e' < f e).card =
      ∑ L' ∈ 𝓛.filter (fun L' ↦ g L' < g L), s8Mult 𝓔 L' +
        (𝓔.filter fun e' ↦ e' ⊆ L ∧ f e' < f e).card := by
  have hsum : ∑ L' ∈ 𝓛.filter (fun L' ↦ g L' < g L), s8Mult 𝓔 L' =
      ((𝓛.filter fun L' ↦ g L' < g L).biUnion fun L' ↦ 𝓔.filter fun e' ↦ e' ⊆ L').card := by
    refine (Finset.card_biUnion fun L₁ h₁ L₂ h₂ hne ↦ Finset.disjoint_left.mpr fun x hx hx' ↦
      hne ?_).symm
    exact huniq x (Finset.mem_filter.mp hx).1 L₁ (Finset.mem_filter.mp h₁).1 L₂
      (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
  rw [hsum, ← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hxe⟩
      obtain ⟨L', hL', hxL'⟩ := hcov x hx
      rcases lt_trichotomy (g L') (g L) with h | h | h
      · exact Or.inl ⟨L', ⟨hL', h⟩, hx, hxL'⟩
      · obtain rfl := hinj L' hL' L hL h
        exact Or.inr ⟨hx, hxL', hxe⟩
      · exact absurd (hlt e he x hx L hL L' hL' heL hxL' h) (by omega)
    · rintro (⟨L', ⟨hL', h⟩, hx, hxL'⟩ | ⟨hx, _, hxe⟩)
      · exact ⟨hx, hlt x hx e he L' hL' L hL hxL' heL h⟩
      · exact ⟨hx, hxe⟩
  · refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨L', hL', hxL'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hL', hg⟩ := Finset.mem_filter.mp hL'
    obtain ⟨hx, hxL⟩ := Finset.mem_filter.mp hxL'
    have := huniq x hx L' hL' L hL hxL (Finset.mem_filter.mp hx').2.1
    subst this
    exact lt_irrefl _ hg

/-- Positions in a partition and in a coarser partition. -/
theorem s8CoarsePosStatement (hP : S8PosStatement) : S8CoarsePosStatement := by
  intro ι _ S 𝓔 𝓛 h h' hc
  have hcov : ∀ e ∈ 𝓔, ∃ L ∈ 𝓛, e ⊆ L := fun e he ↦ exists_part h h' hc he
  have huniq : ∀ e ∈ 𝓔, ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, e ⊆ L → e ⊆ L' → L = L' := by
    intro e he L hL L' hL' hs hs'
    obtain ⟨a, ha⟩ := nonempty_of_mem h he
    exact eq_of_common h' hL hL' (hs ha) (hs' ha)
  obtain ⟨_, hE, _⟩ := hP ι S 𝓔 h
  obtain ⟨_, hL', _⟩ := hP ι S 𝓛 h'
  refine ⟨fun L _ ↦ ⟨mult_eq_one h, fun hC ↦ ⟨two_le_mult hC, fun hm ↦ ?_⟩⟩, hcov,
    fun L hL e he heL ↦ ⟨?_, ?_⟩, ?_⟩
  · have h1 := mult_eq_one h hm
    have h2 := two_le_mult hC
    omega
  · rw [← card_before 𝓔 𝓛 (S.posA 𝓔) (S.posA 𝓛) hcov huniq ?_
      (fun L hL M hM ↦ (hL' L hL M hM).2.2.1) hL he heL]
    · exact congrArg Finset.card (Finset.filter_congr fun x hx ↦ (hE x hx e he).1.symm)
    · intro x hx y hy M hM N hN hxM hyN hlt
      exact (hE x hx y hy).1.mpr fun a ha b hb ↦
        (hL' M hM N hN).1.mp hlt a (hxM ha) b (hyN hb)
  · rw [← card_before 𝓔 𝓛 (S.posB 𝓔) (S.posB 𝓛) hcov huniq ?_
      (fun L hL M hM ↦ (hL' L hL M hM).2.2.2) hL he heL]
    · exact congrArg Finset.card (Finset.filter_congr fun x hx ↦ (hE x hx e he).2.1.symm)
    · intro x hx y hy M hM N hN hxM hyN hlt
      exact (hE x hx y hy).2.1.mpr fun a ha b hb ↦
        (hL' M hM N hN).2.1.mp hlt a (hxM ha) b (hyN hb)
  · have hU : 𝓔 = 𝓛.biUnion fun L ↦ 𝓔.filter fun e ↦ e ⊆ L := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun he ↦ (hcov e he).imp fun L hL ↦ ⟨hL.1, he, hL.2⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
    refine (congrArg Finset.card hU).trans (Finset.card_biUnion fun L₁ h₁ L₂ h₂ hne ↦
      Finset.disjoint_left.mpr fun x hx hx' ↦ hne ?_)
    exact huniq x (Finset.mem_filter.mp hx).1 L₁ h₁ L₂ h₂ (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hx').2

end S8Crs
end SignedPermutationSnarks
end GraphPuzzles
