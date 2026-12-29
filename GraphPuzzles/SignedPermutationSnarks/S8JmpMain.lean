module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S8Statements

@[expose] public section

/-!
# Lemma 8.9 (`lem:blk:jumps`)

The quadruples `(1, 2; λ, 2λ)` and `(1, 2; 2λ, λ)` extend over a strip with `Strip.IsRotated`
data. The obstruction of the compressed strip is used in the form `Strip.IsCoarse`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Jmp

variable {ι : Type} [DecidableEq ι]

/-- A sum of numbers that are odd except at `W`, modulo two. -/
theorem odd_sum_iff {κ : Type} [DecidableEq κ] (m : κ → ℕ) (W : κ) (hW : Even (m W))
    (s : Finset κ) (h : ∀ L ∈ s, L ≠ W → Odd (m L)) :
    (Odd (∑ L ∈ s, m L) ↔ Odd (s.card + if W ∈ s then 1 else 0)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun L hL ↦ h L (Finset.mem_insert_of_mem hL)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    by_cases haW : a = W
    · subst haW
      simp only [ha, ↓reduceIte, Finset.mem_insert_self] at ih' ⊢
      grind
    · have hm := h a (Finset.mem_insert_self _ _) haW
      have hiff : (W ∈ insert a s) ↔ W ∈ s := by
        simp [Finset.mem_insert, Ne.symm haW]
      simp only [hiff]
      grind

/-- A sum of odd numbers, modulo two. -/
theorem odd_sum_all {κ : Type} [DecidableEq κ] (m : κ → ℕ) (s : Finset κ)
    (h : ∀ L ∈ s, Odd (m L)) : (Odd (∑ L ∈ s, m L) ↔ Odd s.card) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun L hL ↦ h L (Finset.mem_insert_of_mem hL)
    have hm := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    grind

/-- The number of members of a finite set at a place greater than that of `R`, when the places
are `0, …, N - 1`. -/
theorem card_after {κ : Type} [DecidableEq κ] (s : Finset κ) (f : κ → ℕ) (R : κ) (hR : R ∈ s)
    (him : s.image f = Finset.range s.card) :
    (s.filter fun e ↦ f R < f e).card + f R + 1 = s.card := by
  have hinj : Set.InjOn f s := Finset.card_image_iff.mp (by rw [him, Finset.card_range])
  have h1 : (s.filter fun e ↦ f R < f e).image f = Finset.Ico (f R + 1) s.card := by
    ext k
    have hk : k ∈ s.image f ↔ k < s.card := by rw [him, Finset.mem_range]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    constructor
    · rintro ⟨e, ⟨he, hlt⟩, rfl⟩
      exact ⟨hlt, hk.mp ⟨e, he, rfl⟩⟩
    · rintro ⟨h2, h3⟩
      obtain ⟨e, he, rfl⟩ := hk.mpr h3
      exact ⟨e, ⟨he, h2⟩, rfl⟩
  have h2 : ((s.filter fun e ↦ f R < f e).image f).card = (s.filter fun e ↦ f R < f e).card :=
    Finset.card_image_of_injOn (hinj.mono (by intro x hx; simp at hx; exact hx.1))
  have h3 : f R < s.card := by
    have : f R ∈ s.image f := Finset.mem_image_of_mem f hR
    rwa [him, Finset.mem_range] at this
  rw [h1, Nat.card_Ico] at h2
  omega

/-- The parts at a smaller place are as many as the place says. -/
theorem card_before {κ : Type} [DecidableEq κ] (s : Finset κ) (f : κ → ℕ) (L : κ) (hL : L ∈ s)
    (him : s.image f = Finset.range s.card) :
    (s.filter fun e ↦ f e < f L).card = f L := by
  have hinj : Set.InjOn f s := Finset.card_image_iff.mp (by rw [him, Finset.card_range])
  have h := card_after s f L hL him
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (fun e ↦ f e < f L)
  have h2 : (s.filter fun e ↦ ¬ f e < f L) = insert L (s.filter fun e ↦ f L < f e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨he, hn⟩
      rcases Nat.lt_or_ge (f L) (f e) with h3 | h3
      · exact Or.inr ⟨he, h3⟩
      · exact Or.inl (hinj he hL (by omega))
    · rintro (rfl | ⟨he, hn⟩)
      · exact ⟨hL, by omega⟩
      · exact ⟨he, by omega⟩
  rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
  omega

/-- The sum of the bits over all labels is even. -/
theorem not_tOdd_labels (hPos : S8PosStatement) (hSum : S8SumStatement) {S : Strip ι} {lam : ℤˣ}
    {𝓔 : Finset (Finset ι)} {R : Finset ι} (h : S.IsRotated lam 𝓔 R) :
    ¬ Strip.tOdd (S.multBits lam) S.labels := by
  obtain ⟨⟨hA, hB⟩, -⟩ := hPos ι S 𝓔 h.part
  have hs := hSum ι S 𝓔 𝓔 (S.multBits lam) (fun e ↦ decide (S.posA 𝓔 R < S.posA 𝓔 e)) 0 0
    h.part (Finset.Subset.refl _)
    (fun e he ↦ by
      rw [h.bits e he]
      by_cases hlt : S.posA 𝓔 R < S.posA 𝓔 e <;> simp [hlt])
    (by rw [hA, Nat.zero_add, Finset.range_eq_Ico]) (by rw [hB, Nat.zero_add, Finset.range_eq_Ico])
  rw [h.part.cover] at hs
  rw [hs]
  have hc := card_after 𝓔 (S.posA 𝓔) R h.mem hA
  have h1 := h.oddN
  have h2 := h.posR
  simp only [decide_eq_true_eq]
  grind

/-- The length of `S` is even and at least two. -/
theorem even_len {S : Strip ι} {lam : ℤˣ} {𝓔 : Finset (Finset ι)} {R : Finset ι}
    (h : S.IsRotated lam 𝓔 R) : Even S.len ∧ 2 ≤ S.len := by
  constructor
  · have h1 := Finset.card_filter_add_card_filter_not (s := S.labels) (fun i ↦ S.ρ i = 1)
    have h2 : (S.labels.filter fun i ↦ ¬ S.ρ i = 1) = S.ratioClass (-1) := by
      ext i
      simp only [Strip.ratioClass, Finset.mem_filter]
      rcases Int.units_eq_one_or (S.ρ i) with h3 | h3 <;> simp [h3]
    have h3 : S.labels.card = S.len := List.toFinset_card_of_nodup S.nodup
    have h4 := h.even1
    have h5 := h.even2
    rw [h2, h3] at h1
    rw [← h1]
    exact h4.add h5
  · obtain ⟨p, q, hne, hp, -⟩ := h.part.block R h.mem
    have h1 := h.evenR
    have h2 := hne.card_pos
    grind

/-- The parity part of the proof, for one part `L ≠ W`: the block `W` precedes `L` in the second
row if and only if `v_1 ∈ Q` (`eq:blk:gbeta`). -/
theorem gbeta (hPos : S8PosStatement) (hJoin : S8JoinStatement) (hSum : S8SumStatement)
    (hCrs : S8CoarsePosStatement) {S : Strip ι} {lam : ℤˣ} {𝓔 𝓛 : Finset (Finset ι)}
    {R W : Finset ι} {c' e e' : Bool} (h : S.IsRotated lam 𝓔 R)
    (hL : S.IsCoarse (S.multBits lam) false c' e e' 𝓔 𝓛) (hW : W ∈ 𝓛) (hRW : R ⊆ W)
    (hWe : Even (s8Mult 𝓔 W)) (hodd : ∀ L ∈ 𝓛, L ≠ W → Odd (s8Mult 𝓔 L)) :
    ∀ L ∈ 𝓛, L ≠ W → (S.posB 𝓛 W < S.posB 𝓛 L ↔ e = true) := by
  intro L hLm hLW
  obtain ⟨⟨hA, hB⟩, hlt, -⟩ := hPos ι S 𝓛 hL.part
  obtain ⟨-, hltE, -⟩ := hPos ι S 𝓔 h.part
  obtain ⟨-, -, hcp, -⟩ := hCrs ι S 𝓔 𝓛 h.part hL.part hL.parts
  -- `δ = g_α` on the entries of `L`
  have hδ : ∀ x ∈ 𝓔, x ⊆ L → (S.posA 𝓔 R < S.posA 𝓔 x ↔ S.posA 𝓛 W < S.posA 𝓛 L) := by
    intro x hx hxL
    constructor
    · intro h1
      by_contra h2
      have h3 : S.posA 𝓛 L < S.posA 𝓛 W := by
        rcases Nat.lt_trichotomy (S.posA 𝓛 L) (S.posA 𝓛 W) with h4 | h4 | h4
        · exact h4
        · exact absurd ((hlt L hLm W hW).2.2.1 h4) hLW
        · exact absurd h4 h2
      have h4 := (hlt L hLm W hW).1.mp h3
      have h5 := (hltE x hx R h.mem).1.mpr fun a ha b hb ↦ h4 a (hxL ha) b (hRW hb)
      omega
    · intro h1
      have h4 := (hlt W hW L hLm).1.mp h1
      exact (hltE R h.mem x hx).1.mpr fun a ha b hb ↦ h4 a (hRW ha) b (hxL hb)
  -- sums of the numbers of entries of the preceding parts
  have hsA := odd_sum_iff (s8Mult 𝓔) W hWe
    (𝓛.filter fun L' ↦ S.posA 𝓛 L' < S.posA 𝓛 L)
    (fun L' hL' ↦ hodd L' (Finset.mem_filter.mp hL').1)
  have hsB := odd_sum_iff (s8Mult 𝓔) W hWe
    (𝓛.filter fun L' ↦ S.posB 𝓛 L' < S.posB 𝓛 L)
    (fun L' hL' ↦ hodd L' (Finset.mem_filter.mp hL').1)
  rw [card_before 𝓛 (S.posA 𝓛) L hLm hA] at hsA
  rw [card_before 𝓛 (S.posB 𝓛) L hLm hB] at hsB
  simp only [Finset.mem_filter, hW, true_and] at hsA hsB
  have hmL := hodd L hLm hLW
  rcases hL.parts L hLm with hLE | hcomp
  · -- a single entry
    obtain ⟨hpA, hpB⟩ := hcp L hLm L hLE (Finset.Subset.refl _)
    have hzA : (𝓔.filter fun e' ↦ e' ⊆ L ∧ S.posA 𝓔 e' < S.posA 𝓔 L) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro x hx ⟨hxL, h1⟩
      have h2 := (hltE x hx L hLE).1.mp h1
      obtain ⟨-, -, ⟨a, ha⟩, -⟩ := h.part.block x hx
      exact absurd (h2 a ha a (hxL ha)) (Nat.lt_irrefl _)
    have hzB : (𝓔.filter fun e' ↦ e' ⊆ L ∧ S.posB 𝓔 e' < S.posB 𝓔 L) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro x hx ⟨hxL, h1⟩
      have h2 := (hltE x hx L hLE).2.1.mp h1
      obtain ⟨-, -, ⟨a, ha⟩, -⟩ := h.part.block x hx
      exact absurd (h2 a ha a (hxL ha)) (Nat.lt_irrefl _)
    rw [hzA, Finset.card_empty, Nat.add_zero] at hpA
    rw [hzB, Finset.card_empty, Nat.add_zero] at hpB
    rw [← hpA] at hsA
    rw [← hpB] at hsB
    have hb := (h.bits L hLE).symm.trans (hL.single L hLm hLE)
    simp only [hδ L hLE (Finset.Subset.refl _)] at hb
    by_cases h1 : S.posA 𝓛 W < S.posA 𝓛 L <;> by_cases h2 : S.posB 𝓛 W < S.posB 𝓛 L <;>
      cases e <;> simp only [h1, h2, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] at hsA hsB hb ⊢ <;>
      grind
  · -- a union of entries
    obtain ⟨hto, heA, heB⟩ := hL.compound L hLm hcomp
    obtain ⟨𝒲, h𝒲, h2, rfl⟩ := hcomp
    obtain ⟨hmem, -, -, hico⟩ := hJoin ι S 𝓔 𝒲 (S.multBits lam) h.part h𝒲
    obtain ⟨j₀, k₀, hj, hk⟩ := hico (hL.part.block _ hLm)
    have hmc : s8Mult 𝓔 (s8Union 𝒲) = 𝒲.card := by
      unfold s8Mult
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ (hmem x hx.1).mp hx.2, fun hx ↦ ⟨h𝒲 hx, (hmem x (h𝒲 hx)).mpr hx⟩⟩
    rw [hmc] at hmL
    have hs := (hSum ι S 𝓔 𝒲 (S.multBits lam) (fun x ↦ decide (S.posA 𝓔 R < S.posA 𝓔 x)) j₀ k₀
      h.part h𝒲 (fun x hx ↦ by
        rw [h.bits x hx]
        by_cases hlt : S.posA 𝓔 R < S.posA 𝓔 x <;> simp [hlt]) hj hk).mp hto
    have hfc : (𝒲.filter fun x ↦ decide (S.posA 𝓔 R < S.posA 𝓔 x) = true).card =
        if S.posA 𝓛 W < S.posA 𝓛 (s8Union 𝒲) then 𝒲.card else 0 := by
      split_ifs with h1
      · congr 1
        refine Finset.filter_true_of_mem fun x hx ↦ ?_
        simpa using (hδ x (h𝒲 hx) ((hmem x (h𝒲 hx)).mpr hx)).mpr h1
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx ↦ ?_)
        have h3 := mt (hδ x (h𝒲 hx) ((hmem x (h𝒲 hx)).mpr hx)).mp h1
        simpa using h3
    rw [hfc] at hs
    obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp
      (hj ▸ Finset.mem_Ico.mpr ⟨le_refl j₀, by omega⟩ : j₀ ∈ 𝒲.image (S.posA 𝓔))
    obtain ⟨y, hy, hyk⟩ := Finset.mem_image.mp
      (hk ▸ Finset.mem_Ico.mpr ⟨le_refl k₀, by omega⟩ : k₀ ∈ 𝒲.image (S.posB 𝓔))
    have hpA := (hcp _ hLm x (h𝒲 hx) ((hmem x (h𝒲 hx)).mpr hx)).1
    have hpB := (hcp _ hLm y (h𝒲 hy) ((hmem y (h𝒲 hy)).mpr hy)).2
    have hzA : (𝓔.filter fun e' ↦ e' ⊆ s8Union 𝒲 ∧ S.posA 𝓔 e' < S.posA 𝓔 x) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro z hz ⟨hzL, h1⟩
      have h3 := Finset.mem_image_of_mem (S.posA 𝓔) ((hmem z hz).mp hzL)
      rw [hj, Finset.mem_Ico] at h3
      omega
    have hzB : (𝓔.filter fun e' ↦ e' ⊆ s8Union 𝒲 ∧ S.posB 𝓔 e' < S.posB 𝓔 y) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro z hz ⟨hzL, h1⟩
      have h3 := Finset.mem_image_of_mem (S.posB 𝓔) ((hmem z hz).mp hzL)
      rw [hk, Finset.mem_Ico] at h3
      omega
    rw [hzA, Finset.card_empty, Nat.add_zero, hxj] at hpA
    rw [hzB, Finset.card_empty, Nat.add_zero, hyk] at hpB
    rw [← hpA] at hsA
    rw [← hpB] at hsB
    have hs' : Odd (1 + j₀ + k₀ + if S.posA 𝓛 W < S.posA 𝓛 (s8Union 𝒲) then 1 else 0) := by
      split_ifs at hs ⊢ with h1
      · rw [show 𝒲.card * (1 + j₀ + k₀) + 𝒲.card = 𝒲.card * (1 + j₀ + k₀ + 1) by ring] at hs
        exact (Nat.odd_mul.mp hs).2
      · exact (Nat.odd_mul.mp hs).2
    clear hs hfc hj hk hpA hpB hxj hyk hcp hδ hlt hltE
    by_cases h1 : S.posA 𝓛 W < S.posA 𝓛 (s8Union 𝒲) <;>
      by_cases h3 : S.posB 𝓛 W < S.posB 𝓛 (s8Union 𝒲) <;> cases e <;>
      simp only [h1, h3, ↓reduceIte, Bool.toNat_false, Bool.toNat_true]
        at hsA hsB hs' heA heB ⊢ <;> grind

/-- There is no obstruction for `Q = {u_m, v_m}` and `Q = {u_m, v_1}`. -/
theorem not_isCoarse (hPos : S8PosStatement) (hJoin : S8JoinStatement) (hSum : S8SumStatement)
    (hCrs : S8CoarsePosStatement) (hX : S8CrossStatement) {S : Strip ι} {lam : ℤˣ}
    {𝓔 𝓛 : Finset (Finset ι)} {R : Finset ι} {e e' : Bool} (h : S.IsRotated lam 𝓔 R) :
    ¬ S.IsCoarse (S.multBits lam) false true e e' 𝓔 𝓛 := by
  intro hL
  obtain ⟨hmult, -, -, hcard⟩ := hCrs ι S 𝓔 𝓛 h.part hL.part hL.parts
  have hev : Even 𝓛.card := by
    have := hL.endA
    simpa using this
  obtain ⟨r, hr⟩ : R.Nonempty := (h.part.block R h.mem).choose_spec.choose_spec.1
  -- a part with an even number of entries contains `R`
  have hR : ∀ L ∈ 𝓛, Even (s8Mult 𝓔 L) → S8Compound 𝓔 L ∧ R ⊆ L := by
    intro L hLm hE
    have hcomp : S8Compound 𝓔 L := by
      refine (hL.parts L hLm).resolve_left fun h1 ↦ ?_
      rw [(hmult L hLm).1 h1] at hE
      exact absurd hE (by decide)
    refine ⟨hcomp, ?_⟩
    have hto := (hL.compound L hLm hcomp).1
    obtain ⟨𝒲, h𝒲, h2, rfl⟩ := hcomp
    obtain ⟨hmem, -⟩ := hJoin ι S 𝓔 𝒲 (S.multBits lam) h.part h𝒲
    have hmc : s8Mult 𝓔 (s8Union 𝒲) = 𝒲.card := by
      unfold s8Mult
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ (hmem x hx.1).mp hx.2, fun hx ↦ ⟨h𝒲 hx, (hmem x (h𝒲 hx)).mpr hx⟩⟩
    rw [hmc] at hE
    exact (hmem R h.mem).mpr (hX ι S lam 𝓔 𝒲 R h h𝒲 (hL.part.block _ hLm) hE hto).1
  -- such a part exists
  obtain ⟨W, hW, hWe⟩ : ∃ W ∈ 𝓛, Even (s8Mult 𝓔 W) := by
    by_contra hno
    have hno' : ∀ L ∈ 𝓛, Odd (s8Mult 𝓔 L) := fun L hLm ↦
      Nat.not_even_iff_odd.mp fun hE ↦ hno ⟨L, hLm, hE⟩
    have h1 := h.oddN
    rw [hcard, odd_sum_all _ _ hno'] at h1
    exact Nat.not_even_iff_odd.mpr h1 hev
  obtain ⟨hWc, hRW⟩ := hR W hW hWe
  have hodd : ∀ L ∈ 𝓛, L ≠ W → Odd (s8Mult 𝓔 L) := fun L hLm hne ↦
    Nat.not_even_iff_odd.mp fun hE ↦
      Finset.disjoint_left.mp (hL.part.disj L hLm W hW hne) ((hR L hLm hE).2 hr) (hRW hr)
  have hg := gbeta hPos hJoin hSum hCrs h hL hW hRW hWe hodd
  obtain ⟨⟨-, hB⟩, hlt, -⟩ := hPos ι S 𝓛 hL.part
  have hbW := (hL.compound W hW hWc).2.2
  have haf := card_after 𝓛 (S.posB 𝓛) W hW hB
  have hbf := card_before 𝓛 (S.posB 𝓛) W hW hB
  cases e with
  | true =>
    have : (𝓛.filter fun L ↦ S.posB 𝓛 L < S.posB 𝓛 W) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun L hLm h1 ↦ ?_
      have h2 := (hg L hLm (by rintro rfl; omega)).mpr rfl
      omega
    rw [this, Finset.card_empty] at hbf
    rw [← hbf] at hbW
    exact absurd hbW (by decide)
  | false =>
    have : (𝓛.filter fun L ↦ S.posB 𝓛 W < S.posB 𝓛 L) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun L hLm h1 ↦ ?_
      exact absurd ((hg L hLm (by rintro rfl; omega)).mp h1) (by decide)
    rw [this, Finset.card_empty] at haf
    simp only [Bool.toNat_false] at hbW
    grind

/-- **Lemma 8.9** (`lem:blk:jumps`). -/
theorem s8JumpsStatement (hEnc : EncodeStatement) (hPos : S8PosStatement)
    (hJoin : S8JoinStatement) (hSum : S8SumStatement) (hCrs : S8CoarsePosStatement)
    (hQuot : S8QuotBStatement) (hX : S8CrossStatement) : S8JumpsStatement := by
  intro ι _ S lam 𝓔 R h
  obtain ⟨hlen, hlen2⟩ := even_len h
  have hN : 2 ≤ 𝓔.card := by
    obtain ⟨⟨hA, -⟩, -⟩ := hPos ι S 𝓔 h.part
    have h1 := card_after 𝓔 (S.posA 𝓔) R h.mem hA
    have h2 := h.posR.pos
    omega
  have hmult : S.HasMult (S.multBits lam) lam := fun i _ ↦ by simp [Strip.multBits]
  have key : ∀ e : Bool, S.HasPM (S.multBits lam) (S.endSet false true e (!e)) := by
    intro e
    by_contra hno
    obtain ⟨𝓛, hL⟩ := hQuot ι S (S.multBits lam) 𝓔 false true e (!e) h.part hN h.cprop
      (by cases e <;> rfl) (not_tOdd_labels hPos hSum h) hno
    exact not_isCoarse hPos hJoin hSum hCrs hX h hL
  have h0 : ∀ m, Even m → (3 : ZMod 5) * hh m false = 1 ∧ (3 : ZMod 5) * hh m true = 2 := by
    intro m hm
    simp only [hh, hm.neg_one_pow]
    decide
  have hz : Even 0 := by decide
  have h1 := hEnc ι S (S.multBits lam) 3 lam false true false true hlen2 (by decide) hmult
    (key false)
  have h2 := hEnc ι S (S.multBits lam) 3 lam false true true false hlen2 (by decide) hmult
    (key true)
  simp only [mul_assoc, (h0 0 hz).1, (h0 0 hz).2, (h0 _ hlen).1, (h0 _ hlen).2, mul_one] at h1 h2
  rw [mul_comm (sg lam) 2] at h1 h2
  exact ⟨h1, h2⟩

end S8Jmp
end SignedPermutationSnarks
end GraphPuzzles
