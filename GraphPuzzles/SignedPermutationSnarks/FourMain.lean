module

public import GraphPuzzles.SignedPermutationSnarks.FourMatch

@[expose] public section

/-!
# Lemma 4.2: failed matchings and obstructions

The counting (4.5)-(4.6) for a maximal Tutte set, for the parts (a), (b), and its variant with
the additional vertex `z` for the part (c).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Four

/-! ### Equality in the counting -/

lemma eq_four {α : Type} {s : Finset α} {f : α → ℕ} (h : ∀ K ∈ s, 4 ≤ f K)
    (hs : ∑ K ∈ s, f K ≤ 4 * s.card) : ∀ K ∈ s, f K = 4 := by
  have h1 : ∑ _K ∈ s, 4 = ∑ K ∈ s, f K := by
    refine le_antisymm (Finset.sum_le_sum h) ?_
    simp only [Finset.sum_const, smul_eq_mul]
    omega
  exact fun K hK ↦ ((Finset.sum_eq_sum_iff_of_le h).mp h1 K hK).symm

lemma four_mul_le {α : Type} {s : Finset α} {f : α → ℕ} (h : ∀ K ∈ s, 4 ≤ f K) :
    4 * s.card ≤ ∑ K ∈ s, f K := by
  have := Finset.sum_le_sum h
  simp only [Finset.sum_const, smul_eq_mul] at this
  omega

lemma oddNum_le {V : Type} [DecidableEq V] (𝒦 : Finset (Finset V)) : oddNum 𝒦 ≤ 𝒦.card :=
  Finset.card_filter_le _ _

lemma all_odd {V : Type} [DecidableEq V] {𝒦 : Finset (Finset V)} (h : 𝒦.card ≤ oddNum 𝒦) :
    ∀ K ∈ 𝒦, Odd K.card := by
  have h1 := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun K : Finset V ↦ Odd K.card) 𝒦) h
  intro K hK
  rw [← h1] at hK
  exact (Finset.mem_filter.mp hK).2

lemma rin_split {m : ℕ} (hm : 1 ≤ m) (P : ℕ → Bool) :
    rin m P = ∑ j ∈ Finset.range (m - 1), (P j && P (j + 1)).toNat +
      (P (m - 1) && P m).toNat + (P m && P 0).toNat := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold rin
  rw [Finset.sum_range_succ]
  simp

lemma indep_of {m : ℕ} {P : ℕ → Bool}
    (h : ∑ j ∈ Finset.range (m - 1), (P j && P (j + 1)).toNat = 0) :
    ∀ j, j + 1 < m → ¬ (P j = true ∧ P (j + 1) = true) := by
  intro j hj h1
  have := (Finset.sum_eq_zero_iff.mp h) j (by simp; omega)
  simp [h1] at this

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {t : ι → Bool}

lemma toNat_dec {p : Prop} [Decidable p] {b : Bool} (h : (decide p).toNat = b.toNat) :
    p ↔ b = true := by
  by_cases hp : p <;> cases b <;> simp_all

lemma toNat_dec_le {p : Prop} [Decidable p] {b : Bool} (h : b = true → p) :
    b.toNat ≤ (decide p).toNat := by
  by_cases hp : p <;> cases b <;> simp_all

/-! ### Parts (a) and (b) -/

theorem count_two (hm : 2 ≤ T.len) (c c' e e' : Bool)
    (hpar : Odd (bcount c c' e e') ↔ Strip.tOdd t T.labels) (hb : bcount c c' e e' ≤ 2)
    (hno : ¬ T.HasPM t (T.endSet c c' e e')) :
    bcount c c' e e' = 2 ∧ ∃ 𝒥 sα sβ, T.IsObstruction t c c' e e' 𝒥 sα sβ := by
  have cF := card_F2 hm c c' e e'
  have hF := F2_sub (T := T) (t := t) c c' e e'
  have hX : Even (Vp T t \ F2 T c c' e e').card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hF
    rw [card_Vp, cF] at h1
    unfold Strip.tOdd at hpar
    grind
  obtain ⟨S₀, 𝒦, h0, hodd, hu⟩ := exists_max_fam (PAdj T t) PAdj.symm (PAdj.irrefl T t hm) _ hX
    (no_inv2 hno)
  obtain ⟨h, cS⟩ := Fam.extend h0 hF
  set S := S₀ ∪ F2 T c c' e e' with hS
  have hFS : ∀ a ∈ F2 T c c' e e', a ∈ S := fun a ha ↦ Finset.mem_union_right _ ha
  have zA : MV.u T.len ∈ S := hFS _ (by simp [F2])
  have zB : MV.v T.len ∈ S := hFS _ (by simp [F2])
  have hoff : ∀ K ∈ 𝒦, ∀ x ∈ S, x ∉ K := fun K hK x hx h1 ↦ ((h.cover x).mp ⟨K, hK, h1⟩).2 hx
  have hsub : ∀ K ∈ 𝒦, K ⊆ Vp T t := fun K hK x hx ↦ ((h.cover x).mp ⟨K, hK, hx⟩).1
  have hsh := fun K hK ↦ cut_shape (hsub K hK) (h.ne K hK) (hoff K hK _ zA) (hoff K hK _ zB)
  have h4 : ∀ K ∈ 𝒦, 4 ≤ cut T t K := fun K hK ↦ (hsh K hK).1
  have s1 := four_mul_le h4
  have s2 := sum_cut h
  have s3 := cut_add_inn T t h.sub
  have s4 := oddNum_le 𝒦
  have s5 : inn T t S = rin T.len (fun j ↦ decide (MV.u j ∈ S)) +
    rin T.len (fun j ↦ decide (MV.v j ∈ S)) + 2 * ∑ i ∈ T.labels, spin T t S i := rfl
  rw [rin_split (by omega), rin_split (by omega)] at s5
  simp only [zA, zB, decide_true, Bool.and_true, Bool.true_and, Bool.toNat_true] at s3 s5
  have hends : ∀ a ∈ T.endSet c c' e e', a ∈ S := fun a ha ↦
    hFS a (by simp only [F2, Finset.mem_insert, mem_ends]; exact Or.inr (Or.inr ha))
  have b1 : c.toNat ≤ (decide (MV.u 0 ∈ S)).toNat :=
    toNat_dec_le fun h1 ↦ hends _ (Or.inl ⟨rfl, h1⟩)
  have b2 : c'.toNat ≤ (decide (MV.u (T.len - 1) ∈ S)).toNat :=
    toNat_dec_le fun h1 ↦ hends _ (Or.inr (Or.inl ⟨rfl, h1⟩))
  have b3 : e.toNat ≤ (decide (MV.v 0 ∈ S)).toNat :=
    toNat_dec_le fun h1 ↦ hends _ (Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩)))
  have b4 : e'.toNat ≤ (decide (MV.v (T.len - 1) ∈ S)).toNat :=
    toNat_dec_le fun h1 ↦ hends _ (Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩)))
  have b5 : bcount c c' e e' = c.toNat + c'.toNat + e.toNat + e'.toNat := rfl
  have hb2 : bcount c c' e e' = 2 := by omega
  refine ⟨hb2, ?_⟩
  have hcut := eq_four h4 (by omega)
  have hod := all_odd (𝒦 := 𝒦) (by omega)
  have iS : ∑ i ∈ T.labels, spin T t S i = 0 := by omega
  refine exists_obstruction hm h (fun K hK _ ↦ ⟨hod K hK, (hsh K hK).2 (hcut K hK)⟩) hu
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    (fun i hi ↦ Finset.sum_eq_zero_iff.mp iS i ((memA_iff T i).mpr hi))
    (toNat_dec (by omega)) (toNat_dec (by omega)) (toNat_dec (by omega)) (toNat_dec (by omega))
  · simpa using indep_of (m := T.len) (P := fun j ↦ decide (MV.u j ∈ S)) (by omega) j hj
  · simpa using indep_of (m := T.len) (P := fun j ↦ decide (MV.v j ∈ S)) (by omega) j hj

/-- **Lemma 4.2 (a).** -/
theorem fourAStatement : FourAStatement := by
  intro ι _ T t c c' e e' hm hb hpar
  by_contra hno
  have := (count_two hm c c' e e' hpar (by omega) hno).1
  omega

/-- **Lemma 4.2 (b).** -/
theorem fourBStatement : FourBStatement := by
  intro ι _ T t c c' e e' hm hb hpar hno
  refine (count_two hm c c' e e' ?_ hb.le hno).2
  rw [hb]
  exact iff_of_false (by decide) hpar

/-! ### Part (c) -/

theorem count_three (hm : 2 ≤ T.len) (hpar : Strip.tOdd t T.labels)
    (hno : ¬ T.HasPM t (T.endSet true false true true))
    (hno' : ¬ T.HasPM t (T.endSet false true true true)) :
    ∃ 𝒥 sα sβ, T.IsObstruction t true true true true 𝒥 sα sβ := by
  have cF := card_F3 hm
  have hF := F3_sub (T := T) (t := t)
  have hX : Even (Vp T t \ F3 T).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hF
    rw [card_Vp, cF] at h1
    unfold Strip.tOdd at hpar
    grind
  obtain ⟨S₀, 𝒦, h0, hodd, hu⟩ := exists_max_fam (PAdj T t) PAdj.symm (PAdj.irrefl T t hm) _ hX
    (no_inv3 hno hno')
  obtain ⟨h, cS⟩ := Fam.extend h0 hF
  set S := S₀ ∪ F3 T with hS
  have hFS : ∀ a ∈ F3 T, a ∈ S := fun a ha ↦ Finset.mem_union_right _ ha
  have zB : MV.v T.len ∈ S := hFS _ (by simp [F3])
  have v0 : MV.v 0 ∈ S := hFS _ (by simp [F3, ends])
  have v1 : MV.v (T.len - 1) ∈ S := hFS _ (by simp [F3, ends])
  have hoff : ∀ K ∈ 𝒦, ∀ x ∈ S, x ∉ K := fun K hK x hx h1 ↦ ((h.cover x).mp ⟨K, hK, h1⟩).2 hx
  have hsub : ∀ K ∈ 𝒦, K ⊆ Vp T t := fun K hK x hx ↦ ((h.cover x).mp ⟨K, hK, hx⟩).1
  have hz4 : ∀ K ∈ 𝒦, MV.u T.len ∈ K → 2 ≤ cut T t K ∧ (K ≠ {MV.u T.len} → 4 ≤ cut T t K) :=
    fun K hK hz ↦ cut_z hm (hsub K hK) hz (hoff K hK _ zB) (hoff K hK _ v0) (hoff K hK _ v1)
  have hsh := fun K hK hz ↦ cut_shape (hsub K hK) (h.ne K hK) hz (hoff K hK _ zB)
  have h4 : ∀ K ∈ 𝒦, K ≠ {MV.u T.len} → 4 ≤ cut T t K := by
    intro K hK hne
    by_cases hz : MV.u T.len ∈ K
    · exact (hz4 K hK hz).2 hne
    · exact (hsh K hK hz).1
  have s2 := sum_cut h
  have s3 := cut_add_inn T t h.sub
  have s4 := oddNum_le 𝒦
  have s5 : inn T t S = rin T.len (fun j ↦ decide (MV.u j ∈ S)) +
    rin T.len (fun j ↦ decide (MV.v j ∈ S)) + 2 * ∑ i ∈ T.labels, spin T t S i := rfl
  rw [rin_split (by omega), rin_split (by omega)] at s5
  simp only [zB, v0, v1, decide_true, Bool.and_true, Bool.toNat_true] at s3 s5
  -- the vertex `z` is a member of the partition
  have hz : {MV.u T.len} ∈ 𝒦 := by
    by_contra hz
    have := four_mul_le fun K hK ↦ h4 K hK (by rintro rfl; exact hz hK)
    omega
  have s6 := Finset.add_sum_erase 𝒦 (cut T t) hz
  have s7 := Finset.card_erase_add_one hz
  have h4' : ∀ K ∈ 𝒦.erase {MV.u T.len}, 4 ≤ cut T t K := fun K hK ↦
    h4 K (Finset.mem_of_mem_erase hK) (Finset.ne_of_mem_erase hK)
  have s8 := four_mul_le h4'
  have s9 := (hz4 _ hz (Finset.mem_singleton_self _)).1
  have hcut := eq_four h4' (by omega)
  have hod := all_odd (𝒦 := 𝒦) (by omega)
  have iS : ∑ i ∈ T.labels, spin T t S i = 0 := by omega
  have hnb : ∀ b ∈ Vp T t, PAdj T t (.u T.len) b → b ∈ S := by
    intro b hb hab
    by_contra hbS
    have h1 := h.closed _ hz _ (Finset.mem_singleton_self _) b hb hbS hab
    rw [Finset.mem_singleton] at h1
    subst h1
    exact PAdj.irrefl T t hm _ hab
  have u0 : MV.u 0 ∈ S := hnb _ (by simp) (Or.inl PArc.closeA)
  have u1 : MV.u (T.len - 1) ∈ S := by
    refine hnb _ (by simp) (Or.inr ?_)
    have h1 := PArc.rowA (T := T) (t := t) (T.len - 1) (by omega)
    rwa [show T.len - 1 + 1 = T.len by omega] at h1
  refine exists_obstruction hm h (fun K hK hne ↦ ⟨hod K hK, ?_⟩) hu
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    (fun i hi ↦ Finset.sum_eq_zero_iff.mp iS i ((memA_iff T i).mpr hi))
    (iff_of_true u0 rfl) (iff_of_true u1 rfl) (iff_of_true v0 rfl) (iff_of_true v1 rfl)
  · have hzK : MV.u T.len ∉ K := fun h1 ↦
      hne (h.disj K hK _ hz _ h1 (Finset.mem_singleton_self _))
    exact (hsh K hK hzK).2 (hcut K (Finset.mem_erase.mpr ⟨hne, hK⟩))
  · simpa using indep_of (m := T.len) (P := fun j ↦ decide (MV.u j ∈ S)) (by omega) j hj
  · simpa using indep_of (m := T.len) (P := fun j ↦ decide (MV.v j ∈ S)) (by omega) j hj

/-- **Lemma 4.2 (c).** The second alternative (`Q₀` consists of the two ends of the second row)
is proved directly; the first one follows by the exchange of the rows. -/
theorem fourCStatement : FourCStatement := by
  intro ι _ T t hm hpar h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨𝒥, sα, sβ, h⟩ := count_three (T := T.swap) (t := t) (by rwa [swap_len])
      (by rwa [swap_labels]) (fun h ↦ h1 (swap_HasPM h)) (fun h ↦ h2 (swap_HasPM h))
    exact ⟨𝒥, sβ, sα, swap_IsObstruction h⟩
  · exact count_three hm hpar h1 h2

end Four
end SignedPermutationSnarks
end GraphPuzzles
